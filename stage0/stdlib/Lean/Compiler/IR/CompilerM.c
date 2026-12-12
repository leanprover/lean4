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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_IR_Decl_name(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* lean_get_export_name_for(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_isDeclMeta(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isDeclPublic(lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_isBoxedName(lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
uint8_t l_Lean_isExtern(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_quickLt(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getModuleEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_PersistentEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_SimplePersistentEnvExtension_getEntries___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
extern lean_object* l_Lean_regularInitAttr;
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
static lean_once_cell_t l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0;
static const lean_string_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__2_value;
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
static const lean_ctor_object l_Lean_IR_findRecordedSorryDep_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_IR_findRecordedSorryDep_x3f___closed__0 = (const lean_object*)&l_Lean_IR_findRecordedSorryDep_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0;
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
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxed___boxed(lean_object*, lean_object*);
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
if (lean_obj_tag(v_t_5_) == 0)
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
if (lean_obj_tag(v_x_73_) == 0)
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
static double _init_l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0(void){
_start:
{
lean_object* v___x_181_; double v___x_182_; 
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = lean_float_of_nat(v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0(lean_object* v_cls_186_, lean_object* v_msg_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_ref_191_; lean_object* v___x_192_; lean_object* v_a_193_; lean_object* v___x_195_; uint8_t v_isShared_196_; uint8_t v_isSharedCheck_238_; 
v_ref_191_ = lean_ctor_get(v___y_188_, 2);
v___x_192_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_187_, v___y_188_, v___y_189_);
v_a_193_ = lean_ctor_get(v___x_192_, 0);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_192_);
if (v_isSharedCheck_238_ == 0)
{
v___x_195_ = v___x_192_;
v_isShared_196_ = v_isSharedCheck_238_;
goto v_resetjp_194_;
}
else
{
lean_inc(v_a_193_);
lean_dec(v___x_192_);
v___x_195_ = lean_box(0);
v_isShared_196_ = v_isSharedCheck_238_;
goto v_resetjp_194_;
}
v_resetjp_194_:
{
lean_object* v___x_197_; lean_object* v_traceState_198_; lean_object* v_env_199_; lean_object* v_nextMacroScope_200_; lean_object* v_ngen_201_; lean_object* v_auxDeclNGen_202_; lean_object* v_cache_203_; lean_object* v_recordedDeps_204_; lean_object* v_messages_205_; lean_object* v_infoState_206_; lean_object* v_snapshotTasks_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_237_; 
v___x_197_ = lean_st_ref_take(v___y_189_);
v_traceState_198_ = lean_ctor_get(v___x_197_, 4);
v_env_199_ = lean_ctor_get(v___x_197_, 0);
v_nextMacroScope_200_ = lean_ctor_get(v___x_197_, 1);
v_ngen_201_ = lean_ctor_get(v___x_197_, 2);
v_auxDeclNGen_202_ = lean_ctor_get(v___x_197_, 3);
v_cache_203_ = lean_ctor_get(v___x_197_, 5);
v_recordedDeps_204_ = lean_ctor_get(v___x_197_, 6);
v_messages_205_ = lean_ctor_get(v___x_197_, 7);
v_infoState_206_ = lean_ctor_get(v___x_197_, 8);
v_snapshotTasks_207_ = lean_ctor_get(v___x_197_, 9);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_197_);
if (v_isSharedCheck_237_ == 0)
{
v___x_209_ = v___x_197_;
v_isShared_210_ = v_isSharedCheck_237_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_snapshotTasks_207_);
lean_inc(v_infoState_206_);
lean_inc(v_messages_205_);
lean_inc(v_recordedDeps_204_);
lean_inc(v_cache_203_);
lean_inc(v_traceState_198_);
lean_inc(v_auxDeclNGen_202_);
lean_inc(v_ngen_201_);
lean_inc(v_nextMacroScope_200_);
lean_inc(v_env_199_);
lean_dec(v___x_197_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_237_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
uint64_t v_tid_211_; lean_object* v_traces_212_; lean_object* v___x_214_; uint8_t v_isShared_215_; uint8_t v_isSharedCheck_236_; 
v_tid_211_ = lean_ctor_get_uint64(v_traceState_198_, sizeof(void*)*1);
v_traces_212_ = lean_ctor_get(v_traceState_198_, 0);
v_isSharedCheck_236_ = !lean_is_exclusive(v_traceState_198_);
if (v_isSharedCheck_236_ == 0)
{
v___x_214_ = v_traceState_198_;
v_isShared_215_ = v_isSharedCheck_236_;
goto v_resetjp_213_;
}
else
{
lean_inc(v_traces_212_);
lean_dec(v_traceState_198_);
v___x_214_ = lean_box(0);
v_isShared_215_ = v_isSharedCheck_236_;
goto v_resetjp_213_;
}
v_resetjp_213_:
{
lean_object* v___x_216_; lean_object* v___x_217_; double v___x_218_; uint8_t v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_216_ = lean_box(0);
v___x_217_ = lean_box(0);
v___x_218_ = lean_float_once(&l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0, &l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0_once, _init_l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__0);
v___x_219_ = 0;
v___x_220_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__1));
v___x_221_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_221_, 0, v_cls_186_);
lean_ctor_set(v___x_221_, 1, v___x_217_);
lean_ctor_set(v___x_221_, 2, v___x_220_);
lean_ctor_set_float(v___x_221_, sizeof(void*)*3, v___x_218_);
lean_ctor_set_float(v___x_221_, sizeof(void*)*3 + 8, v___x_218_);
lean_ctor_set_uint8(v___x_221_, sizeof(void*)*3 + 16, v___x_219_);
v___x_222_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_IR_log_spec__0___closed__2));
v___x_223_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v_a_193_);
lean_ctor_set(v___x_223_, 2, v___x_222_);
lean_inc(v_ref_191_);
v___x_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_224_, 0, v_ref_191_);
lean_ctor_set(v___x_224_, 1, v___x_223_);
v___x_225_ = l_Lean_PersistentArray_push___redArg(v_traces_212_, v___x_224_);
if (v_isShared_215_ == 0)
{
lean_ctor_set(v___x_214_, 0, v___x_225_);
v___x_227_ = v___x_214_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v___x_225_);
lean_ctor_set_uint64(v_reuseFailAlloc_235_, sizeof(void*)*1, v_tid_211_);
v___x_227_ = v_reuseFailAlloc_235_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_229_; 
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 4, v___x_227_);
v___x_229_ = v___x_209_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_env_199_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_nextMacroScope_200_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_ngen_201_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_auxDeclNGen_202_);
lean_ctor_set(v_reuseFailAlloc_234_, 4, v___x_227_);
lean_ctor_set(v_reuseFailAlloc_234_, 5, v_cache_203_);
lean_ctor_set(v_reuseFailAlloc_234_, 6, v_recordedDeps_204_);
lean_ctor_set(v_reuseFailAlloc_234_, 7, v_messages_205_);
lean_ctor_set(v_reuseFailAlloc_234_, 8, v_infoState_206_);
lean_ctor_set(v_reuseFailAlloc_234_, 9, v_snapshotTasks_207_);
v___x_229_ = v_reuseFailAlloc_234_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
lean_object* v___x_230_; lean_object* v___x_232_; 
v___x_230_ = lean_st_ref_put(v___y_189_, v___x_229_);
if (v_isShared_196_ == 0)
{
lean_ctor_set(v___x_195_, 0, v___x_216_);
v___x_232_ = v___x_195_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v___x_216_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_IR_log_spec__0___boxed(lean_object* v_cls_239_, lean_object* v_msg_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_Lean_addTrace___at___00Lean_IR_log_spec__0(v_cls_239_, v_msg_240_, v___y_241_, v___y_242_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_log(lean_object* v_entry_250_, lean_object* v_a_251_, lean_object* v_a_252_){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_254_ = ((lean_object*)(l_Lean_IR_log___closed__2));
v___x_255_ = l_Lean_IR_LogEntry_fmt(v_entry_250_);
v___x_256_ = l_Lean_MessageData_ofFormat(v___x_255_);
v___x_257_ = l_Lean_addTrace___at___00Lean_IR_log_spec__0(v___x_254_, v___x_256_, v_a_251_, v_a_252_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_log___boxed(lean_object* v_entry_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_Lean_IR_log(v_entry_258_, v_a_259_, v_a_260_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
return v_res_262_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(lean_object* v_opts_271_, lean_object* v_optName_272_){
_start:
{
lean_object* v_map_273_; lean_object* v___x_280_; 
v_map_273_ = lean_ctor_get(v_opts_271_, 0);
v___x_280_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_273_, v_optName_272_);
if (lean_obj_tag(v___x_280_) == 1)
{
lean_object* v_val_281_; 
v_val_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc(v_val_281_);
lean_dec_ref_known(v___x_280_, 1);
if (lean_obj_tag(v_val_281_) == 1)
{
uint8_t v_v_282_; 
v_v_282_ = lean_ctor_get_uint8(v_val_281_, 0);
lean_dec_ref_known(v_val_281_, 0);
return v_v_282_;
}
else
{
lean_dec(v_val_281_);
goto v___jp_274_;
}
}
else
{
lean_dec(v___x_280_);
goto v___jp_274_;
}
v___jp_274_:
{
lean_object* v___x_275_; uint8_t v___x_276_; lean_object* v___x_277_; 
v___x_275_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_276_ = 0;
v___x_277_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_273_, v___x_275_);
if (lean_obj_tag(v___x_277_) == 0)
{
return v___x_276_;
}
else
{
lean_object* v_val_278_; 
v_val_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_val_278_);
lean_dec_ref_known(v___x_277_, 1);
if (lean_obj_tag(v_val_278_) == 1)
{
uint8_t v_v_279_; 
v_v_279_ = lean_ctor_get_uint8(v_val_278_, 0);
lean_dec_ref_known(v_val_278_, 0);
return v_v_279_;
}
else
{
lean_dec(v_val_278_);
return v___x_276_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor___boxed(lean_object* v_opts_283_, lean_object* v_optName_284_){
_start:
{
uint8_t v_res_285_; lean_object* v_r_286_; 
v_res_285_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v_opts_283_, v_optName_284_);
lean_dec(v_optName_284_);
lean_dec_ref(v_opts_283_);
v_r_286_ = lean_box(v_res_285_);
return v_r_286_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(lean_object* v_optName_287_, lean_object* v_cls_288_, lean_object* v_decls_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_290_);
v___x_294_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_293_, v_optName_287_);
lean_dec_ref(v___x_293_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; 
lean_dec_ref(v_decls_289_);
lean_dec(v_cls_288_);
v___x_295_ = lean_box(0);
v___x_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
return v___x_296_;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_297_, 0, v_cls_288_);
lean_ctor_set(v___x_297_, 1, v_decls_289_);
v___x_298_ = l_Lean_IR_log(v___x_297_, v_a_290_, v_a_291_);
return v___x_298_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux___boxed(lean_object* v_optName_299_, lean_object* v_cls_300_, lean_object* v_decls_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v_optName_299_, v_cls_300_, v_decls_301_, v_a_302_, v_a_303_);
lean_dec(v_a_303_);
lean_dec_ref(v_a_302_);
lean_dec(v_optName_299_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logDecls(lean_object* v_cls_306_, lean_object* v_decl_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_311_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
lean_inc(v_cls_306_);
v___x_312_ = l_Lean_Name_append(v___x_311_, v_cls_306_);
v___x_313_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logDeclsAux(v___x_312_, v_cls_306_, v_decl_307_, v_a_308_, v_a_309_);
lean_dec(v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logDecls___boxed(lean_object* v_cls_314_, lean_object* v_decl_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_Lean_IR_logDecls(v_cls_314_, v_decl_315_, v_a_316_, v_a_317_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(lean_object* v_inst_320_, lean_object* v_optName_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_323_);
v___x_327_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_isLogEnabledFor(v___x_326_, v_optName_321_);
lean_dec_ref(v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; lean_object* v___x_329_; 
lean_dec(v_a_322_);
lean_dec_ref(v_inst_320_);
v___x_328_ = lean_box(0);
v___x_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
return v___x_329_;
}
else
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_330_ = lean_apply_1(v_inst_320_, v_a_322_);
v___x_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_331_, 0, v___x_330_);
v___x_332_ = l_Lean_IR_log(v___x_331_, v_a_323_, v_a_324_);
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg___boxed(lean_object* v_inst_333_, lean_object* v_optName_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_){
_start:
{
lean_object* v_res_339_; 
v_res_339_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_333_, v_optName_334_, v_a_335_, v_a_336_, v_a_337_);
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_optName_334_);
return v_res_339_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(lean_object* v_00_u03b1_340_, lean_object* v_inst_341_, lean_object* v_optName_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_341_, v_optName_342_, v_a_343_, v_a_344_, v_a_345_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___boxed(lean_object* v_00_u03b1_348_, lean_object* v_inst_349_, lean_object* v_optName_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux(v_00_u03b1_348_, v_inst_349_, v_optName_350_, v_a_351_, v_a_352_, v_a_353_);
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec(v_optName_350_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg(lean_object* v_inst_356_, lean_object* v_cls_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_362_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_363_ = l_Lean_Name_append(v___x_362_, v_cls_357_);
v___x_364_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_356_, v___x_363_, v_a_358_, v_a_359_, v_a_360_);
lean_dec(v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___redArg___boxed(lean_object* v_inst_365_, lean_object* v_cls_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = l_Lean_IR_logMessageIf___redArg(v_inst_365_, v_cls_366_, v_a_367_, v_a_368_, v_a_369_);
lean_dec(v_a_369_);
lean_dec_ref(v_a_368_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf(lean_object* v_00_u03b1_372_, lean_object* v_inst_373_, lean_object* v_cls_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_380_ = l_Lean_Name_append(v___x_379_, v_cls_374_);
v___x_381_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_373_, v___x_380_, v_a_375_, v_a_376_, v_a_377_);
lean_dec(v___x_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessageIf___boxed(lean_object* v_00_u03b1_382_, lean_object* v_inst_383_, lean_object* v_cls_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Lean_IR_logMessageIf(v_00_u03b1_382_, v_inst_383_, v_cls_384_, v_a_385_, v_a_386_, v_a_387_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg(lean_object* v_inst_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_396_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_390_, v___x_395_, v_a_391_, v_a_392_, v_a_393_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___redArg___boxed(lean_object* v_inst_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Lean_IR_logMessage___redArg(v_inst_397_, v_a_398_, v_a_399_, v_a_400_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage(lean_object* v_00_u03b1_403_, lean_object* v_inst_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_409_ = ((lean_object*)(l_Lean_IR_tracePrefixOptionName));
v___x_410_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_logMessageIfAux___redArg(v_inst_404_, v___x_409_, v_a_405_, v_a_406_, v_a_407_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_logMessage___boxed(lean_object* v_00_u03b1_411_, lean_object* v_inst_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_Lean_IR_logMessage(v_00_u03b1_411_, v_inst_412_, v_a_413_, v_a_414_, v_a_415_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
return v_res_417_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_declLt(lean_object* v_a_418_, lean_object* v_b_419_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; uint8_t v___x_422_; 
v___x_420_ = l_Lean_IR_Decl_name(v_a_418_);
v___x_421_ = l_Lean_IR_Decl_name(v_b_419_);
v___x_422_ = l_Lean_Name_quickLt(v___x_420_, v___x_421_);
lean_dec(v___x_421_);
lean_dec(v___x_420_);
return v___x_422_;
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
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___y_436_; uint8_t v___x_440_; 
v___x_432_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_433_ = lean_unsigned_to_nat(1u);
v___x_434_ = lean_nat_sub(v___x_429_, v___x_433_);
v___x_440_ = lean_nat_dec_le(v___x_430_, v___x_434_);
if (v___x_440_ == 0)
{
lean_inc(v___x_434_);
v___y_436_ = v___x_434_;
goto v___jp_435_;
}
else
{
v___y_436_ = v___x_430_;
goto v___jp_435_;
}
v___jp_435_:
{
uint8_t v___x_437_; 
v___x_437_ = lean_nat_dec_le(v___y_436_, v___x_434_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; 
lean_dec(v___x_434_);
lean_inc(v___y_436_);
v___x_438_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_432_, v___x_429_, v_decls_428_, v___y_436_, v___y_436_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_436_);
return v___x_438_;
}
else
{
lean_object* v___x_439_; 
v___x_439_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_432_, v___x_429_, v_decls_428_, v___y_436_, v___x_434_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___x_434_);
return v___x_439_;
}
}
}
else
{
return v_decls_428_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(lean_object* v_decls_444_, lean_object* v_declName_445_){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_446_ = lean_unsigned_to_nat(0u);
v___x_447_ = lean_array_get_size(v_decls_444_);
v___x_448_ = lean_nat_dec_lt(v___x_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; 
lean_dec(v_declName_445_);
v___x_449_ = lean_box(0);
return v___x_449_;
}
else
{
lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_450_ = lean_unsigned_to_nat(1u);
v___x_451_ = lean_nat_sub(v___x_447_, v___x_450_);
v___x_452_ = lean_nat_dec_le(v___x_446_, v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; 
lean_dec(v___x_451_);
lean_dec(v_declName_445_);
v___x_453_ = lean_box(0);
return v___x_453_;
}
else
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v_tmpDecl_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_454_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_455_ = lean_box(0);
v___x_456_ = lean_box(0);
v_tmpDecl_457_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_457_, 0, v_declName_445_);
lean_ctor_set(v_tmpDecl_457_, 1, v___x_454_);
lean_ctor_set(v_tmpDecl_457_, 2, v___x_455_);
lean_ctor_set(v_tmpDecl_457_, 3, v___x_456_);
v___x_458_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_459_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__1));
v___x_460_ = l_Array_binSearchAux___redArg(v___x_458_, v___x_459_, v_decls_444_, v_tmpDecl_457_, v___x_446_, v___x_451_);
return v___x_460_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___boxed(lean_object* v_decls_461_, lean_object* v_declName_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f(v_decls_461_, v_declName_462_);
lean_dec_ref(v_decls_461_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(lean_object* v_hi_464_, lean_object* v_pivot_465_, lean_object* v_as_466_, lean_object* v_i_467_, lean_object* v_k_468_){
_start:
{
uint8_t v___x_469_; 
v___x_469_ = lean_nat_dec_lt(v_k_468_, v_hi_464_);
if (v___x_469_ == 0)
{
lean_object* v___x_470_; lean_object* v___x_471_; 
lean_dec(v_k_468_);
v___x_470_ = lean_array_fswap(v_as_466_, v_i_467_, v_hi_464_);
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v_i_467_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
return v___x_471_;
}
else
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_472_ = lean_array_fget_borrowed(v_as_466_, v_k_468_);
v___x_473_ = l_Lean_IR_Decl_name(v___x_472_);
v___x_474_ = l_Lean_IR_Decl_name(v_pivot_465_);
v___x_475_ = l_Lean_Name_quickLt(v___x_473_, v___x_474_);
lean_dec(v___x_474_);
lean_dec(v___x_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_nat_add(v_k_468_, v___x_476_);
lean_dec(v_k_468_);
v_k_468_ = v___x_477_;
goto _start;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_479_ = lean_array_fswap(v_as_466_, v_i_467_, v_k_468_);
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_add(v_i_467_, v___x_480_);
lean_dec(v_i_467_);
v___x_482_ = lean_nat_add(v_k_468_, v___x_480_);
lean_dec(v_k_468_);
v_as_466_ = v___x_479_;
v_i_467_ = v___x_481_;
v_k_468_ = v___x_482_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg___boxed(lean_object* v_hi_484_, lean_object* v_pivot_485_, lean_object* v_as_486_, lean_object* v_i_487_, lean_object* v_k_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_484_, v_pivot_485_, v_as_486_, v_i_487_, v_k_488_);
lean_dec_ref(v_pivot_485_);
lean_dec(v_hi_484_);
return v_res_489_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_492_ = l_Lean_IR_Decl_name(v___y_490_);
v___x_493_ = l_Lean_IR_Decl_name(v___y_491_);
v___x_494_ = l_Lean_Name_quickLt(v___x_492_, v___x_493_);
lean_dec(v___x_493_);
lean_dec(v___x_492_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0___boxed(lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___y_495_, v___y_496_);
lean_dec_ref(v___y_496_);
lean_dec_ref(v___y_495_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(lean_object* v_n_499_, lean_object* v_as_500_, lean_object* v_lo_501_, lean_object* v_hi_502_){
_start:
{
lean_object* v___y_504_; uint8_t v___x_514_; 
v___x_514_ = lean_nat_dec_lt(v_lo_501_, v_hi_502_);
if (v___x_514_ == 0)
{
lean_dec(v_lo_501_);
return v_as_500_;
}
else
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v_mid_517_; lean_object* v___y_519_; lean_object* v___y_525_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_515_ = lean_nat_add(v_lo_501_, v_hi_502_);
v___x_516_ = lean_unsigned_to_nat(1u);
v_mid_517_ = lean_nat_shiftr(v___x_515_, v___x_516_);
lean_dec(v___x_515_);
v___x_530_ = lean_array_fget_borrowed(v_as_500_, v_mid_517_);
v___x_531_ = lean_array_fget_borrowed(v_as_500_, v_lo_501_);
v___x_532_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_530_, v___x_531_);
if (v___x_532_ == 0)
{
v___y_525_ = v_as_500_;
goto v___jp_524_;
}
else
{
lean_object* v___x_533_; 
v___x_533_ = lean_array_fswap(v_as_500_, v_lo_501_, v_mid_517_);
v___y_525_ = v___x_533_;
goto v___jp_524_;
}
v___jp_518_:
{
lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_520_ = lean_array_fget_borrowed(v___y_519_, v_mid_517_);
v___x_521_ = lean_array_fget_borrowed(v___y_519_, v_hi_502_);
v___x_522_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_520_, v___x_521_);
if (v___x_522_ == 0)
{
lean_dec(v_mid_517_);
v___y_504_ = v___y_519_;
goto v___jp_503_;
}
else
{
lean_object* v___x_523_; 
v___x_523_ = lean_array_fswap(v___y_519_, v_mid_517_, v_hi_502_);
lean_dec(v_mid_517_);
v___y_504_ = v___x_523_;
goto v___jp_503_;
}
}
v___jp_524_:
{
lean_object* v___x_526_; lean_object* v___x_527_; uint8_t v___x_528_; 
v___x_526_ = lean_array_fget_borrowed(v___y_525_, v_hi_502_);
v___x_527_ = lean_array_fget_borrowed(v___y_525_, v_lo_501_);
v___x_528_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v___x_526_, v___x_527_);
if (v___x_528_ == 0)
{
v___y_519_ = v___y_525_;
goto v___jp_518_;
}
else
{
lean_object* v___x_529_; 
v___x_529_ = lean_array_fswap(v___y_525_, v_lo_501_, v_hi_502_);
v___y_519_ = v___x_529_;
goto v___jp_518_;
}
}
}
v___jp_503_:
{
lean_object* v_pivot_505_; lean_object* v___x_506_; lean_object* v_fst_507_; lean_object* v_snd_508_; uint8_t v___x_509_; 
v_pivot_505_ = lean_array_fget(v___y_504_, v_hi_502_);
lean_inc_n(v_lo_501_, 2);
v___x_506_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_502_, v_pivot_505_, v___y_504_, v_lo_501_, v_lo_501_);
lean_dec(v_pivot_505_);
v_fst_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_fst_507_);
v_snd_508_ = lean_ctor_get(v___x_506_, 1);
lean_inc(v_snd_508_);
lean_dec_ref(v___x_506_);
v___x_509_ = lean_nat_dec_le(v_hi_502_, v_fst_507_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_510_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_499_, v_snd_508_, v_lo_501_, v_fst_507_);
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = lean_nat_add(v_fst_507_, v___x_511_);
lean_dec(v_fst_507_);
v_as_500_ = v___x_510_;
v_lo_501_ = v___x_512_;
goto _start;
}
else
{
lean_dec(v_fst_507_);
lean_dec(v_lo_501_);
return v_snd_508_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_n_534_, lean_object* v_as_535_, lean_object* v_lo_536_, lean_object* v_hi_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_534_, v_as_535_, v_lo_536_, v_hi_537_);
lean_dec(v_hi_537_);
lean_dec(v_n_534_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_env_545_, lean_object* v_as_546_, size_t v_i_547_, size_t v_stop_548_, lean_object* v_b_549_){
_start:
{
lean_object* v___y_551_; lean_object* v___y_556_; lean_object* v___y_557_; lean_object* v___y_558_; uint8_t v___x_562_; 
v___x_562_ = lean_usize_dec_eq(v_i_547_, v_stop_548_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; lean_object* v___x_578_; uint8_t v___x_579_; 
v___x_563_ = lean_array_uget_borrowed(v_as_546_, v_i_547_);
v___x_578_ = l_Lean_IR_Decl_name(v___x_563_);
lean_inc_ref(v_env_545_);
v___x_579_ = l_Lean_isDeclMeta(v_env_545_, v___x_578_);
if (v___x_579_ == 0)
{
uint8_t v___x_580_; 
lean_inc_ref(v_env_545_);
v___x_580_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_545_, v___x_578_);
if (v___x_580_ == 0)
{
lean_dec(v___x_578_);
v___y_551_ = v_b_549_;
goto v___jp_550_;
}
else
{
uint8_t v___x_581_; 
v___x_581_ = l_Lean_Compiler_LCNF_isBoxedName(v___x_578_);
if (v___x_581_ == 0)
{
lean_dec(v___x_578_);
goto v___jp_564_;
}
else
{
lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_582_ = l_Lean_Name_getPrefix(v___x_578_);
lean_dec(v___x_578_);
lean_inc_ref(v_env_545_);
v___x_583_ = l_Lean_isExtern(v_env_545_, v___x_582_);
if (v___x_583_ == 0)
{
goto v___jp_564_;
}
else
{
lean_object* v___x_584_; 
lean_inc(v___x_563_);
v___x_584_ = lean_array_push(v_b_549_, v___x_563_);
v___y_551_ = v___x_584_;
goto v___jp_550_;
}
}
}
}
else
{
lean_object* v___x_585_; 
lean_dec(v___x_578_);
lean_inc(v___x_563_);
v___x_585_ = lean_array_push(v_b_549_, v___x_563_);
v___y_551_ = v___x_585_;
goto v___jp_550_;
}
v___jp_564_:
{
if (lean_obj_tag(v___x_563_) == 0)
{
lean_object* v_f_565_; lean_object* v_xs_566_; lean_object* v_type_567_; lean_object* v___x_568_; 
v_f_565_ = lean_ctor_get(v___x_563_, 0);
v_xs_566_ = lean_ctor_get(v___x_563_, 1);
v_type_567_ = lean_ctor_get(v___x_563_, 2);
v___x_568_ = lean_get_export_name_for(v_env_545_, v_f_565_);
if (lean_obj_tag(v___x_568_) == 1)
{
lean_object* v_val_569_; 
v_val_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc(v_val_569_);
lean_dec_ref_known(v___x_568_, 1);
if (lean_obj_tag(v_val_569_) == 1)
{
lean_object* v_str_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; 
v_str_570_ = lean_ctor_get(v_val_569_, 1);
lean_inc_ref(v_str_570_);
lean_dec_ref_known(v_val_569_, 2);
v___x_571_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__2));
v___x_572_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v_str_570_);
v___x_573_ = lean_box(0);
v___x_574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_574_, 0, v___x_572_);
lean_ctor_set(v___x_574_, 1, v___x_573_);
lean_inc(v_type_567_);
lean_inc_ref(v_xs_566_);
lean_inc(v_f_565_);
v___x_575_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_575_, 0, v_f_565_);
lean_ctor_set(v___x_575_, 1, v_xs_566_);
lean_ctor_set(v___x_575_, 2, v_type_567_);
lean_ctor_set(v___x_575_, 3, v___x_574_);
v___x_576_ = lean_array_push(v_b_549_, v___x_575_);
v___y_551_ = v___x_576_;
goto v___jp_550_;
}
else
{
lean_dec(v_val_569_);
lean_inc(v_f_565_);
lean_inc_ref(v_xs_566_);
lean_inc(v_type_567_);
v___y_556_ = v_type_567_;
v___y_557_ = v_xs_566_;
v___y_558_ = v_f_565_;
goto v___jp_555_;
}
}
else
{
lean_dec(v___x_568_);
lean_inc(v_f_565_);
lean_inc_ref(v_xs_566_);
lean_inc(v_type_567_);
v___y_556_ = v_type_567_;
v___y_557_ = v_xs_566_;
v___y_558_ = v_f_565_;
goto v___jp_555_;
}
}
else
{
lean_object* v___x_577_; 
lean_inc(v___x_563_);
v___x_577_ = lean_array_push(v_b_549_, v___x_563_);
v___y_551_ = v___x_577_;
goto v___jp_550_;
}
}
}
else
{
lean_dec_ref(v_env_545_);
return v_b_549_;
}
v___jp_550_:
{
size_t v___x_552_; size_t v___x_553_; 
v___x_552_ = ((size_t)1ULL);
v___x_553_ = lean_usize_add(v_i_547_, v___x_552_);
v_i_547_ = v___x_553_;
v_b_549_ = v___y_551_;
goto _start;
}
v___jp_555_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_559_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___closed__0));
v___x_560_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_560_, 0, v___y_558_);
lean_ctor_set(v___x_560_, 1, v___y_557_);
lean_ctor_set(v___x_560_, 2, v___y_556_);
lean_ctor_set(v___x_560_, 3, v___x_559_);
v___x_561_ = lean_array_push(v_b_549_, v___x_560_);
v___y_551_ = v___x_561_;
goto v___jp_550_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_env_586_, lean_object* v_as_587_, lean_object* v_i_588_, lean_object* v_stop_589_, lean_object* v_b_590_){
_start:
{
size_t v_i_boxed_591_; size_t v_stop_boxed_592_; lean_object* v_res_593_; 
v_i_boxed_591_ = lean_unbox_usize(v_i_588_);
lean_dec(v_i_588_);
v_stop_boxed_592_ = lean_unbox_usize(v_stop_589_);
lean_dec(v_stop_589_);
v_res_593_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_586_, v_as_587_, v_i_boxed_591_, v_stop_boxed_592_, v_b_590_);
lean_dec_ref(v_as_587_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(lean_object* v_env_596_, lean_object* v_as_597_, lean_object* v_start_598_, lean_object* v_stop_599_){
_start:
{
lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_600_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v___x_601_ = lean_nat_dec_lt(v_start_598_, v_stop_599_);
if (v___x_601_ == 0)
{
lean_dec_ref(v_env_596_);
return v___x_600_;
}
else
{
lean_object* v___x_602_; uint8_t v___x_603_; 
v___x_602_ = lean_array_get_size(v_as_597_);
v___x_603_ = lean_nat_dec_le(v_stop_599_, v___x_602_);
if (v___x_603_ == 0)
{
uint8_t v___x_604_; 
v___x_604_ = lean_nat_dec_lt(v_start_598_, v___x_602_);
if (v___x_604_ == 0)
{
lean_dec_ref(v_env_596_);
return v___x_600_;
}
else
{
size_t v___x_605_; size_t v___x_606_; lean_object* v___x_607_; 
v___x_605_ = lean_usize_of_nat(v_start_598_);
v___x_606_ = lean_usize_of_nat(v___x_602_);
v___x_607_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_596_, v_as_597_, v___x_605_, v___x_606_, v___x_600_);
return v___x_607_;
}
}
else
{
size_t v___x_608_; size_t v___x_609_; lean_object* v___x_610_; 
v___x_608_ = lean_usize_of_nat(v_start_598_);
v___x_609_ = lean_usize_of_nat(v_stop_599_);
v___x_610_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0_spec__0(v_env_596_, v_as_597_, v___x_608_, v___x_609_, v___x_600_);
return v___x_610_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___boxed(lean_object* v_env_611_, lean_object* v_as_612_, lean_object* v_start_613_, lean_object* v_stop_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_611_, v_as_612_, v_start_613_, v_stop_614_);
lean_dec(v_stop_614_);
lean_dec(v_start_613_);
lean_dec_ref(v_as_612_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(lean_object* v_x_616_, lean_object* v_x_617_){
_start:
{
if (lean_obj_tag(v_x_617_) == 0)
{
return v_x_616_;
}
else
{
lean_object* v_head_618_; lean_object* v_tail_619_; lean_object* v___x_620_; 
v_head_618_ = lean_ctor_get(v_x_617_, 0);
lean_inc(v_head_618_);
v_tail_619_ = lean_ctor_get(v_x_617_, 1);
lean_inc(v_tail_619_);
lean_dec_ref_known(v_x_617_, 2);
v___x_620_ = lean_array_push(v_x_616_, v_head_618_);
v_x_616_ = v___x_620_;
v_x_617_ = v_tail_619_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_env_622_, lean_object* v_s_623_, lean_object* v_entries_624_){
_start:
{
lean_object* v___y_626_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v_decls_636_; lean_object* v___x_637_; lean_object* v___y_639_; lean_object* v___y_640_; uint8_t v___x_642_; 
v___x_634_ = lean_unsigned_to_nat(0u);
v___x_635_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
v_decls_636_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_635_, v_entries_624_);
v___x_637_ = lean_array_get_size(v_decls_636_);
v___x_642_ = lean_nat_dec_eq(v___x_637_, v___x_634_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___y_646_; uint8_t v___x_648_; 
v___x_643_ = lean_unsigned_to_nat(1u);
v___x_644_ = lean_nat_sub(v___x_637_, v___x_643_);
v___x_648_ = lean_nat_dec_le(v___x_634_, v___x_644_);
if (v___x_648_ == 0)
{
lean_inc(v___x_644_);
v___y_646_ = v___x_644_;
goto v___jp_645_;
}
else
{
v___y_646_ = v___x_634_;
goto v___jp_645_;
}
v___jp_645_:
{
uint8_t v___x_647_; 
v___x_647_ = lean_nat_dec_le(v___y_646_, v___x_644_);
if (v___x_647_ == 0)
{
lean_dec(v___x_644_);
lean_inc(v___y_646_);
v___y_639_ = v___y_646_;
v___y_640_ = v___y_646_;
goto v___jp_638_;
}
else
{
v___y_639_ = v___y_646_;
v___y_640_ = v___x_644_;
goto v___jp_638_;
}
}
}
else
{
v___y_626_ = v_decls_636_;
goto v___jp_625_;
}
v___jp_625_:
{
lean_object* v___x_627_; uint8_t v_isModule_628_; 
v___x_627_ = l_Lean_Environment_header(v_env_622_);
v_isModule_628_ = lean_ctor_get_uint8(v___x_627_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_627_);
if (v_isModule_628_ == 0)
{
lean_object* v___x_629_; 
lean_dec_ref(v_env_622_);
lean_inc_ref_n(v___y_626_, 2);
v___x_629_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_629_, 0, v___y_626_);
lean_ctor_set(v___x_629_, 1, v___y_626_);
lean_ctor_set(v___x_629_, 2, v___y_626_);
return v___x_629_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_630_ = lean_unsigned_to_nat(0u);
v___x_631_ = lean_array_get_size(v___y_626_);
v___x_632_ = l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0(v_env_622_, v___y_626_, v___x_630_, v___x_631_);
lean_dec_ref(v___y_626_);
lean_inc_ref_n(v___x_632_, 2);
v___x_633_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_633_, 0, v___x_632_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
lean_ctor_set(v___x_633_, 2, v___x_632_);
return v___x_633_;
}
}
v___jp_638_:
{
lean_object* v___x_641_; 
v___x_641_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v___x_637_, v_decls_636_, v___y_639_, v___y_640_);
lean_dec(v___y_640_);
v___y_626_ = v___x_641_;
goto v___jp_625_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_env_649_, lean_object* v_s_650_, lean_object* v_entries_651_){
_start:
{
lean_object* v_res_652_; 
v_res_652_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_env_649_, v_s_650_, v_entries_651_);
lean_dec_ref(v_s_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__1_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_es_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = lean_array_mk(v_es_653_);
return v___x_654_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(lean_object* v_keys_655_, lean_object* v_i_656_, lean_object* v_k_657_){
_start:
{
lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_658_ = lean_array_get_size(v_keys_655_);
v___x_659_ = lean_nat_dec_lt(v_i_656_, v___x_658_);
if (v___x_659_ == 0)
{
lean_dec(v_i_656_);
return v___x_659_;
}
else
{
lean_object* v_k_x27_660_; uint8_t v___x_661_; 
v_k_x27_660_ = lean_array_fget_borrowed(v_keys_655_, v_i_656_);
v___x_661_ = lean_name_eq(v_k_657_, v_k_x27_660_);
if (v___x_661_ == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_662_ = lean_unsigned_to_nat(1u);
v___x_663_ = lean_nat_add(v_i_656_, v___x_662_);
lean_dec(v_i_656_);
v_i_656_ = v___x_663_;
goto _start;
}
else
{
lean_dec(v_i_656_);
return v___x_659_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg___boxed(lean_object* v_keys_665_, lean_object* v_i_666_, lean_object* v_k_667_){
_start:
{
uint8_t v_res_668_; lean_object* v_r_669_; 
v_res_668_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_keys_665_, v_i_666_, v_k_667_);
lean_dec(v_k_667_);
lean_dec_ref(v_keys_665_);
v_r_669_ = lean_box(v_res_668_);
return v_r_669_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(lean_object* v_x_670_, size_t v_x_671_, lean_object* v_x_672_){
_start:
{
if (lean_obj_tag(v_x_670_) == 0)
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
default: 
{
uint8_t v___x_685_; 
v___x_685_ = 0;
return v___x_685_;
}
}
}
else
{
lean_object* v_ks_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v_ks_686_ = lean_ctor_get(v_x_670_, 0);
v___x_687_ = lean_unsigned_to_nat(0u);
v___x_688_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_ks_686_, v___x_687_, v_x_672_);
return v___x_688_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg___boxed(lean_object* v_x_689_, lean_object* v_x_690_, lean_object* v_x_691_){
_start:
{
size_t v_x_2190__boxed_692_; uint8_t v_res_693_; lean_object* v_r_694_; 
v_x_2190__boxed_692_ = lean_unbox_usize(v_x_690_);
lean_dec(v_x_690_);
v_res_693_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_689_, v_x_2190__boxed_692_, v_x_691_);
lean_dec(v_x_691_);
lean_dec_ref(v_x_689_);
v_r_694_ = lean_box(v_res_693_);
return v_r_694_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(lean_object* v_x_695_, lean_object* v_x_696_){
_start:
{
uint64_t v___y_698_; 
if (lean_obj_tag(v_x_696_) == 0)
{
uint64_t v___x_701_; 
v___x_701_ = 1723ULL;
v___y_698_ = v___x_701_;
goto v___jp_697_;
}
else
{
uint64_t v_hash_702_; 
v_hash_702_ = lean_ctor_get_uint64(v_x_696_, sizeof(void*)*2);
v___y_698_ = v_hash_702_;
goto v___jp_697_;
}
v___jp_697_:
{
size_t v___x_699_; uint8_t v___x_700_; 
v___x_699_ = lean_uint64_to_usize(v___y_698_);
v___x_700_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_695_, v___x_699_, v_x_696_);
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v_x_703_, lean_object* v_x_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_703_, v_x_704_);
lean_dec(v_x_704_);
lean_dec_ref(v_x_703_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x1_707_, lean_object* v_x2_708_){
_start:
{
lean_object* v___x_709_; uint8_t v___x_710_; 
v___x_709_ = l_Lean_IR_Decl_name(v_x2_708_);
v___x_710_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x1_707_, v___x_709_);
lean_dec(v___x_709_);
if (v___x_710_ == 0)
{
uint8_t v___x_711_; 
v___x_711_ = 1;
return v___x_711_;
}
else
{
uint8_t v___x_712_; 
v___x_712_ = 0;
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x1_713_, lean_object* v_x2_714_){
_start:
{
uint8_t v_res_715_; lean_object* v_r_716_; 
v_res_715_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__2_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x1_713_, v_x2_714_);
lean_dec_ref(v_x2_714_);
lean_dec_ref(v_x1_713_);
v_r_716_ = lean_box(v_res_715_);
return v_r_716_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_x_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_x_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(v_x_721_);
lean_dec_ref(v_x_721_);
return v_res_722_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(lean_object* v_x_723_, lean_object* v_x_724_, lean_object* v_x_725_, lean_object* v_x_726_){
_start:
{
lean_object* v_ks_727_; lean_object* v_vs_728_; lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_752_; 
v_ks_727_ = lean_ctor_get(v_x_723_, 0);
v_vs_728_ = lean_ctor_get(v_x_723_, 1);
v_isSharedCheck_752_ = !lean_is_exclusive(v_x_723_);
if (v_isSharedCheck_752_ == 0)
{
v___x_730_ = v_x_723_;
v_isShared_731_ = v_isSharedCheck_752_;
goto v_resetjp_729_;
}
else
{
lean_inc(v_vs_728_);
lean_inc(v_ks_727_);
lean_dec(v_x_723_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_752_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v___x_732_; uint8_t v___x_733_; 
v___x_732_ = lean_array_get_size(v_ks_727_);
v___x_733_ = lean_nat_dec_lt(v_x_724_, v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_737_; 
lean_dec(v_x_724_);
v___x_734_ = lean_array_push(v_ks_727_, v_x_725_);
v___x_735_ = lean_array_push(v_vs_728_, v_x_726_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_735_);
lean_ctor_set(v___x_730_, 0, v___x_734_);
v___x_737_ = v___x_730_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v___x_735_);
v___x_737_ = v_reuseFailAlloc_738_;
goto v_reusejp_736_;
}
v_reusejp_736_:
{
return v___x_737_;
}
}
else
{
lean_object* v_k_x27_739_; uint8_t v___x_740_; 
v_k_x27_739_ = lean_array_fget_borrowed(v_ks_727_, v_x_724_);
v___x_740_ = lean_name_eq(v_x_725_, v_k_x27_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_742_; 
if (v_isShared_731_ == 0)
{
v___x_742_ = v___x_730_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v_ks_727_);
lean_ctor_set(v_reuseFailAlloc_746_, 1, v_vs_728_);
v___x_742_ = v_reuseFailAlloc_746_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_743_ = lean_unsigned_to_nat(1u);
v___x_744_ = lean_nat_add(v_x_724_, v___x_743_);
lean_dec(v_x_724_);
v_x_723_ = v___x_742_;
v_x_724_ = v___x_744_;
goto _start;
}
}
else
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_747_ = lean_array_fset(v_ks_727_, v_x_724_, v_x_725_);
v___x_748_ = lean_array_fset(v_vs_728_, v_x_724_, v_x_726_);
lean_dec(v_x_724_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 1, v___x_748_);
lean_ctor_set(v___x_730_, 0, v___x_747_);
v___x_750_ = v___x_730_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_748_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(lean_object* v_n_753_, lean_object* v_k_754_, lean_object* v_v_755_){
_start:
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = lean_unsigned_to_nat(0u);
v___x_757_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(v_n_753_, v___x_756_, v_k_754_, v_v_755_);
return v___x_757_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(lean_object* v_x_759_, size_t v_x_760_, size_t v_x_761_, lean_object* v_x_762_, lean_object* v_x_763_){
_start:
{
if (lean_obj_tag(v_x_759_) == 0)
{
lean_object* v_es_764_; size_t v___x_765_; size_t v___x_766_; lean_object* v_j_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v_es_764_ = lean_ctor_get(v_x_759_, 0);
v___x_765_ = ((size_t)31ULL);
v___x_766_ = lean_usize_land(v_x_760_, v___x_765_);
v_j_767_ = lean_usize_to_nat(v___x_766_);
v___x_768_ = lean_array_get_size(v_es_764_);
v___x_769_ = lean_nat_dec_lt(v_j_767_, v___x_768_);
if (v___x_769_ == 0)
{
lean_dec(v_j_767_);
lean_dec(v_x_763_);
lean_dec(v_x_762_);
return v_x_759_;
}
else
{
lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_808_; 
lean_inc_ref(v_es_764_);
v_isSharedCheck_808_ = !lean_is_exclusive(v_x_759_);
if (v_isSharedCheck_808_ == 0)
{
lean_object* v_unused_809_; 
v_unused_809_ = lean_ctor_get(v_x_759_, 0);
lean_dec(v_unused_809_);
v___x_771_ = v_x_759_;
v_isShared_772_ = v_isSharedCheck_808_;
goto v_resetjp_770_;
}
else
{
lean_dec(v_x_759_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_808_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v_v_773_; lean_object* v___x_774_; lean_object* v_xs_x27_775_; lean_object* v___y_777_; 
v_v_773_ = lean_array_fget(v_es_764_, v_j_767_);
v___x_774_ = lean_box(0);
v_xs_x27_775_ = lean_array_fset(v_es_764_, v_j_767_, v___x_774_);
switch(lean_obj_tag(v_v_773_))
{
case 0:
{
lean_object* v_key_782_; lean_object* v_val_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_793_; 
v_key_782_ = lean_ctor_get(v_v_773_, 0);
v_val_783_ = lean_ctor_get(v_v_773_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v_v_773_);
if (v_isSharedCheck_793_ == 0)
{
v___x_785_ = v_v_773_;
v_isShared_786_ = v_isSharedCheck_793_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_val_783_);
lean_inc(v_key_782_);
lean_dec(v_v_773_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_793_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
uint8_t v___x_787_; 
v___x_787_ = lean_name_eq(v_x_762_, v_key_782_);
if (v___x_787_ == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; 
lean_del_object(v___x_785_);
v___x_788_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_782_, v_val_783_, v_x_762_, v_x_763_);
v___x_789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
v___y_777_ = v___x_789_;
goto v___jp_776_;
}
else
{
lean_object* v___x_791_; 
lean_dec(v_val_783_);
lean_dec(v_key_782_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 1, v_x_763_);
lean_ctor_set(v___x_785_, 0, v_x_762_);
v___x_791_ = v___x_785_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v_x_762_);
lean_ctor_set(v_reuseFailAlloc_792_, 1, v_x_763_);
v___x_791_ = v_reuseFailAlloc_792_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
v___y_777_ = v___x_791_;
goto v___jp_776_;
}
}
}
}
case 1:
{
lean_object* v_node_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_806_; 
v_node_794_ = lean_ctor_get(v_v_773_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v_v_773_);
if (v_isSharedCheck_806_ == 0)
{
v___x_796_ = v_v_773_;
v_isShared_797_ = v_isSharedCheck_806_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_node_794_);
lean_dec(v_v_773_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_806_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
size_t v___x_798_; size_t v___x_799_; size_t v___x_800_; size_t v___x_801_; lean_object* v___x_802_; lean_object* v___x_804_; 
v___x_798_ = ((size_t)5ULL);
v___x_799_ = lean_usize_shift_right(v_x_760_, v___x_798_);
v___x_800_ = ((size_t)1ULL);
v___x_801_ = lean_usize_add(v_x_761_, v___x_800_);
v___x_802_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_node_794_, v___x_799_, v___x_801_, v_x_762_, v_x_763_);
if (v_isShared_797_ == 0)
{
lean_ctor_set(v___x_796_, 0, v___x_802_);
v___x_804_ = v___x_796_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v___x_802_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
v___y_777_ = v___x_804_;
goto v___jp_776_;
}
}
}
default: 
{
lean_object* v___x_807_; 
v___x_807_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_807_, 0, v_x_762_);
lean_ctor_set(v___x_807_, 1, v_x_763_);
v___y_777_ = v___x_807_;
goto v___jp_776_;
}
}
v___jp_776_:
{
lean_object* v___x_778_; lean_object* v___x_780_; 
v___x_778_ = lean_array_fset(v_xs_x27_775_, v_j_767_, v___y_777_);
lean_dec(v_j_767_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 0, v___x_778_);
v___x_780_ = v___x_771_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v___x_778_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
}
}
}
else
{
lean_object* v_ks_810_; lean_object* v_vs_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_829_; 
v_ks_810_ = lean_ctor_get(v_x_759_, 0);
v_vs_811_ = lean_ctor_get(v_x_759_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_x_759_);
if (v_isSharedCheck_829_ == 0)
{
v___x_813_ = v_x_759_;
v_isShared_814_ = v_isSharedCheck_829_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_vs_811_);
lean_inc(v_ks_810_);
lean_dec(v_x_759_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_829_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_ks_810_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_vs_811_);
v___x_816_ = v_reuseFailAlloc_828_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v_newNode_817_; size_t v___x_818_; uint8_t v___x_819_; 
v_newNode_817_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(v___x_816_, v_x_762_, v_x_763_);
v___x_818_ = ((size_t)7ULL);
v___x_819_ = lean_usize_dec_le(v___x_818_, v_x_761_);
if (v___x_819_ == 0)
{
lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_820_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_817_);
v___x_821_ = lean_unsigned_to_nat(4u);
v___x_822_ = lean_nat_dec_lt(v___x_820_, v___x_821_);
lean_dec(v___x_820_);
if (v___x_822_ == 0)
{
lean_object* v_ks_823_; lean_object* v_vs_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v_ks_823_ = lean_ctor_get(v_newNode_817_, 0);
lean_inc_ref(v_ks_823_);
v_vs_824_ = lean_ctor_get(v_newNode_817_, 1);
lean_inc_ref(v_vs_824_);
lean_dec_ref(v_newNode_817_);
v___x_825_ = lean_unsigned_to_nat(0u);
v___x_826_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___closed__0);
v___x_827_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_x_761_, v_ks_823_, v_vs_824_, v___x_825_, v___x_826_);
lean_dec_ref(v_vs_824_);
lean_dec_ref(v_ks_823_);
return v___x_827_;
}
else
{
return v_newNode_817_;
}
}
else
{
return v_newNode_817_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(size_t v_depth_830_, lean_object* v_keys_831_, lean_object* v_vals_832_, lean_object* v_i_833_, lean_object* v_entries_834_){
_start:
{
lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_835_ = lean_array_get_size(v_keys_831_);
v___x_836_ = lean_nat_dec_lt(v_i_833_, v___x_835_);
if (v___x_836_ == 0)
{
lean_dec(v_i_833_);
return v_entries_834_;
}
else
{
lean_object* v_k_837_; lean_object* v_v_838_; uint64_t v___y_840_; 
v_k_837_ = lean_array_fget_borrowed(v_keys_831_, v_i_833_);
v_v_838_ = lean_array_fget_borrowed(v_vals_832_, v_i_833_);
if (lean_obj_tag(v_k_837_) == 0)
{
uint64_t v___x_851_; 
v___x_851_ = 1723ULL;
v___y_840_ = v___x_851_;
goto v___jp_839_;
}
else
{
uint64_t v_hash_852_; 
v_hash_852_ = lean_ctor_get_uint64(v_k_837_, sizeof(void*)*2);
v___y_840_ = v_hash_852_;
goto v___jp_839_;
}
v___jp_839_:
{
size_t v_h_841_; size_t v___x_842_; lean_object* v___x_843_; size_t v___x_844_; size_t v___x_845_; size_t v___x_846_; size_t v_h_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v_h_841_ = lean_uint64_to_usize(v___y_840_);
v___x_842_ = ((size_t)5ULL);
v___x_843_ = lean_unsigned_to_nat(1u);
v___x_844_ = ((size_t)1ULL);
v___x_845_ = lean_usize_sub(v_depth_830_, v___x_844_);
v___x_846_ = lean_usize_mul(v___x_842_, v___x_845_);
v_h_847_ = lean_usize_shift_right(v_h_841_, v___x_846_);
v___x_848_ = lean_nat_add(v_i_833_, v___x_843_);
lean_dec(v_i_833_);
lean_inc(v_v_838_);
lean_inc(v_k_837_);
v___x_849_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_entries_834_, v_h_847_, v_depth_830_, v_k_837_, v_v_838_);
v_i_833_ = v___x_848_;
v_entries_834_ = v___x_849_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_depth_853_, lean_object* v_keys_854_, lean_object* v_vals_855_, lean_object* v_i_856_, lean_object* v_entries_857_){
_start:
{
size_t v_depth_boxed_858_; lean_object* v_res_859_; 
v_depth_boxed_858_ = lean_unbox_usize(v_depth_853_);
lean_dec(v_depth_853_);
v_res_859_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_depth_boxed_858_, v_keys_854_, v_vals_855_, v_i_856_, v_entries_857_);
lean_dec_ref(v_vals_855_);
lean_dec_ref(v_keys_854_);
return v_res_859_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg___boxed(lean_object* v_x_860_, lean_object* v_x_861_, lean_object* v_x_862_, lean_object* v_x_863_, lean_object* v_x_864_){
_start:
{
size_t v_x_2351__boxed_865_; size_t v_x_2352__boxed_866_; lean_object* v_res_867_; 
v_x_2351__boxed_865_ = lean_unbox_usize(v_x_861_);
lean_dec(v_x_861_);
v_x_2352__boxed_866_ = lean_unbox_usize(v_x_862_);
lean_dec(v_x_862_);
v_res_867_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_860_, v_x_2351__boxed_865_, v_x_2352__boxed_866_, v_x_863_, v_x_864_);
return v_res_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(lean_object* v_x_868_, lean_object* v_x_869_, lean_object* v_x_870_){
_start:
{
uint64_t v___y_872_; 
if (lean_obj_tag(v_x_869_) == 0)
{
uint64_t v___x_876_; 
v___x_876_ = 1723ULL;
v___y_872_ = v___x_876_;
goto v___jp_871_;
}
else
{
uint64_t v_hash_877_; 
v_hash_877_ = lean_ctor_get_uint64(v_x_869_, sizeof(void*)*2);
v___y_872_ = v_hash_877_;
goto v___jp_871_;
}
v___jp_871_:
{
size_t v___x_873_; size_t v___x_874_; lean_object* v___x_875_; 
v___x_873_ = lean_uint64_to_usize(v___y_872_);
v___x_874_ = ((size_t)1ULL);
v___x_875_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_868_, v___x_873_, v___x_874_, v_x_869_, v_x_870_);
return v___x_875_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(lean_object* v_s_878_, lean_object* v_d_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = l_Lean_IR_Decl_name(v_d_879_);
v___x_881_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_s_878_, v___x_880_, v_d_879_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__11_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_));
v___x_911_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2____boxed(lean_object* v_a_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2_();
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(lean_object* v_n_914_, lean_object* v_as_915_, lean_object* v_lo_916_, lean_object* v_hi_917_, lean_object* v_w_918_, lean_object* v_hlo_919_, lean_object* v_hhi_920_){
_start:
{
lean_object* v___x_921_; 
v___x_921_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v_n_914_, v_as_915_, v_lo_916_, v_hi_917_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___boxed(lean_object* v_n_922_, lean_object* v_as_923_, lean_object* v_lo_924_, lean_object* v_hi_925_, lean_object* v_w_926_, lean_object* v_hlo_927_, lean_object* v_hhi_928_){
_start:
{
lean_object* v_res_929_; 
v_res_929_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2(v_n_922_, v_as_923_, v_lo_924_, v_hi_925_, v_w_926_, v_hlo_927_, v_hhi_928_);
lean_dec(v_hi_925_);
lean_dec(v_n_922_);
return v_res_929_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(lean_object* v_00_u03b2_930_, lean_object* v_x_931_, lean_object* v_x_932_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v_x_931_, v_x_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___boxed(lean_object* v_00_u03b2_934_, lean_object* v_x_935_, lean_object* v_x_936_){
_start:
{
uint8_t v_res_937_; lean_object* v_r_938_; 
v_res_937_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3(v_00_u03b2_934_, v_x_935_, v_x_936_);
lean_dec(v_x_936_);
lean_dec_ref(v_x_935_);
v_r_938_ = lean_box(v_res_937_);
return v_r_938_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b2_939_, lean_object* v_x_940_, lean_object* v_x_941_, lean_object* v_x_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4___redArg(v_x_940_, v_x_941_, v_x_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3(lean_object* v_n_944_, lean_object* v_lo_945_, lean_object* v_hi_946_, lean_object* v_hhi_947_, lean_object* v_pivot_948_, lean_object* v_as_949_, lean_object* v_i_950_, lean_object* v_k_951_, lean_object* v_ilo_952_, lean_object* v_ik_953_, lean_object* v_w_954_){
_start:
{
lean_object* v___x_955_; 
v___x_955_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___redArg(v_hi_946_, v_pivot_948_, v_as_949_, v_i_950_, v_k_951_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3___boxed(lean_object* v_n_956_, lean_object* v_lo_957_, lean_object* v_hi_958_, lean_object* v_hhi_959_, lean_object* v_pivot_960_, lean_object* v_as_961_, lean_object* v_i_962_, lean_object* v_k_963_, lean_object* v_ilo_964_, lean_object* v_ik_965_, lean_object* v_w_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2_spec__3(v_n_956_, v_lo_957_, v_hi_958_, v_hhi_959_, v_pivot_960_, v_as_961_, v_i_962_, v_k_963_, v_ilo_964_, v_ik_965_, v_w_966_);
lean_dec_ref(v_pivot_960_);
lean_dec(v_hi_958_);
lean_dec(v_lo_957_);
lean_dec(v_n_956_);
return v_res_967_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5(lean_object* v_00_u03b2_968_, lean_object* v_x_969_, size_t v_x_970_, lean_object* v_x_971_){
_start:
{
uint8_t v___x_972_; 
v___x_972_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___redArg(v_x_969_, v_x_970_, v_x_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5___boxed(lean_object* v_00_u03b2_973_, lean_object* v_x_974_, lean_object* v_x_975_, lean_object* v_x_976_){
_start:
{
size_t v_x_2636__boxed_977_; uint8_t v_res_978_; lean_object* v_r_979_; 
v_x_2636__boxed_977_ = lean_unbox_usize(v_x_975_);
lean_dec(v_x_975_);
v_res_978_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5(v_00_u03b2_973_, v_x_974_, v_x_2636__boxed_977_, v_x_976_);
lean_dec(v_x_976_);
lean_dec_ref(v_x_974_);
v_r_979_ = lean_box(v_res_978_);
return v_r_979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7(lean_object* v_00_u03b2_980_, lean_object* v_x_981_, size_t v_x_982_, size_t v_x_983_, lean_object* v_x_984_, lean_object* v_x_985_){
_start:
{
lean_object* v___x_986_; 
v___x_986_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___redArg(v_x_981_, v_x_982_, v_x_983_, v_x_984_, v_x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7___boxed(lean_object* v_00_u03b2_987_, lean_object* v_x_988_, lean_object* v_x_989_, lean_object* v_x_990_, lean_object* v_x_991_, lean_object* v_x_992_){
_start:
{
size_t v_x_2647__boxed_993_; size_t v_x_2648__boxed_994_; lean_object* v_res_995_; 
v_x_2647__boxed_993_ = lean_unbox_usize(v_x_989_);
lean_dec(v_x_989_);
v_x_2648__boxed_994_ = lean_unbox_usize(v_x_990_);
lean_dec(v_x_990_);
v_res_995_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7(v_00_u03b2_987_, v_x_988_, v_x_2647__boxed_993_, v_x_2648__boxed_994_, v_x_991_, v_x_992_);
return v_res_995_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6(lean_object* v_00_u03b2_996_, lean_object* v_keys_997_, lean_object* v_vals_998_, lean_object* v_heq_999_, lean_object* v_i_1000_, lean_object* v_k_1001_){
_start:
{
uint8_t v___x_1002_; 
v___x_1002_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___redArg(v_keys_997_, v_i_1000_, v_k_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6___boxed(lean_object* v_00_u03b2_1003_, lean_object* v_keys_1004_, lean_object* v_vals_1005_, lean_object* v_heq_1006_, lean_object* v_i_1007_, lean_object* v_k_1008_){
_start:
{
uint8_t v_res_1009_; lean_object* v_r_1010_; 
v_res_1009_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3_spec__5_spec__6(v_00_u03b2_1003_, v_keys_1004_, v_vals_1005_, v_heq_1006_, v_i_1007_, v_k_1008_);
lean_dec(v_k_1008_);
lean_dec_ref(v_vals_1005_);
lean_dec_ref(v_keys_1004_);
v_r_1010_ = lean_box(v_res_1009_);
return v_r_1010_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9(lean_object* v_00_u03b2_1011_, lean_object* v_n_1012_, lean_object* v_k_1013_, lean_object* v_v_1014_){
_start:
{
lean_object* v___x_1015_; 
v___x_1015_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9___redArg(v_n_1012_, v_k_1013_, v_v_1014_);
return v___x_1015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10(lean_object* v_00_u03b2_1016_, size_t v_depth_1017_, lean_object* v_keys_1018_, lean_object* v_vals_1019_, lean_object* v_heq_1020_, lean_object* v_i_1021_, lean_object* v_entries_1022_){
_start:
{
lean_object* v___x_1023_; 
v___x_1023_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___redArg(v_depth_1017_, v_keys_1018_, v_vals_1019_, v_i_1021_, v_entries_1022_);
return v___x_1023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b2_1024_, lean_object* v_depth_1025_, lean_object* v_keys_1026_, lean_object* v_vals_1027_, lean_object* v_heq_1028_, lean_object* v_i_1029_, lean_object* v_entries_1030_){
_start:
{
size_t v_depth_boxed_1031_; lean_object* v_res_1032_; 
v_depth_boxed_1031_ = lean_unbox_usize(v_depth_1025_);
lean_dec(v_depth_1025_);
v_res_1032_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__10(v_00_u03b2_1024_, v_depth_boxed_1031_, v_keys_1026_, v_vals_1027_, v_heq_1028_, v_i_1029_, v_entries_1030_);
lean_dec_ref(v_vals_1027_);
lean_dec_ref(v_keys_1026_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10(lean_object* v_00_u03b2_1033_, lean_object* v_x_1034_, lean_object* v_x_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_){
_start:
{
lean_object* v___x_1038_; 
v___x_1038_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__4_spec__7_spec__9_spec__10___redArg(v_x_1034_, v_x_1035_, v_x_1036_, v_x_1037_);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_hi_1050_, lean_object* v_pivot_1051_, lean_object* v_as_1052_, lean_object* v_i_1053_, lean_object* v_k_1054_){
_start:
{
uint8_t v___x_1055_; 
v___x_1055_ = lean_nat_dec_lt(v_k_1054_, v_hi_1050_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; lean_object* v___x_1057_; 
lean_dec(v_k_1054_);
v___x_1056_ = lean_array_fswap(v_as_1052_, v_i_1053_, v_hi_1050_);
v___x_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1057_, 0, v_i_1053_);
lean_ctor_set(v___x_1057_, 1, v___x_1056_);
return v___x_1057_;
}
else
{
lean_object* v___x_1058_; lean_object* v_fst_1059_; lean_object* v_fst_1060_; uint8_t v___x_1061_; 
v___x_1058_ = lean_array_fget_borrowed(v_as_1052_, v_k_1054_);
v_fst_1059_ = lean_ctor_get(v___x_1058_, 0);
v_fst_1060_ = lean_ctor_get(v_pivot_1051_, 0);
v___x_1061_ = l_Lean_Name_quickLt(v_fst_1059_, v_fst_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = lean_unsigned_to_nat(1u);
v___x_1063_ = lean_nat_add(v_k_1054_, v___x_1062_);
lean_dec(v_k_1054_);
v_k_1054_ = v___x_1063_;
goto _start;
}
else
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1065_ = lean_array_fswap(v_as_1052_, v_i_1053_, v_k_1054_);
v___x_1066_ = lean_unsigned_to_nat(1u);
v___x_1067_ = lean_nat_add(v_i_1053_, v___x_1066_);
lean_dec(v_i_1053_);
v___x_1068_ = lean_nat_add(v_k_1054_, v___x_1066_);
lean_dec(v_k_1054_);
v_as_1052_ = v___x_1065_;
v_i_1053_ = v___x_1067_;
v_k_1054_ = v___x_1068_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_hi_1070_, lean_object* v_pivot_1071_, lean_object* v_as_1072_, lean_object* v_i_1073_, lean_object* v_k_1074_){
_start:
{
lean_object* v_res_1075_; 
v_res_1075_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1070_, v_pivot_1071_, v_as_1072_, v_i_1073_, v_k_1074_);
lean_dec_ref(v_pivot_1071_);
lean_dec(v_hi_1070_);
return v_res_1075_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(lean_object* v_a_1076_, lean_object* v_b_1077_){
_start:
{
lean_object* v_fst_1078_; lean_object* v_fst_1079_; uint8_t v___x_1080_; 
v_fst_1078_ = lean_ctor_get(v_a_1076_, 0);
v_fst_1079_ = lean_ctor_get(v_b_1077_, 0);
v___x_1080_ = l_Lean_Name_quickLt(v_fst_1078_, v_fst_1079_);
return v___x_1080_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0___boxed(lean_object* v_a_1081_, lean_object* v_b_1082_){
_start:
{
uint8_t v_res_1083_; lean_object* v_r_1084_; 
v_res_1083_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_a_1081_, v_b_1082_);
lean_dec_ref(v_b_1082_);
lean_dec_ref(v_a_1081_);
v_r_1084_ = lean_box(v_res_1083_);
return v_r_1084_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(lean_object* v_n_1085_, lean_object* v_as_1086_, lean_object* v_lo_1087_, lean_object* v_hi_1088_){
_start:
{
lean_object* v___y_1090_; uint8_t v___x_1100_; 
v___x_1100_ = lean_nat_dec_lt(v_lo_1087_, v_hi_1088_);
if (v___x_1100_ == 0)
{
lean_dec(v_lo_1087_);
return v_as_1086_;
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v_mid_1103_; lean_object* v___y_1105_; lean_object* v___y_1111_; lean_object* v___x_1116_; lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1101_ = lean_nat_add(v_lo_1087_, v_hi_1088_);
v___x_1102_ = lean_unsigned_to_nat(1u);
v_mid_1103_ = lean_nat_shiftr(v___x_1101_, v___x_1102_);
lean_dec(v___x_1101_);
v___x_1116_ = lean_array_fget_borrowed(v_as_1086_, v_mid_1103_);
v___x_1117_ = lean_array_fget_borrowed(v_as_1086_, v_lo_1087_);
v___x_1118_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1116_, v___x_1117_);
if (v___x_1118_ == 0)
{
v___y_1111_ = v_as_1086_;
goto v___jp_1110_;
}
else
{
lean_object* v___x_1119_; 
v___x_1119_ = lean_array_fswap(v_as_1086_, v_lo_1087_, v_mid_1103_);
v___y_1111_ = v___x_1119_;
goto v___jp_1110_;
}
v___jp_1104_:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1106_ = lean_array_fget_borrowed(v___y_1105_, v_mid_1103_);
v___x_1107_ = lean_array_fget_borrowed(v___y_1105_, v_hi_1088_);
v___x_1108_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_dec(v_mid_1103_);
v___y_1090_ = v___y_1105_;
goto v___jp_1089_;
}
else
{
lean_object* v___x_1109_; 
v___x_1109_ = lean_array_fswap(v___y_1105_, v_mid_1103_, v_hi_1088_);
lean_dec(v_mid_1103_);
v___y_1090_ = v___x_1109_;
goto v___jp_1089_;
}
}
v___jp_1110_:
{
lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1112_ = lean_array_fget_borrowed(v___y_1111_, v_hi_1088_);
v___x_1113_ = lean_array_fget_borrowed(v___y_1111_, v_lo_1087_);
v___x_1114_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
v___y_1105_ = v___y_1111_;
goto v___jp_1104_;
}
else
{
lean_object* v___x_1115_; 
v___x_1115_ = lean_array_fswap(v___y_1111_, v_lo_1087_, v_hi_1088_);
v___y_1105_ = v___x_1115_;
goto v___jp_1104_;
}
}
}
v___jp_1089_:
{
lean_object* v_pivot_1091_; lean_object* v___x_1092_; lean_object* v_fst_1093_; lean_object* v_snd_1094_; uint8_t v___x_1095_; 
v_pivot_1091_ = lean_array_fget(v___y_1090_, v_hi_1088_);
lean_inc_n(v_lo_1087_, 2);
v___x_1092_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1088_, v_pivot_1091_, v___y_1090_, v_lo_1087_, v_lo_1087_);
lean_dec(v_pivot_1091_);
v_fst_1093_ = lean_ctor_get(v___x_1092_, 0);
lean_inc(v_fst_1093_);
v_snd_1094_ = lean_ctor_get(v___x_1092_, 1);
lean_inc(v_snd_1094_);
lean_dec_ref(v___x_1092_);
v___x_1095_ = lean_nat_dec_le(v_hi_1088_, v_fst_1093_);
if (v___x_1095_ == 0)
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1085_, v_snd_1094_, v_lo_1087_, v_fst_1093_);
v___x_1097_ = lean_unsigned_to_nat(1u);
v___x_1098_ = lean_nat_add(v_fst_1093_, v___x_1097_);
lean_dec(v_fst_1093_);
v_as_1086_ = v___x_1096_;
v_lo_1087_ = v___x_1098_;
goto _start;
}
else
{
lean_dec(v_fst_1093_);
lean_dec(v_lo_1087_);
return v_snd_1094_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_n_1120_, lean_object* v_as_1121_, lean_object* v_lo_1122_, lean_object* v_hi_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1120_, v_as_1121_, v_lo_1122_, v_hi_1123_);
lean_dec(v_hi_1123_);
lean_dec(v_n_1120_);
return v_res_1124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(lean_object* v_env_1125_, lean_object* v_as_1126_, size_t v_i_1127_, size_t v_stop_1128_, lean_object* v_b_1129_){
_start:
{
lean_object* v___y_1131_; uint8_t v___x_1135_; 
v___x_1135_ = lean_usize_dec_eq(v_i_1127_, v_stop_1128_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v_fst_1137_; uint8_t v___x_1138_; 
v___x_1136_ = lean_array_uget_borrowed(v_as_1126_, v_i_1127_);
v_fst_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc_ref(v_env_1125_);
v___x_1138_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_1125_, v_fst_1137_);
if (v___x_1138_ == 0)
{
v___y_1131_ = v_b_1129_;
goto v___jp_1130_;
}
else
{
lean_object* v___x_1139_; 
lean_inc(v___x_1136_);
v___x_1139_ = lean_array_push(v_b_1129_, v___x_1136_);
v___y_1131_ = v___x_1139_;
goto v___jp_1130_;
}
}
else
{
lean_dec_ref(v_env_1125_);
return v_b_1129_;
}
v___jp_1130_:
{
size_t v___x_1132_; size_t v___x_1133_; 
v___x_1132_ = ((size_t)1ULL);
v___x_1133_ = lean_usize_add(v_i_1127_, v___x_1132_);
v_i_1127_ = v___x_1133_;
v_b_1129_ = v___y_1131_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_1140_, lean_object* v_as_1141_, lean_object* v_i_1142_, lean_object* v_stop_1143_, lean_object* v_b_1144_){
_start:
{
size_t v_i_boxed_1145_; size_t v_stop_boxed_1146_; lean_object* v_res_1147_; 
v_i_boxed_1145_ = lean_unbox_usize(v_i_1142_);
lean_dec(v_i_1142_);
v_stop_boxed_1146_ = lean_unbox_usize(v_stop_1143_);
lean_dec(v_stop_1143_);
v_res_1147_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1140_, v_as_1141_, v_i_boxed_1145_, v_stop_boxed_1146_, v_b_1144_);
lean_dec_ref(v_as_1141_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_env_1152_, lean_object* v_x_1153_, lean_object* v_entries_1154_){
_start:
{
lean_object* v___y_1156_; lean_object* v___y_1157_; lean_object* v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___x_1168_; uint8_t v_isModule_1169_; 
v___x_1168_ = l_Lean_Environment_header(v_env_1152_);
v_isModule_1169_ = lean_ctor_get_uint8(v___x_1168_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1168_);
if (v_isModule_1169_ == 0)
{
lean_object* v___x_1170_; 
lean_dec(v_entries_1154_);
lean_dec_ref(v_env_1152_);
v___x_1170_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__1_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
return v___x_1170_;
}
else
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___y_1174_; lean_object* v___x_1181_; lean_object* v___x_1182_; uint8_t v___x_1183_; 
v___x_1171_ = lean_array_mk(v_entries_1154_);
v___x_1172_ = lean_unsigned_to_nat(0u);
v___x_1181_ = lean_array_get_size(v___x_1171_);
v___x_1182_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3___closed__0_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1183_ = lean_nat_dec_lt(v___x_1172_, v___x_1181_);
if (v___x_1183_ == 0)
{
lean_dec_ref(v___x_1171_);
lean_dec_ref(v_env_1152_);
v___y_1174_ = v___x_1182_;
goto v___jp_1173_;
}
else
{
size_t v___x_1184_; size_t v___x_1185_; lean_object* v___x_1186_; 
v___x_1184_ = ((size_t)0ULL);
v___x_1185_ = lean_usize_of_nat(v___x_1181_);
v___x_1186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__1(v_env_1152_, v___x_1171_, v___x_1184_, v___x_1185_, v___x_1182_);
lean_dec_ref(v___x_1171_);
v___y_1174_ = v___x_1186_;
goto v___jp_1173_;
}
v___jp_1173_:
{
lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1175_ = lean_array_get_size(v___y_1174_);
v___x_1176_ = lean_nat_dec_eq(v___x_1175_, v___x_1172_);
if (v___x_1176_ == 0)
{
lean_object* v___x_1177_; lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1177_ = lean_unsigned_to_nat(1u);
v___x_1178_ = lean_nat_sub(v___x_1175_, v___x_1177_);
v___x_1179_ = lean_nat_dec_le(v___x_1172_, v___x_1178_);
if (v___x_1179_ == 0)
{
lean_inc(v___x_1178_);
v___y_1163_ = v___x_1178_;
v___y_1164_ = v___x_1175_;
v___y_1165_ = v___y_1174_;
v___y_1166_ = v___x_1178_;
goto v___jp_1162_;
}
else
{
v___y_1163_ = v___x_1178_;
v___y_1164_ = v___x_1175_;
v___y_1165_ = v___y_1174_;
v___y_1166_ = v___x_1172_;
goto v___jp_1162_;
}
}
else
{
lean_object* v___x_1180_; 
lean_inc_ref_n(v___y_1174_, 2);
v___x_1180_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1180_, 0, v___y_1174_);
lean_ctor_set(v___x_1180_, 1, v___y_1174_);
lean_ctor_set(v___x_1180_, 2, v___y_1174_);
return v___x_1180_;
}
}
}
v___jp_1155_:
{
lean_object* v___x_1160_; lean_object* v___x_1161_; 
v___x_1160_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v___y_1157_, v___y_1158_, v___y_1156_, v___y_1159_);
lean_dec(v___y_1159_);
lean_dec(v___y_1157_);
lean_inc_ref_n(v___x_1160_, 2);
v___x_1161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1160_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
lean_ctor_set(v___x_1161_, 2, v___x_1160_);
return v___x_1161_;
}
v___jp_1162_:
{
uint8_t v___x_1167_; 
v___x_1167_ = lean_nat_dec_le(v___y_1166_, v___y_1163_);
if (v___x_1167_ == 0)
{
lean_dec(v___y_1163_);
lean_inc(v___y_1166_);
v___y_1156_ = v___y_1166_;
v___y_1157_ = v___y_1164_;
v___y_1158_ = v___y_1165_;
v___y_1159_ = v___y_1166_;
goto v___jp_1155_;
}
else
{
v___y_1156_ = v___y_1166_;
v___y_1157_ = v___y_1164_;
v___y_1158_ = v___y_1165_;
v___y_1159_ = v___y_1163_;
goto v___jp_1155_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_env_1187_, lean_object* v_x_1188_, lean_object* v_entries_1189_){
_start:
{
lean_object* v_res_1190_; 
v_res_1190_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__3_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_env_1187_, v_x_1188_, v_entries_1189_);
lean_dec(v_x_1188_);
return v_res_1190_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(lean_object* v_x1_1191_, lean_object* v_x2_1192_){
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_x1_1197_, lean_object* v_x2_1198_){
_start:
{
uint8_t v_res_1199_; lean_object* v_r_1200_; 
v_res_1199_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___lam__4_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(v_x1_1197_, v_x2_1198_);
lean_dec_ref(v_x2_1198_);
lean_dec(v_x1_1197_);
v_r_1200_ = lean_box(v_res_1199_);
return v_r_1200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; 
v___x_1228_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn___closed__10_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_));
v___x_1229_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_1228_);
return v___x_1229_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2____boxed(lean_object* v_a_1230_){
_start:
{
lean_object* v_res_1231_; 
v_res_1231_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2_();
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(lean_object* v_n_1232_, lean_object* v_as_1233_, lean_object* v_lo_1234_, lean_object* v_hi_1235_, lean_object* v_w_1236_, lean_object* v_hlo_1237_, lean_object* v_hhi_1238_){
_start:
{
lean_object* v___x_1239_; 
v___x_1239_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg(v_n_1232_, v_as_1233_, v_lo_1234_, v_hi_1235_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___boxed(lean_object* v_n_1240_, lean_object* v_as_1241_, lean_object* v_lo_1242_, lean_object* v_hi_1243_, lean_object* v_w_1244_, lean_object* v_hlo_1245_, lean_object* v_hhi_1246_){
_start:
{
lean_object* v_res_1247_; 
v_res_1247_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0(v_n_1240_, v_as_1241_, v_lo_1242_, v_hi_1243_, v_w_1244_, v_hlo_1245_, v_hhi_1246_);
lean_dec(v_hi_1243_);
lean_dec(v_n_1240_);
return v_res_1247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_n_1248_, lean_object* v_lo_1249_, lean_object* v_hi_1250_, lean_object* v_hhi_1251_, lean_object* v_pivot_1252_, lean_object* v_as_1253_, lean_object* v_i_1254_, lean_object* v_k_1255_, lean_object* v_ilo_1256_, lean_object* v_ik_1257_, lean_object* v_w_1258_){
_start:
{
lean_object* v___x_1259_; 
v___x_1259_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___redArg(v_hi_1250_, v_pivot_1252_, v_as_1253_, v_i_1254_, v_k_1255_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_n_1260_, lean_object* v_lo_1261_, lean_object* v_hi_1262_, lean_object* v_hhi_1263_, lean_object* v_pivot_1264_, lean_object* v_as_1265_, lean_object* v_i_1266_, lean_object* v_k_1267_, lean_object* v_ilo_1268_, lean_object* v_ik_1269_, lean_object* v_w_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0_spec__0(v_n_1260_, v_lo_1261_, v_hi_1262_, v_hhi_1263_, v_pivot_1264_, v_as_1265_, v_i_1266_, v_k_1267_, v_ilo_1268_, v_ik_1269_, v_w_1270_);
lean_dec_ref(v_pivot_1264_);
lean_dec(v_hi_1262_);
lean_dec(v_lo_1261_);
lean_dec(v_n_1260_);
return v_res_1271_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(lean_object* v_x_1272_, lean_object* v_x_1273_){
_start:
{
if (lean_obj_tag(v_x_1272_) == 0)
{
if (lean_obj_tag(v_x_1273_) == 0)
{
uint8_t v___x_1274_; 
v___x_1274_ = 1;
return v___x_1274_;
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
if (lean_obj_tag(v_x_1273_) == 0)
{
uint8_t v___x_1276_; 
v___x_1276_ = 0;
return v___x_1276_;
}
else
{
lean_object* v_val_1277_; lean_object* v_val_1278_; uint8_t v___x_1279_; 
v_val_1277_ = lean_ctor_get(v_x_1272_, 0);
v_val_1278_ = lean_ctor_get(v_x_1273_, 0);
v___x_1279_ = lean_nat_dec_eq(v_val_1277_, v_val_1278_);
return v___x_1279_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1___boxed(lean_object* v_x_1280_, lean_object* v_x_1281_){
_start:
{
uint8_t v_res_1282_; lean_object* v_r_1283_; 
v_res_1282_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v_x_1280_, v_x_1281_);
lean_dec(v_x_1281_);
lean_dec(v_x_1280_);
v_r_1283_ = lean_box(v_res_1282_);
return v_r_1283_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(lean_object* v_as_1284_, lean_object* v_k_1285_, lean_object* v_x_1286_, lean_object* v_x_1287_){
_start:
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v_m_1290_; lean_object* v_a_1291_; uint8_t v___x_1292_; 
v___x_1288_ = lean_nat_add(v_x_1286_, v_x_1287_);
v___x_1289_ = lean_unsigned_to_nat(1u);
v_m_1290_ = lean_nat_shiftr(v___x_1288_, v___x_1289_);
lean_dec(v___x_1288_);
v_a_1291_ = lean_array_fget_borrowed(v_as_1284_, v_m_1290_);
v___x_1292_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_a_1291_, v_k_1285_);
if (v___x_1292_ == 0)
{
uint8_t v___x_1293_; 
lean_dec(v_x_1287_);
v___x_1293_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_2973882765____hygCtx___hyg_2__spec__0___redArg___lam__0(v_k_1285_, v_a_1291_);
if (v___x_1293_ == 0)
{
lean_object* v___x_1294_; 
lean_dec(v_m_1290_);
lean_dec(v_x_1286_);
lean_inc(v_a_1291_);
v___x_1294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1294_, 0, v_a_1291_);
return v___x_1294_;
}
else
{
lean_object* v___x_1295_; uint8_t v___x_1296_; 
v___x_1295_ = lean_unsigned_to_nat(0u);
v___x_1296_ = lean_nat_dec_eq(v_m_1290_, v___x_1295_);
if (v___x_1296_ == 0)
{
lean_object* v___x_1297_; uint8_t v___x_1298_; 
v___x_1297_ = lean_nat_sub(v_m_1290_, v___x_1289_);
lean_dec(v_m_1290_);
v___x_1298_ = lean_nat_dec_lt(v___x_1297_, v_x_1286_);
if (v___x_1298_ == 0)
{
v_x_1287_ = v___x_1297_;
goto _start;
}
else
{
lean_object* v___x_1300_; 
lean_dec(v___x_1297_);
lean_dec(v_x_1286_);
v___x_1300_ = lean_box(0);
return v___x_1300_;
}
}
else
{
lean_object* v___x_1301_; 
lean_dec(v_m_1290_);
lean_dec(v_x_1286_);
v___x_1301_ = lean_box(0);
return v___x_1301_;
}
}
}
else
{
lean_object* v___x_1302_; uint8_t v___x_1303_; 
lean_dec(v_x_1286_);
v___x_1302_ = lean_nat_add(v_m_1290_, v___x_1289_);
lean_dec(v_m_1290_);
v___x_1303_ = lean_nat_dec_le(v___x_1302_, v_x_1287_);
if (v___x_1303_ == 0)
{
lean_object* v___x_1304_; 
lean_dec(v___x_1302_);
lean_dec(v_x_1287_);
v___x_1304_ = lean_box(0);
return v___x_1304_;
}
else
{
v_x_1286_ = v___x_1302_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg___boxed(lean_object* v_as_1306_, lean_object* v_k_1307_, lean_object* v_x_1308_, lean_object* v_x_1309_){
_start:
{
lean_object* v_res_1310_; 
v_res_1310_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1306_, v_k_1307_, v_x_1308_, v_x_1309_);
lean_dec_ref(v_k_1307_);
lean_dec_ref(v_as_1306_);
return v_res_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0(lean_object* v_declName_1311_, lean_object* v_entries_1312_){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; uint8_t v___x_1316_; 
lean_inc(v_declName_1311_);
v___x_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1313_, 0, v_declName_1311_);
lean_ctor_set(v___x_1313_, 1, v_declName_1311_);
v___x_1314_ = lean_unsigned_to_nat(0u);
v___x_1315_ = lean_array_get_size(v_entries_1312_);
v___x_1316_ = lean_nat_dec_lt(v___x_1314_, v___x_1315_);
if (v___x_1316_ == 0)
{
lean_object* v___x_1317_; 
lean_dec_ref_known(v___x_1313_, 2);
v___x_1317_ = lean_box(0);
return v___x_1317_;
}
else
{
lean_object* v___x_1318_; lean_object* v___x_1319_; uint8_t v___x_1320_; 
v___x_1318_ = lean_unsigned_to_nat(1u);
v___x_1319_ = lean_nat_sub(v___x_1315_, v___x_1318_);
v___x_1320_ = lean_nat_dec_le(v___x_1314_, v___x_1319_);
if (v___x_1320_ == 0)
{
lean_object* v___x_1321_; 
lean_dec(v___x_1319_);
lean_dec_ref_known(v___x_1313_, 2);
v___x_1321_ = lean_box(0);
return v___x_1321_;
}
else
{
lean_object* v___x_1322_; 
v___x_1322_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_entries_1312_, v___x_1313_, v___x_1314_, v___x_1319_);
lean_dec_ref_known(v___x_1313_, 2);
if (lean_obj_tag(v___x_1322_) == 0)
{
lean_object* v___x_1323_; 
v___x_1323_ = lean_box(0);
return v___x_1323_;
}
else
{
lean_object* v_val_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1332_; 
v_val_1324_ = lean_ctor_get(v___x_1322_, 0);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1322_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1326_ = v___x_1322_;
v_isShared_1327_ = v_isSharedCheck_1332_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_val_1324_);
lean_dec(v___x_1322_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1332_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v_snd_1328_; lean_object* v___x_1330_; 
v_snd_1328_ = lean_ctor_get(v_val_1324_, 1);
lean_inc(v_snd_1328_);
lean_dec(v_val_1324_);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 0, v_snd_1328_);
v___x_1330_ = v___x_1326_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_snd_1328_);
v___x_1330_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
return v___x_1330_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f___lam__0___boxed(lean_object* v_declName_1333_, lean_object* v_entries_1334_){
_start:
{
lean_object* v_res_1335_; 
v_res_1335_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1333_, v_entries_1334_);
lean_dec_ref(v_entries_1334_);
return v_res_1335_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findRecordedSorryDep_x3f(lean_object* v_env_1339_, lean_object* v_declName_1340_){
_start:
{
lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1341_ = lean_box(1);
v___x_1342_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1339_, v_declName_1340_);
if (lean_obj_tag(v___x_1342_) == 0)
{
lean_object* v___x_1343_; lean_object* v_toEnvExtension_1344_; lean_object* v_asyncMode_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1343_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_1344_ = lean_ctor_get(v___x_1343_, 0);
v_asyncMode_1345_ = lean_ctor_get(v_toEnvExtension_1344_, 2);
v___x_1346_ = lean_box(0);
v___x_1347_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1341_, v___x_1343_, v_env_1339_, v_asyncMode_1345_, v___x_1346_);
v___x_1348_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1347_, v_declName_1340_);
lean_dec(v_declName_1340_);
lean_dec(v___x_1347_);
return v___x_1348_;
}
else
{
lean_object* v_val_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v_val_1349_ = lean_ctor_get(v___x_1342_, 0);
v___x_1350_ = ((lean_object*)(l_Lean_IR_findRecordedSorryDep_x3f___closed__0));
v___x_1351_ = l_Lean_IR_sorryDepExt;
v___x_1352_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1350_, v___x_1351_, v_env_1339_, v_val_1349_);
lean_inc(v_declName_1340_);
v___x_1353_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1340_, v___x_1352_);
lean_dec_ref(v___x_1352_);
if (lean_obj_tag(v___x_1353_) == 0)
{
uint8_t v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v___x_1354_ = 0;
v___x_1355_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1350_, v___x_1351_, v_env_1339_, v_val_1349_, v___x_1354_);
lean_inc(v_declName_1340_);
v___x_1356_ = l_Lean_IR_findRecordedSorryDep_x3f___lam__0(v_declName_1340_, v___x_1355_);
lean_dec_ref(v___x_1355_);
if (lean_obj_tag(v___x_1356_) == 0)
{
lean_object* v___x_1357_; lean_object* v___x_1358_; uint8_t v___x_1359_; 
v___x_1357_ = l_Lean_Environment_mainModule(v_env_1339_);
v___x_1358_ = l_Lean_Environment_getModuleIdx_x3f(v_env_1339_, v___x_1357_);
lean_dec(v___x_1357_);
v___x_1359_ = l_instBEqOption_beq___at___00Lean_IR_findRecordedSorryDep_x3f_spec__1(v___x_1358_, v___x_1342_);
lean_dec_ref_known(v___x_1342_, 1);
lean_dec(v___x_1358_);
if (v___x_1359_ == 0)
{
lean_dec(v_declName_1340_);
lean_dec_ref(v_env_1339_);
return v___x_1356_;
}
else
{
lean_object* v_toEnvExtension_1360_; lean_object* v_asyncMode_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v_toEnvExtension_1360_ = lean_ctor_get(v___x_1351_, 0);
v_asyncMode_1361_ = lean_ctor_get(v_toEnvExtension_1360_, 2);
v___x_1362_ = lean_box(0);
v___x_1363_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1341_, v___x_1351_, v_env_1339_, v_asyncMode_1361_, v___x_1362_);
v___x_1364_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1363_, v_declName_1340_);
lean_dec(v_declName_1340_);
lean_dec(v___x_1363_);
return v___x_1364_;
}
}
else
{
lean_dec_ref_known(v___x_1342_, 1);
lean_dec(v_declName_1340_);
lean_dec_ref(v_env_1339_);
return v___x_1356_;
}
}
else
{
lean_dec_ref_known(v___x_1342_, 1);
lean_dec(v_declName_1340_);
lean_dec_ref(v_env_1339_);
return v___x_1353_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(lean_object* v_as_1365_, lean_object* v_k_1366_, lean_object* v_x_1367_, lean_object* v_x_1368_, lean_object* v_x_1369_){
_start:
{
lean_object* v___x_1370_; 
v___x_1370_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___redArg(v_as_1365_, v_k_1366_, v_x_1367_, v_x_1368_);
return v___x_1370_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0___boxed(lean_object* v_as_1371_, lean_object* v_k_1372_, lean_object* v_x_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l_Array_binSearchAux___at___00Lean_IR_findRecordedSorryDep_x3f_spec__0(v_as_1371_, v_k_1372_, v_x_1373_, v_x_1374_, v_x_1375_);
lean_dec_ref(v_k_1372_);
lean_dec_ref(v_as_1371_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__1(lean_object* v_irDecls_1377_){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1378_ = lean_array_get_size(v_irDecls_1377_);
v___x_1379_ = lean_unsigned_to_nat(0u);
v___x_1380_ = lean_nat_dec_eq(v___x_1378_, v___x_1379_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___y_1385_; uint8_t v___x_1389_; 
v___x_1381_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_sortDecls___closed__0));
v___x_1382_ = lean_unsigned_to_nat(1u);
v___x_1383_ = lean_nat_sub(v___x_1378_, v___x_1382_);
v___x_1389_ = lean_nat_dec_le(v___x_1379_, v___x_1383_);
if (v___x_1389_ == 0)
{
lean_inc(v___x_1383_);
v___y_1385_ = v___x_1383_;
goto v___jp_1384_;
}
else
{
v___y_1385_ = v___x_1379_;
goto v___jp_1384_;
}
v___jp_1384_:
{
uint8_t v___x_1386_; 
v___x_1386_ = lean_nat_dec_le(v___y_1385_, v___x_1383_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; 
lean_dec(v___x_1383_);
lean_inc(v___y_1385_);
v___x_1387_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1381_, v___x_1378_, v_irDecls_1377_, v___y_1385_, v___y_1385_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_1385_);
return v___x_1387_;
}
else
{
lean_object* v___x_1388_; 
v___x_1388_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___x_1381_, v___x_1378_, v_irDecls_1377_, v___y_1385_, v___x_1383_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___x_1383_);
return v___x_1388_;
}
}
}
else
{
return v_irDecls_1377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(lean_object* v_initDecls_1390_){
_start:
{
lean_inc_ref(v_initDecls_1390_);
return v_initDecls_1390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4___boxed(lean_object* v_initDecls_1391_){
_start:
{
lean_object* v_res_1392_; 
v_res_1392_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__4(v_initDecls_1391_);
lean_dec_ref(v_initDecls_1391_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(lean_object* v_modPkg_1393_){
_start:
{
lean_inc_ref(v_modPkg_1393_);
return v_modPkg_1393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7___boxed(lean_object* v_modPkg_1394_){
_start:
{
lean_object* v_res_1395_; 
v_res_1395_ = l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries_unsafe__7(v_modPkg_1394_);
lean_dec_ref(v_modPkg_1394_);
return v_res_1395_;
}
}
static lean_object* _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0(void){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Lean_PersistentHashMap_instInhabited___redArg();
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* lean_ir_export_entries(lean_object* v_env_1397_){
_start:
{
lean_object* v___x_1398_; lean_object* v_toEnvExtension_1399_; lean_object* v_name_1400_; lean_object* v_asyncMode_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___y_1406_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v_irDecls_1437_; lean_object* v___x_1438_; lean_object* v___y_1440_; lean_object* v___y_1441_; uint8_t v___x_1443_; 
v___x_1398_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1399_ = lean_ctor_get(v___x_1398_, 0);
v_name_1400_ = lean_ctor_get(v___x_1398_, 1);
v_asyncMode_1401_ = lean_ctor_get(v_toEnvExtension_1399_, 2);
v___x_1402_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1403_ = ((lean_object*)(l_Lean_IR_findRecordedSorryDep_x3f___closed__0));
v___x_1404_ = lean_box(0);
v___x_1434_ = lean_unsigned_to_nat(0u);
v___x_1435_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__0___closed__0));
lean_inc_ref(v_env_1397_);
v___x_1436_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_1402_, v___x_1398_, v_env_1397_, v_asyncMode_1401_);
v_irDecls_1437_ = l_List_foldl___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__1(v___x_1435_, v___x_1436_);
v___x_1438_ = lean_array_get_size(v_irDecls_1437_);
v___x_1443_ = lean_nat_dec_eq(v___x_1438_, v___x_1434_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___y_1447_; uint8_t v___x_1449_; 
v___x_1444_ = lean_unsigned_to_nat(1u);
v___x_1445_ = lean_nat_sub(v___x_1438_, v___x_1444_);
v___x_1449_ = lean_nat_dec_le(v___x_1434_, v___x_1445_);
if (v___x_1449_ == 0)
{
lean_inc(v___x_1445_);
v___y_1447_ = v___x_1445_;
goto v___jp_1446_;
}
else
{
v___y_1447_ = v___x_1434_;
goto v___jp_1446_;
}
v___jp_1446_:
{
uint8_t v___x_1448_; 
v___x_1448_ = lean_nat_dec_le(v___y_1447_, v___x_1445_);
if (v___x_1448_ == 0)
{
lean_dec(v___x_1445_);
lean_inc(v___y_1447_);
v___y_1440_ = v___y_1447_;
v___y_1441_ = v___y_1447_;
goto v___jp_1439_;
}
else
{
v___y_1440_ = v___y_1447_;
v___y_1441_ = v___x_1445_;
goto v___jp_1439_;
}
}
}
else
{
v___y_1406_ = v_irDecls_1437_;
goto v___jp_1405_;
}
v___jp_1405_:
{
lean_object* v___x_1407_; lean_object* v_ext_1408_; lean_object* v_toEnvExtension_1409_; lean_object* v_name_1410_; lean_object* v_exportEntriesFn_1411_; lean_object* v_asyncMode_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v_private_1417_; lean_object* v___x_1418_; lean_object* v_toEnvExtension_1419_; lean_object* v_name_1420_; lean_object* v_exportEntriesFn_1421_; lean_object* v_asyncMode_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v_private_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1407_ = l_Lean_regularInitAttr;
v_ext_1408_ = lean_ctor_get(v___x_1407_, 1);
v_toEnvExtension_1409_ = lean_ctor_get(v_ext_1408_, 0);
v_name_1410_ = lean_ctor_get(v_ext_1408_, 1);
v_exportEntriesFn_1411_ = lean_ctor_get(v_ext_1408_, 4);
v_asyncMode_1412_ = lean_ctor_get(v_toEnvExtension_1409_, 2);
v___x_1413_ = lean_box(0);
v___x_1414_ = 0;
lean_inc_ref_n(v_env_1397_, 3);
v___x_1415_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1403_, v_ext_1408_, v_env_1397_, v_asyncMode_1412_, v___x_1413_, v___x_1414_);
lean_inc_ref(v_exportEntriesFn_1411_);
v___x_1416_ = lean_apply_2(v_exportEntriesFn_1411_, v_env_1397_, v___x_1415_);
v_private_1417_ = lean_ctor_get(v___x_1416_, 2);
lean_inc(v_private_1417_);
lean_dec_ref(v___x_1416_);
v___x_1418_ = l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt;
v_toEnvExtension_1419_ = lean_ctor_get(v___x_1418_, 0);
v_name_1420_ = lean_ctor_get(v___x_1418_, 1);
v_exportEntriesFn_1421_ = lean_ctor_get(v___x_1418_, 4);
v_asyncMode_1422_ = lean_ctor_get(v_toEnvExtension_1419_, 2);
v___x_1423_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1404_, v___x_1418_, v_env_1397_, v_asyncMode_1422_, v___x_1413_, v___x_1414_);
lean_inc_ref(v_exportEntriesFn_1421_);
v___x_1424_ = lean_apply_2(v_exportEntriesFn_1421_, v_env_1397_, v___x_1423_);
v_private_1425_ = lean_ctor_get(v___x_1424_, 2);
lean_inc(v_private_1425_);
lean_dec_ref(v___x_1424_);
lean_inc(v_name_1400_);
v___x_1426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1426_, 0, v_name_1400_);
lean_ctor_set(v___x_1426_, 1, v___y_1406_);
lean_inc(v_name_1410_);
v___x_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1427_, 0, v_name_1410_);
lean_ctor_set(v___x_1427_, 1, v_private_1417_);
lean_inc(v_name_1420_);
v___x_1428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1428_, 0, v_name_1420_);
lean_ctor_set(v___x_1428_, 1, v_private_1425_);
v___x_1429_ = lean_unsigned_to_nat(3u);
v___x_1430_ = lean_mk_empty_array_with_capacity(v___x_1429_);
v___x_1431_ = lean_array_push(v___x_1430_, v___x_1426_);
v___x_1432_ = lean_array_push(v___x_1431_, v___x_1427_);
v___x_1433_ = lean_array_push(v___x_1432_, v___x_1428_);
return v___x_1433_;
}
v___jp_1439_:
{
lean_object* v___x_1442_; 
v___x_1442_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg(v___x_1438_, v_irDecls_1437_, v___y_1440_, v___y_1441_);
lean_dec(v___y_1441_);
v___y_1406_ = v___x_1442_;
goto v___jp_1405_;
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(lean_object* v_as_1450_, lean_object* v_k_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v_m_1456_; lean_object* v_a_1457_; uint8_t v___x_1458_; 
v___x_1454_ = lean_nat_add(v_x_1452_, v_x_1453_);
v___x_1455_ = lean_unsigned_to_nat(1u);
v_m_1456_ = lean_nat_shiftr(v___x_1454_, v___x_1455_);
lean_dec(v___x_1454_);
v_a_1457_ = lean_array_fget_borrowed(v_as_1450_, v_m_1456_);
v___x_1458_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v_a_1457_, v_k_1451_);
if (v___x_1458_ == 0)
{
uint8_t v___x_1459_; 
lean_dec(v_x_1453_);
v___x_1459_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__2___redArg___lam__0(v_k_1451_, v_a_1457_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; 
lean_dec(v_m_1456_);
lean_dec(v_x_1452_);
lean_inc(v_a_1457_);
v___x_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1460_, 0, v_a_1457_);
return v___x_1460_;
}
else
{
lean_object* v___x_1461_; uint8_t v___x_1462_; 
v___x_1461_ = lean_unsigned_to_nat(0u);
v___x_1462_ = lean_nat_dec_eq(v_m_1456_, v___x_1461_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1463_; uint8_t v___x_1464_; 
v___x_1463_ = lean_nat_sub(v_m_1456_, v___x_1455_);
lean_dec(v_m_1456_);
v___x_1464_ = lean_nat_dec_lt(v___x_1463_, v_x_1452_);
if (v___x_1464_ == 0)
{
v_x_1453_ = v___x_1463_;
goto _start;
}
else
{
lean_object* v___x_1466_; 
lean_dec(v___x_1463_);
lean_dec(v_x_1452_);
v___x_1466_ = lean_box(0);
return v___x_1466_;
}
}
else
{
lean_object* v___x_1467_; 
lean_dec(v_m_1456_);
lean_dec(v_x_1452_);
v___x_1467_ = lean_box(0);
return v___x_1467_;
}
}
}
else
{
lean_object* v___x_1468_; uint8_t v___x_1469_; 
lean_dec(v_x_1452_);
v___x_1468_ = lean_nat_add(v_m_1456_, v___x_1455_);
lean_dec(v_m_1456_);
v___x_1469_ = lean_nat_dec_le(v___x_1468_, v_x_1453_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; 
lean_dec(v___x_1468_);
lean_dec(v_x_1453_);
v___x_1470_ = lean_box(0);
return v___x_1470_;
}
else
{
v_x_1452_ = v___x_1468_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg___boxed(lean_object* v_as_1472_, lean_object* v_k_1473_, lean_object* v_x_1474_, lean_object* v_x_1475_){
_start:
{
lean_object* v_res_1476_; 
v_res_1476_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v_as_1472_, v_k_1473_, v_x_1474_, v_x_1475_);
lean_dec_ref(v_k_1473_);
lean_dec_ref(v_as_1472_);
return v_res_1476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1477_, lean_object* v_vals_1478_, lean_object* v_i_1479_, lean_object* v_k_1480_){
_start:
{
lean_object* v___x_1481_; uint8_t v___x_1482_; 
v___x_1481_ = lean_array_get_size(v_keys_1477_);
v___x_1482_ = lean_nat_dec_lt(v_i_1479_, v___x_1481_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1483_; 
lean_dec(v_i_1479_);
v___x_1483_ = lean_box(0);
return v___x_1483_;
}
else
{
lean_object* v_k_x27_1484_; uint8_t v___x_1485_; 
v_k_x27_1484_ = lean_array_fget_borrowed(v_keys_1477_, v_i_1479_);
v___x_1485_ = lean_name_eq(v_k_1480_, v_k_x27_1484_);
if (v___x_1485_ == 0)
{
lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = lean_unsigned_to_nat(1u);
v___x_1487_ = lean_nat_add(v_i_1479_, v___x_1486_);
lean_dec(v_i_1479_);
v_i_1479_ = v___x_1487_;
goto _start;
}
else
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = lean_array_fget_borrowed(v_vals_1478_, v_i_1479_);
lean_dec(v_i_1479_);
lean_inc(v___x_1489_);
v___x_1490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
return v___x_1490_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_1491_, lean_object* v_vals_1492_, lean_object* v_i_1493_, lean_object* v_k_1494_){
_start:
{
lean_object* v_res_1495_; 
v_res_1495_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1491_, v_vals_1492_, v_i_1493_, v_k_1494_);
lean_dec(v_k_1494_);
lean_dec_ref(v_vals_1492_);
lean_dec_ref(v_keys_1491_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(lean_object* v_x_1496_, size_t v_x_1497_, lean_object* v_x_1498_){
_start:
{
if (lean_obj_tag(v_x_1496_) == 0)
{
lean_object* v_es_1499_; lean_object* v___x_1500_; size_t v___x_1501_; size_t v___x_1502_; lean_object* v_j_1503_; lean_object* v___x_1504_; 
v_es_1499_ = lean_ctor_get(v_x_1496_, 0);
v___x_1500_ = lean_box(2);
v___x_1501_ = ((size_t)31ULL);
v___x_1502_ = lean_usize_land(v_x_1497_, v___x_1501_);
v_j_1503_ = lean_usize_to_nat(v___x_1502_);
v___x_1504_ = lean_array_get_borrowed(v___x_1500_, v_es_1499_, v_j_1503_);
lean_dec(v_j_1503_);
switch(lean_obj_tag(v___x_1504_))
{
case 0:
{
lean_object* v_key_1505_; lean_object* v_val_1506_; uint8_t v___x_1507_; 
v_key_1505_ = lean_ctor_get(v___x_1504_, 0);
v_val_1506_ = lean_ctor_get(v___x_1504_, 1);
v___x_1507_ = lean_name_eq(v_x_1498_, v_key_1505_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_box(0);
return v___x_1508_;
}
else
{
lean_object* v___x_1509_; 
lean_inc(v_val_1506_);
v___x_1509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1509_, 0, v_val_1506_);
return v___x_1509_;
}
}
case 1:
{
lean_object* v_node_1510_; size_t v___x_1511_; size_t v___x_1512_; 
v_node_1510_ = lean_ctor_get(v___x_1504_, 0);
v___x_1511_ = ((size_t)5ULL);
v___x_1512_ = lean_usize_shift_right(v_x_1497_, v___x_1511_);
v_x_1496_ = v_node_1510_;
v_x_1497_ = v___x_1512_;
goto _start;
}
default: 
{
lean_object* v___x_1514_; 
v___x_1514_ = lean_box(0);
return v___x_1514_;
}
}
}
else
{
lean_object* v_ks_1515_; lean_object* v_vs_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v_ks_1515_ = lean_ctor_get(v_x_1496_, 0);
v_vs_1516_ = lean_ctor_get(v_x_1496_, 1);
v___x_1517_ = lean_unsigned_to_nat(0u);
v___x_1518_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_ks_1515_, v_vs_1516_, v___x_1517_, v_x_1498_);
return v___x_1518_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg___boxed(lean_object* v_x_1519_, lean_object* v_x_1520_, lean_object* v_x_1521_){
_start:
{
size_t v_x_422__boxed_1522_; lean_object* v_res_1523_; 
v_x_422__boxed_1522_ = lean_unbox_usize(v_x_1520_);
lean_dec(v_x_1520_);
v_res_1523_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1519_, v_x_422__boxed_1522_, v_x_1521_);
lean_dec(v_x_1521_);
lean_dec_ref(v_x_1519_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(lean_object* v_x_1524_, lean_object* v_x_1525_){
_start:
{
uint64_t v___y_1527_; 
if (lean_obj_tag(v_x_1525_) == 0)
{
uint64_t v___x_1530_; 
v___x_1530_ = 1723ULL;
v___y_1527_ = v___x_1530_;
goto v___jp_1526_;
}
else
{
uint64_t v_hash_1531_; 
v_hash_1531_ = lean_ctor_get_uint64(v_x_1525_, sizeof(void*)*2);
v___y_1527_ = v_hash_1531_;
goto v___jp_1526_;
}
v___jp_1526_:
{
size_t v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_uint64_to_usize(v___y_1527_);
v___x_1529_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1524_, v___x_1528_, v_x_1525_);
return v___x_1529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg___boxed(lean_object* v_x_1532_, lean_object* v_x_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1532_, v_x_1533_);
lean_dec(v_x_1533_);
lean_dec_ref(v_x_1532_);
return v_res_1534_;
}
}
static lean_object* _init_l_Lean_IR_findEnvDecl___closed__0(void){
_start:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
v___x_1535_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1536_ = lean_box(0);
v___x_1537_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1536_);
lean_ctor_set(v___x_1537_, 1, v___x_1535_);
return v___x_1537_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl(lean_object* v_env_1538_, lean_object* v_declName_1539_){
_start:
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1551_; 
v___x_1540_ = lean_box(0);
v___x_1541_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1542_ = l_Lean_IR_declMapExt;
v___x_1551_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1538_, v_declName_1539_);
if (lean_obj_tag(v___x_1551_) == 0)
{
goto v___jp_1543_;
}
else
{
lean_object* v_val_1552_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; uint8_t v___x_1569_; 
v_val_1552_ = lean_ctor_get(v___x_1551_, 0);
lean_inc(v_val_1552_);
lean_dec_ref_known(v___x_1551_, 1);
v___x_1566_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1541_, v___x_1542_, v_env_1538_, v_val_1552_);
v___x_1567_ = lean_unsigned_to_nat(0u);
v___x_1568_ = lean_array_get_size(v___x_1566_);
v___x_1569_ = lean_nat_dec_lt(v___x_1567_, v___x_1568_);
if (v___x_1569_ == 0)
{
lean_dec_ref(v___x_1566_);
goto v___jp_1553_;
}
else
{
lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1570_ = lean_unsigned_to_nat(1u);
v___x_1571_ = lean_nat_sub(v___x_1568_, v___x_1570_);
v___x_1572_ = lean_nat_dec_le(v___x_1567_, v___x_1571_);
if (v___x_1572_ == 0)
{
lean_dec(v___x_1571_);
lean_dec_ref(v___x_1566_);
goto v___jp_1553_;
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v_tmpDecl_1575_; lean_object* v___x_1576_; 
v___x_1573_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1574_ = lean_box(0);
lean_inc(v_declName_1539_);
v_tmpDecl_1575_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1575_, 0, v_declName_1539_);
lean_ctor_set(v_tmpDecl_1575_, 1, v___x_1573_);
lean_ctor_set(v_tmpDecl_1575_, 2, v___x_1574_);
lean_ctor_set(v_tmpDecl_1575_, 3, v___x_1540_);
v___x_1576_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1566_, v_tmpDecl_1575_, v___x_1567_, v___x_1571_);
lean_dec_ref_known(v_tmpDecl_1575_, 4);
lean_dec_ref(v___x_1566_);
if (lean_obj_tag(v___x_1576_) == 0)
{
goto v___jp_1553_;
}
else
{
lean_dec(v_val_1552_);
lean_dec(v_declName_1539_);
lean_dec_ref(v_env_1538_);
return v___x_1576_;
}
}
}
v___jp_1553_:
{
uint8_t v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1554_ = 0;
v___x_1555_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1541_, v___x_1542_, v_env_1538_, v_val_1552_, v___x_1554_);
lean_dec(v_val_1552_);
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = lean_array_get_size(v___x_1555_);
v___x_1558_ = lean_nat_dec_lt(v___x_1556_, v___x_1557_);
if (v___x_1558_ == 0)
{
lean_dec_ref(v___x_1555_);
goto v___jp_1543_;
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1559_ = lean_unsigned_to_nat(1u);
v___x_1560_ = lean_nat_sub(v___x_1557_, v___x_1559_);
v___x_1561_ = lean_nat_dec_le(v___x_1556_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec(v___x_1560_);
lean_dec_ref(v___x_1555_);
goto v___jp_1543_;
}
else
{
lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v_tmpDecl_1564_; lean_object* v___x_1565_; 
v___x_1562_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1563_ = lean_box(0);
lean_inc(v_declName_1539_);
v_tmpDecl_1564_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1564_, 0, v_declName_1539_);
lean_ctor_set(v_tmpDecl_1564_, 1, v___x_1562_);
lean_ctor_set(v_tmpDecl_1564_, 2, v___x_1563_);
lean_ctor_set(v_tmpDecl_1564_, 3, v___x_1540_);
v___x_1565_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1555_, v_tmpDecl_1564_, v___x_1556_, v___x_1560_);
lean_dec_ref_known(v_tmpDecl_1564_, 4);
lean_dec_ref(v___x_1555_);
if (lean_obj_tag(v___x_1565_) == 0)
{
goto v___jp_1543_;
}
else
{
lean_dec(v_declName_1539_);
lean_dec_ref(v_env_1538_);
return v___x_1565_;
}
}
}
}
}
v___jp_1543_:
{
lean_object* v_toEnvExtension_1544_; lean_object* v_asyncMode_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; lean_object* v___x_1548_; lean_object* v_snd_1549_; lean_object* v___x_1550_; 
v_toEnvExtension_1544_ = lean_ctor_get(v___x_1542_, 0);
v_asyncMode_1545_ = lean_ctor_get(v_toEnvExtension_1544_, 2);
v___x_1546_ = lean_box(0);
v___x_1547_ = 0;
v___x_1548_ = l_Lean_PersistentEnvExtension_getState___redArg(v___x_1541_, v___x_1542_, v_env_1538_, v_asyncMode_1545_, v___x_1546_, v___x_1547_);
v_snd_1549_ = lean_ctor_get(v___x_1548_, 1);
lean_inc(v_snd_1549_);
lean_dec(v___x_1548_);
v___x_1550_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_snd_1549_, v_declName_1539_);
lean_dec(v_declName_1539_);
lean_dec(v_snd_1549_);
return v___x_1550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(lean_object* v_00_u03b2_1577_, lean_object* v_x_1578_, lean_object* v_x_1579_){
_start:
{
lean_object* v___x_1580_; 
v___x_1580_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v_x_1578_, v_x_1579_);
return v___x_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___boxed(lean_object* v_00_u03b2_1581_, lean_object* v_x_1582_, lean_object* v_x_1583_){
_start:
{
lean_object* v_res_1584_; 
v_res_1584_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0(v_00_u03b2_1581_, v_x_1582_, v_x_1583_);
lean_dec(v_x_1583_);
lean_dec_ref(v_x_1582_);
return v_res_1584_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(lean_object* v_as_1585_, lean_object* v_k_1586_, lean_object* v_x_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_){
_start:
{
lean_object* v___x_1590_; 
v___x_1590_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v_as_1585_, v_k_1586_, v_x_1587_, v_x_1588_);
return v___x_1590_;
}
}
LEAN_EXPORT lean_object* l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___boxed(lean_object* v_as_1591_, lean_object* v_k_1592_, lean_object* v_x_1593_, lean_object* v_x_1594_, lean_object* v_x_1595_){
_start:
{
lean_object* v_res_1596_; 
v_res_1596_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1(v_as_1591_, v_k_1592_, v_x_1593_, v_x_1594_, v_x_1595_);
lean_dec_ref(v_k_1592_);
lean_dec_ref(v_as_1591_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(lean_object* v_00_u03b2_1597_, lean_object* v_x_1598_, size_t v_x_1599_, lean_object* v_x_1600_){
_start:
{
lean_object* v___x_1601_; 
v___x_1601_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___redArg(v_x_1598_, v_x_1599_, v_x_1600_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1602_, lean_object* v_x_1603_, lean_object* v_x_1604_, lean_object* v_x_1605_){
_start:
{
size_t v_x_584__boxed_1606_; lean_object* v_res_1607_; 
v_x_584__boxed_1606_ = lean_unbox_usize(v_x_1604_);
lean_dec(v_x_1604_);
v_res_1607_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0(v_00_u03b2_1602_, v_x_1603_, v_x_584__boxed_1606_, v_x_1605_);
lean_dec(v_x_1605_);
lean_dec_ref(v_x_1603_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1608_, lean_object* v_keys_1609_, lean_object* v_vals_1610_, lean_object* v_heq_1611_, lean_object* v_i_1612_, lean_object* v_k_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___redArg(v_keys_1609_, v_vals_1610_, v_i_1612_, v_k_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1615_, lean_object* v_keys_1616_, lean_object* v_vals_1617_, lean_object* v_heq_1618_, lean_object* v_i_1619_, lean_object* v_k_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0_spec__0_spec__1(v_00_u03b2_1615_, v_keys_1616_, v_vals_1617_, v_heq_1618_, v_i_1619_, v_k_1620_);
lean_dec(v_k_1620_);
lean_dec_ref(v_vals_1617_);
lean_dec_ref(v_keys_1616_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl(lean_object* v_env_1622_, lean_object* v_declName_1623_){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1625_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1622_, v_declName_1623_);
if (lean_obj_tag(v___x_1625_) == 0)
{
lean_object* v___x_1626_; lean_object* v_toEnvExtension_1627_; lean_object* v_asyncMode_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
v___x_1626_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1627_ = lean_ctor_get(v___x_1626_, 0);
v_asyncMode_1628_ = lean_ctor_get(v_toEnvExtension_1627_, 2);
v___x_1629_ = lean_box(0);
lean_inc_ref(v_env_1622_);
v___x_1630_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1624_, v___x_1626_, v_env_1622_, v_asyncMode_1628_, v___x_1629_);
v___x_1631_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1630_, v_declName_1623_);
lean_dec(v___x_1630_);
return v___x_1631_;
}
else
{
lean_object* v_val_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___y_1637_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v_val_1632_ = lean_ctor_get(v___x_1625_, 0);
lean_inc(v_val_1632_);
lean_dec_ref_known(v___x_1625_, 1);
v___x_1633_ = lean_box(0);
v___x_1634_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1635_ = l_Lean_IR_declMapExt;
v___x_1650_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1634_, v___x_1635_, v_env_1622_, v_val_1632_);
v___x_1651_ = lean_unsigned_to_nat(0u);
v___x_1652_ = lean_array_get_size(v___x_1650_);
v___x_1653_ = lean_nat_dec_lt(v___x_1651_, v___x_1652_);
if (v___x_1653_ == 0)
{
lean_object* v___x_1654_; 
lean_dec_ref(v___x_1650_);
v___x_1654_ = lean_box(0);
v___y_1637_ = v___x_1654_;
goto v___jp_1636_;
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; uint8_t v___x_1657_; 
v___x_1655_ = lean_unsigned_to_nat(1u);
v___x_1656_ = lean_nat_sub(v___x_1652_, v___x_1655_);
v___x_1657_ = lean_nat_dec_le(v___x_1651_, v___x_1656_);
if (v___x_1657_ == 0)
{
lean_object* v___x_1658_; 
lean_dec(v___x_1656_);
lean_dec_ref(v___x_1650_);
v___x_1658_ = lean_box(0);
v___y_1637_ = v___x_1658_;
goto v___jp_1636_;
}
else
{
lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v_tmpDecl_1661_; lean_object* v___x_1662_; 
v___x_1659_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1660_ = lean_box(0);
lean_inc(v_declName_1623_);
v_tmpDecl_1661_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1661_, 0, v_declName_1623_);
lean_ctor_set(v_tmpDecl_1661_, 1, v___x_1659_);
lean_ctor_set(v_tmpDecl_1661_, 2, v___x_1660_);
lean_ctor_set(v_tmpDecl_1661_, 3, v___x_1633_);
v___x_1662_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1650_, v_tmpDecl_1661_, v___x_1651_, v___x_1656_);
lean_dec_ref_known(v_tmpDecl_1661_, 4);
lean_dec_ref(v___x_1650_);
if (lean_obj_tag(v___x_1662_) == 0)
{
v___y_1637_ = v___x_1662_;
goto v___jp_1636_;
}
else
{
lean_dec(v_val_1632_);
return v___x_1662_;
}
}
}
v___jp_1636_:
{
uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; uint8_t v___x_1642_; 
v___x_1638_ = 0;
v___x_1639_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1634_, v___x_1635_, v_env_1622_, v_val_1632_, v___x_1638_);
lean_dec(v_val_1632_);
v___x_1640_ = lean_unsigned_to_nat(0u);
v___x_1641_ = lean_array_get_size(v___x_1639_);
v___x_1642_ = lean_nat_dec_lt(v___x_1640_, v___x_1641_);
if (v___x_1642_ == 0)
{
lean_dec_ref(v___x_1639_);
return v___y_1637_;
}
else
{
lean_object* v___x_1643_; lean_object* v___x_1644_; uint8_t v___x_1645_; 
v___x_1643_ = lean_unsigned_to_nat(1u);
v___x_1644_ = lean_nat_sub(v___x_1641_, v___x_1643_);
v___x_1645_ = lean_nat_dec_le(v___x_1640_, v___x_1644_);
if (v___x_1645_ == 0)
{
lean_dec(v___x_1644_);
lean_dec_ref(v___x_1639_);
return v___y_1637_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v_tmpDecl_1648_; lean_object* v___x_1649_; 
lean_dec(v___y_1637_);
v___x_1646_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1647_ = lean_box(0);
lean_inc(v_declName_1623_);
v_tmpDecl_1648_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1648_, 0, v_declName_1623_);
lean_ctor_set(v_tmpDecl_1648_, 1, v___x_1646_);
lean_ctor_set(v_tmpDecl_1648_, 2, v___x_1647_);
lean_ctor_set(v_tmpDecl_1648_, 3, v___x_1633_);
v___x_1649_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1639_, v_tmpDecl_1648_, v___x_1640_, v___x_1644_);
lean_dec_ref_known(v_tmpDecl_1648_, 4);
lean_dec_ref(v___x_1639_);
return v___x_1649_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDecl___boxed(lean_object* v_env_1663_, lean_object* v_declName_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = lean_ir_find_env_decl(v_env_1663_, v_declName_1664_);
lean_dec(v_declName_1664_);
lean_dec_ref(v_env_1663_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* lean_ir_find_env_decl_boxed(lean_object* v_env_1666_, lean_object* v_declName_1667_){
_start:
{
lean_object* v___x_1668_; lean_object* v_boxed_1669_; lean_object* v___x_1670_; 
v___x_1668_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
lean_inc(v_declName_1667_);
v_boxed_1669_ = l_Lean_Compiler_LCNF_mkBoxedName(v_declName_1667_);
v___x_1670_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1666_, v_declName_1667_);
if (lean_obj_tag(v___x_1670_) == 0)
{
lean_object* v___x_1671_; lean_object* v_toEnvExtension_1672_; lean_object* v_asyncMode_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; 
v___x_1671_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1672_ = lean_ctor_get(v___x_1671_, 0);
v_asyncMode_1673_ = lean_ctor_get(v_toEnvExtension_1672_, 2);
v___x_1674_ = lean_box(0);
lean_inc_ref(v_env_1666_);
v___x_1675_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1668_, v___x_1671_, v_env_1666_, v_asyncMode_1673_, v___x_1674_);
v___x_1676_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1675_, v_boxed_1669_);
lean_dec(v_boxed_1669_);
lean_dec(v___x_1675_);
return v___x_1676_;
}
else
{
lean_object* v_val_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___y_1682_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v_val_1677_ = lean_ctor_get(v___x_1670_, 0);
lean_inc(v_val_1677_);
lean_dec_ref_known(v___x_1670_, 1);
v___x_1678_ = lean_box(0);
v___x_1679_ = lean_obj_once(&l_Lean_IR_findEnvDecl___closed__0, &l_Lean_IR_findEnvDecl___closed__0_once, _init_l_Lean_IR_findEnvDecl___closed__0);
v___x_1680_ = l_Lean_IR_declMapExt;
v___x_1695_ = l_Lean_PersistentEnvExtension_getModuleIREntries___redArg(v___x_1679_, v___x_1680_, v_env_1666_, v_val_1677_);
v___x_1696_ = lean_unsigned_to_nat(0u);
v___x_1697_ = lean_array_get_size(v___x_1695_);
v___x_1698_ = lean_nat_dec_lt(v___x_1696_, v___x_1697_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; 
lean_dec_ref(v___x_1695_);
v___x_1699_ = lean_box(0);
v___y_1682_ = v___x_1699_;
goto v___jp_1681_;
}
else
{
lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v___x_1700_ = lean_unsigned_to_nat(1u);
v___x_1701_ = lean_nat_sub(v___x_1697_, v___x_1700_);
v___x_1702_ = lean_nat_dec_le(v___x_1696_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_object* v___x_1703_; 
lean_dec(v___x_1701_);
lean_dec_ref(v___x_1695_);
v___x_1703_ = lean_box(0);
v___y_1682_ = v___x_1703_;
goto v___jp_1681_;
}
else
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v_tmpDecl_1706_; lean_object* v___x_1707_; 
v___x_1704_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1705_ = lean_box(0);
lean_inc(v_boxed_1669_);
v_tmpDecl_1706_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1706_, 0, v_boxed_1669_);
lean_ctor_set(v_tmpDecl_1706_, 1, v___x_1704_);
lean_ctor_set(v_tmpDecl_1706_, 2, v___x_1705_);
lean_ctor_set(v_tmpDecl_1706_, 3, v___x_1678_);
v___x_1707_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1695_, v_tmpDecl_1706_, v___x_1696_, v___x_1701_);
lean_dec_ref_known(v_tmpDecl_1706_, 4);
lean_dec_ref(v___x_1695_);
if (lean_obj_tag(v___x_1707_) == 0)
{
v___y_1682_ = v___x_1707_;
goto v___jp_1681_;
}
else
{
lean_dec(v_val_1677_);
lean_dec(v_boxed_1669_);
return v___x_1707_;
}
}
}
v___jp_1681_:
{
uint8_t v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v___x_1687_; 
v___x_1683_ = 0;
v___x_1684_ = l_Lean_PersistentEnvExtension_getModuleEntries___redArg(v___x_1679_, v___x_1680_, v_env_1666_, v_val_1677_, v___x_1683_);
lean_dec(v_val_1677_);
v___x_1685_ = lean_unsigned_to_nat(0u);
v___x_1686_ = lean_array_get_size(v___x_1684_);
v___x_1687_ = lean_nat_dec_lt(v___x_1685_, v___x_1686_);
if (v___x_1687_ == 0)
{
lean_dec_ref(v___x_1684_);
lean_dec(v_boxed_1669_);
return v___y_1682_;
}
else
{
lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1688_ = lean_unsigned_to_nat(1u);
v___x_1689_ = lean_nat_sub(v___x_1686_, v___x_1688_);
v___x_1690_ = lean_nat_dec_le(v___x_1685_, v___x_1689_);
if (v___x_1690_ == 0)
{
lean_dec(v___x_1689_);
lean_dec_ref(v___x_1684_);
lean_dec(v_boxed_1669_);
return v___y_1682_;
}
else
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v_tmpDecl_1693_; lean_object* v___x_1694_; 
lean_dec(v___y_1682_);
v___x_1691_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findAtSorted_x3f___closed__0));
v___x_1692_ = lean_box(0);
v_tmpDecl_1693_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_tmpDecl_1693_, 0, v_boxed_1669_);
lean_ctor_set(v_tmpDecl_1693_, 1, v___x_1691_);
lean_ctor_set(v_tmpDecl_1693_, 2, v___x_1692_);
lean_ctor_set(v_tmpDecl_1693_, 3, v___x_1678_);
v___x_1694_ = l_Array_binSearchAux___at___00Lean_IR_findEnvDecl_spec__1___redArg(v___x_1684_, v_tmpDecl_1693_, v___x_1685_, v___x_1689_);
lean_dec_ref_known(v_tmpDecl_1693_, 4);
lean_dec_ref(v___x_1684_);
return v___x_1694_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_findInterpDeclBoxed___boxed(lean_object* v_env_1708_, lean_object* v_declName_1709_){
_start:
{
lean_object* v_res_1710_; 
v_res_1710_ = lean_ir_find_env_decl_boxed(v_env_1708_, v_declName_1709_);
lean_dec(v_declName_1709_);
lean_dec_ref(v_env_1708_);
return v_res_1710_;
}
}
LEAN_EXPORT uint8_t lean_has_compile_error(lean_object* v_env_1711_, lean_object* v_constName_1712_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1711_, v_constName_1712_);
if (lean_obj_tag(v___x_1713_) == 0)
{
lean_object* v___x_1714_; lean_object* v_toEnvExtension_1715_; lean_object* v_asyncMode_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v___x_1714_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1715_ = lean_ctor_get(v___x_1714_, 0);
v_asyncMode_1716_ = lean_ctor_get(v_toEnvExtension_1715_, 2);
v___x_1717_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1718_ = lean_box(0);
lean_inc_ref(v_env_1711_);
v___x_1719_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1717_, v___x_1714_, v_env_1711_, v_asyncMode_1716_, v___x_1718_);
v___x_1720_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_initFn_00___x40_Lean_Compiler_IR_CompilerM_3612076334____hygCtx___hyg_2__spec__3___redArg(v___x_1719_, v_constName_1712_);
lean_dec(v___x_1719_);
if (v___x_1720_ == 0)
{
uint8_t v___x_1721_; 
v___x_1721_ = 1;
return v___x_1721_;
}
else
{
uint8_t v___x_1722_; 
v___x_1722_ = 0;
return v___x_1722_;
}
}
else
{
uint8_t v___x_1723_; 
lean_dec_ref_known(v___x_1713_, 1);
v___x_1723_ = 0;
return v___x_1723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_hasCompileError___boxed(lean_object* v_env_1724_, lean_object* v_constName_1725_){
_start:
{
uint8_t v_res_1726_; lean_object* v_r_1727_; 
v_res_1726_ = lean_has_compile_error(v_env_1724_, v_constName_1725_);
lean_dec(v_constName_1725_);
lean_dec_ref(v_env_1724_);
v_r_1727_ = lean_box(v_res_1726_);
return v_r_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg(lean_object* v_n_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v___x_1731_; lean_object* v_env_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
v___x_1731_ = lean_st_ref_get(v_a_1729_);
v_env_1732_ = lean_ctor_get(v___x_1731_, 0);
lean_inc_ref(v_env_1732_);
lean_dec(v___x_1731_);
v___x_1733_ = l_Lean_IR_findEnvDecl(v_env_1732_, v_n_1728_);
v___x_1734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1733_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___redArg___boxed(lean_object* v_n_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v_res_1738_; 
v_res_1738_ = l_Lean_IR_findDecl___redArg(v_n_1735_, v_a_1736_);
lean_dec(v_a_1736_);
return v_res_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl(lean_object* v_n_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = l_Lean_IR_findDecl___redArg(v_n_1739_, v_a_1741_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl___boxed(lean_object* v_n_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_){
_start:
{
lean_object* v_res_1748_; 
v_res_1748_ = l_Lean_IR_findDecl(v_n_1744_, v_a_1745_, v_a_1746_);
lean_dec(v_a_1746_);
lean_dec_ref(v_a_1745_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg(lean_object* v_n_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v___x_1752_; lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1767_; 
v___x_1752_ = l_Lean_IR_findDecl___redArg(v_n_1749_, v_a_1750_);
v_a_1753_ = lean_ctor_get(v___x_1752_, 0);
v_isSharedCheck_1767_ = !lean_is_exclusive(v___x_1752_);
if (v_isSharedCheck_1767_ == 0)
{
v___x_1755_ = v___x_1752_;
v_isShared_1756_ = v_isSharedCheck_1767_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1752_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1767_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
if (lean_obj_tag(v_a_1753_) == 0)
{
uint8_t v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1760_; 
v___x_1757_ = 0;
v___x_1758_ = lean_box(v___x_1757_);
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 0, v___x_1758_);
v___x_1760_ = v___x_1755_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
else
{
uint8_t v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1765_; 
lean_dec_ref_known(v_a_1753_, 1);
v___x_1762_ = 1;
v___x_1763_ = lean_box(v___x_1762_);
if (v_isShared_1756_ == 0)
{
lean_ctor_set(v___x_1755_, 0, v___x_1763_);
v___x_1765_ = v___x_1755_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1763_);
v___x_1765_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
return v___x_1765_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___redArg___boxed(lean_object* v_n_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_){
_start:
{
lean_object* v_res_1771_; 
v_res_1771_ = l_Lean_IR_containsDecl___redArg(v_n_1768_, v_a_1769_);
lean_dec(v_a_1769_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl(lean_object* v_n_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Lean_IR_containsDecl___redArg(v_n_1772_, v_a_1774_);
return v___x_1776_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl___boxed(lean_object* v_n_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
lean_object* v_res_1781_; 
v_res_1781_ = l_Lean_IR_containsDecl(v_n_1777_, v_a_1778_, v_a_1779_);
lean_dec(v_a_1779_);
lean_dec_ref(v_a_1778_);
return v_res_1781_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(lean_object* v_msg_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_){
_start:
{
lean_object* v_ref_1786_; lean_object* v___x_1787_; lean_object* v_a_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1796_; 
v_ref_1786_ = lean_ctor_get(v___y_1783_, 2);
v___x_1787_ = l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0(v_msg_1782_, v___y_1783_, v___y_1784_);
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
v_isSharedCheck_1796_ = !lean_is_exclusive(v___x_1787_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1790_ = v___x_1787_;
v_isShared_1791_ = v_isSharedCheck_1796_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_a_1788_);
lean_dec(v___x_1787_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1796_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v___x_1794_; 
lean_inc(v_ref_1786_);
v___x_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1792_, 0, v_ref_1786_);
lean_ctor_set(v___x_1792_, 1, v_a_1788_);
if (v_isShared_1791_ == 0)
{
lean_ctor_set_tag(v___x_1790_, 1);
lean_ctor_set(v___x_1790_, 0, v___x_1792_);
v___x_1794_ = v___x_1790_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1795_; 
v_reuseFailAlloc_1795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1795_, 0, v___x_1792_);
v___x_1794_ = v_reuseFailAlloc_1795_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
return v___x_1794_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg___boxed(lean_object* v_msg_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_){
_start:
{
lean_object* v_res_1801_; 
v_res_1801_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1797_, v___y_1798_, v___y_1799_);
lean_dec(v___y_1799_);
lean_dec_ref(v___y_1798_);
return v_res_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl(lean_object* v_n_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v___x_1808_; lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1826_; 
lean_inc(v_n_1804_);
v___x_1808_ = l_Lean_IR_findDecl___redArg(v_n_1804_, v_a_1806_);
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1826_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1826_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
if (lean_obj_tag(v_a_1809_) == 1)
{
lean_object* v_val_1813_; lean_object* v___x_1815_; 
lean_dec(v_n_1804_);
v_val_1813_ = lean_ctor_get(v_a_1809_, 0);
lean_inc(v_val_1813_);
lean_dec_ref_known(v_a_1809_, 1);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v_val_1813_);
v___x_1815_ = v___x_1811_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1816_; 
v_reuseFailAlloc_1816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1816_, 0, v_val_1813_);
v___x_1815_ = v_reuseFailAlloc_1816_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
return v___x_1815_;
}
}
else
{
lean_object* v___x_1817_; uint8_t v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
lean_del_object(v___x_1811_);
lean_dec(v_a_1809_);
v___x_1817_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_1818_ = 1;
v___x_1819_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_1804_, v___x_1818_);
v___x_1820_ = lean_string_append(v___x_1817_, v___x_1819_);
lean_dec_ref(v___x_1819_);
v___x_1821_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_1822_ = lean_string_append(v___x_1820_, v___x_1821_);
v___x_1823_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
v___x_1824_ = l_Lean_MessageData_ofFormat(v___x_1823_);
v___x_1825_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_1824_, v_a_1805_, v_a_1806_);
return v___x_1825_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl___boxed(lean_object* v_n_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v_res_1831_; 
v_res_1831_ = l_Lean_IR_getDecl(v_n_1827_, v_a_1828_, v_a_1829_);
lean_dec(v_a_1829_);
lean_dec_ref(v_a_1828_);
return v_res_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(lean_object* v_00_u03b1_1832_, lean_object* v_msg_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
lean_object* v___x_1837_; 
v___x_1837_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v_msg_1833_, v___y_1834_, v___y_1835_);
return v___x_1837_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___boxed(lean_object* v_00_u03b1_1838_, lean_object* v_msg_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0(v_00_u03b1_1838_, v_msg_1839_, v___y_1840_, v___y_1841_);
lean_dec(v___y_1841_);
lean_dec_ref(v___y_1840_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg(lean_object* v_n_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v_env_1849_; lean_object* v___x_1850_; lean_object* v_toEnvExtension_1851_; lean_object* v_asyncMode_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1847_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1848_ = lean_st_ref_get(v_a_1845_);
v_env_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc_ref(v_env_1849_);
lean_dec(v___x_1848_);
v___x_1850_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1851_ = lean_ctor_get(v___x_1850_, 0);
v_asyncMode_1852_ = lean_ctor_get(v_toEnvExtension_1851_, 2);
v___x_1853_ = lean_box(0);
v___x_1854_ = l_Lean_SimplePersistentEnvExtension_getState___redArg(v___x_1847_, v___x_1850_, v_env_1849_, v_asyncMode_1852_, v___x_1853_);
v___x_1855_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_IR_findEnvDecl_spec__0___redArg(v___x_1854_, v_n_1844_);
lean_dec(v___x_1854_);
v___x_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1855_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___redArg___boxed(lean_object* v_n_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_){
_start:
{
lean_object* v_res_1860_; 
v_res_1860_ = l_Lean_IR_findLocalDecl___redArg(v_n_1857_, v_a_1858_);
lean_dec(v_a_1858_);
lean_dec(v_n_1857_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl(lean_object* v_n_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_Lean_IR_findLocalDecl___redArg(v_n_1861_, v_a_1863_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findLocalDecl___boxed(lean_object* v_n_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v_res_1870_; 
v_res_1870_ = l_Lean_IR_findLocalDecl(v_n_1866_, v_a_1867_, v_a_1868_);
lean_dec(v_a_1868_);
lean_dec_ref(v_a_1867_);
lean_dec(v_n_1866_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecls(lean_object* v_env_1871_){
_start:
{
lean_object* v___x_1872_; lean_object* v_toEnvExtension_1873_; lean_object* v_asyncMode_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1872_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1873_ = lean_ctor_get(v___x_1872_, 0);
v_asyncMode_1874_ = lean_ctor_get(v_toEnvExtension_1873_, 2);
v___x_1875_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_1876_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_1875_, v___x_1872_, v_env_1871_, v_asyncMode_1874_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__0(lean_object* v_addEntryFn_1877_, lean_object* v___x_1878_, lean_object* v_s_1879_){
_start:
{
lean_object* v_importedEntries_1880_; lean_object* v_state_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1889_; 
v_importedEntries_1880_ = lean_ctor_get(v_s_1879_, 0);
v_state_1881_ = lean_ctor_get(v_s_1879_, 1);
v_isSharedCheck_1889_ = !lean_is_exclusive(v_s_1879_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1883_ = v_s_1879_;
v_isShared_1884_ = v_isSharedCheck_1889_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_state_1881_);
lean_inc(v_importedEntries_1880_);
lean_dec(v_s_1879_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1889_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_state_1885_; lean_object* v___x_1887_; 
v_state_1885_ = lean_apply_2(v_addEntryFn_1877_, v_state_1881_, v___x_1878_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 1, v_state_1885_);
v___x_1887_ = v___x_1883_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_importedEntries_1880_);
lean_ctor_set(v_reuseFailAlloc_1888_, 1, v_state_1885_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___lam__1(lean_object* v_addEntryFn_1890_, lean_object* v_decl_1891_, lean_object* v_s_1892_){
_start:
{
lean_object* v_importedEntries_1893_; lean_object* v_state_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1902_; 
v_importedEntries_1893_ = lean_ctor_get(v_s_1892_, 0);
v_state_1894_ = lean_ctor_get(v_s_1892_, 1);
v_isSharedCheck_1902_ = !lean_is_exclusive(v_s_1892_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1896_ = v_s_1892_;
v_isShared_1897_ = v_isSharedCheck_1902_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_state_1894_);
lean_inc(v_importedEntries_1893_);
lean_dec(v_s_1892_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1902_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v_state_1898_; lean_object* v___x_1900_; 
v_state_1898_ = lean_apply_2(v_addEntryFn_1890_, v_state_1894_, v_decl_1891_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 1, v_state_1898_);
v___x_1900_ = v___x_1896_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_importedEntries_1893_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v_state_1898_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__0(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; 
v___x_1903_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_addTrace___at___00Lean_IR_log_spec__0_spec__0___closed__0);
v___x_1904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1903_);
return v___x_1904_;
}
}
static lean_object* _init_l_Lean_IR_addDecl___redArg___closed__1(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1905_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__0, &l_Lean_IR_addDecl___redArg___closed__0_once, _init_l_Lean_IR_addDecl___redArg___closed__0);
v___x_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1906_, 0, v___x_1905_);
lean_ctor_set(v___x_1906_, 1, v___x_1905_);
return v___x_1906_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg(lean_object* v_decl_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v___y_1911_; lean_object* v_nextMacroScope_1912_; lean_object* v_ngen_1913_; lean_object* v_auxDeclNGen_1914_; lean_object* v_traceState_1915_; lean_object* v_recordedDeps_1916_; lean_object* v_messages_1917_; lean_object* v_infoState_1918_; lean_object* v_snapshotTasks_1919_; lean_object* v___y_1920_; lean_object* v___y_1921_; lean_object* v___x_1928_; lean_object* v_env_1929_; lean_object* v_nextMacroScope_1930_; lean_object* v_ngen_1931_; lean_object* v_auxDeclNGen_1932_; lean_object* v_traceState_1933_; lean_object* v_recordedDeps_1934_; lean_object* v_messages_1935_; lean_object* v_infoState_1936_; lean_object* v_snapshotTasks_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1986_; 
v___x_1928_ = lean_st_ref_take(v_a_1908_);
v_env_1929_ = lean_ctor_get(v___x_1928_, 0);
v_nextMacroScope_1930_ = lean_ctor_get(v___x_1928_, 1);
v_ngen_1931_ = lean_ctor_get(v___x_1928_, 2);
v_auxDeclNGen_1932_ = lean_ctor_get(v___x_1928_, 3);
v_traceState_1933_ = lean_ctor_get(v___x_1928_, 4);
v_recordedDeps_1934_ = lean_ctor_get(v___x_1928_, 6);
v_messages_1935_ = lean_ctor_get(v___x_1928_, 7);
v_infoState_1936_ = lean_ctor_get(v___x_1928_, 8);
v_snapshotTasks_1937_ = lean_ctor_get(v___x_1928_, 9);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1928_);
if (v_isSharedCheck_1986_ == 0)
{
lean_object* v_unused_1987_; 
v_unused_1987_ = lean_ctor_get(v___x_1928_, 5);
lean_dec(v_unused_1987_);
v___x_1939_ = v___x_1928_;
v_isShared_1940_ = v_isSharedCheck_1986_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_snapshotTasks_1937_);
lean_inc(v_infoState_1936_);
lean_inc(v_messages_1935_);
lean_inc(v_recordedDeps_1934_);
lean_inc(v_traceState_1933_);
lean_inc(v_auxDeclNGen_1932_);
lean_inc(v_ngen_1931_);
lean_inc(v_nextMacroScope_1930_);
lean_inc(v_env_1929_);
lean_dec(v___x_1928_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1986_;
goto v_resetjp_1938_;
}
v___jp_1910_:
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; 
lean_inc_ref(v___y_1920_);
v___x_1922_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1922_, 0, v___y_1921_);
lean_ctor_set(v___x_1922_, 1, v_nextMacroScope_1912_);
lean_ctor_set(v___x_1922_, 2, v_ngen_1913_);
lean_ctor_set(v___x_1922_, 3, v_auxDeclNGen_1914_);
lean_ctor_set(v___x_1922_, 4, v_traceState_1915_);
lean_ctor_set(v___x_1922_, 5, v___y_1920_);
lean_ctor_set(v___x_1922_, 6, v_recordedDeps_1916_);
lean_ctor_set(v___x_1922_, 7, v_messages_1917_);
lean_ctor_set(v___x_1922_, 8, v_infoState_1918_);
lean_ctor_set(v___x_1922_, 9, v_snapshotTasks_1919_);
v___x_1923_ = lean_st_ref_put(v_a_1908_, v___x_1922_);
v___x_1924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1924_, 0, v___y_1911_);
return v___x_1924_;
}
v___jp_1925_:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; 
v___x_1926_ = lean_box(0);
v___x_1927_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1926_);
return v___x_1927_;
}
v_resetjp_1938_:
{
lean_object* v___y_1942_; lean_object* v___x_1975_; lean_object* v_toEnvExtension_1976_; lean_object* v_addEntryFn_1977_; lean_object* v_asyncMode_1978_; uint8_t v_logWrites_1979_; lean_object* v___f_1980_; lean_object* v___x_1981_; uint8_t v___x_1982_; 
v___x_1975_ = l_Lean_IR_declMapExt;
v_toEnvExtension_1976_ = lean_ctor_get(v___x_1975_, 0);
v_addEntryFn_1977_ = lean_ctor_get(v___x_1975_, 3);
v_asyncMode_1978_ = lean_ctor_get(v_toEnvExtension_1976_, 2);
v_logWrites_1979_ = lean_ctor_get_uint8(v_toEnvExtension_1976_, sizeof(void*)*6);
lean_inc_ref(v_decl_1907_);
lean_inc(v_addEntryFn_1977_);
v___f_1980_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1980_, 0, v_addEntryFn_1977_);
lean_closure_set(v___f_1980_, 1, v_decl_1907_);
v___x_1981_ = lean_box(0);
v___x_1982_ = 1;
if (v_logWrites_1979_ == 0)
{
lean_object* v___x_1983_; 
lean_inc_ref(v_toEnvExtension_1976_);
v___x_1983_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1976_, v_env_1929_, v___f_1980_, v_asyncMode_1978_, v___x_1981_, v___x_1982_);
v___y_1942_ = v___x_1983_;
goto v___jp_1941_;
}
else
{
lean_object* v___x_1984_; lean_object* v___x_1985_; 
lean_inc_ref_n(v_toEnvExtension_1976_, 2);
v___x_1984_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1976_, v_env_1929_);
lean_dec_ref(v_env_1929_);
v___x_1985_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1976_, v___x_1984_, v___f_1980_, v_asyncMode_1978_, v___x_1981_, v___x_1982_);
v___y_1942_ = v___x_1985_;
goto v___jp_1941_;
}
v___jp_1941_:
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
v___x_1943_ = lean_obj_once(&l_Lean_IR_addDecl___redArg___closed__1, &l_Lean_IR_addDecl___redArg___closed__1_once, _init_l_Lean_IR_addDecl___redArg___closed__1);
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 5, v___x_1943_);
lean_ctor_set(v___x_1939_, 0, v___y_1942_);
v___x_1945_ = v___x_1939_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___y_1942_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_nextMacroScope_1930_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_ngen_1931_);
lean_ctor_set(v_reuseFailAlloc_1974_, 3, v_auxDeclNGen_1932_);
lean_ctor_set(v_reuseFailAlloc_1974_, 4, v_traceState_1933_);
lean_ctor_set(v_reuseFailAlloc_1974_, 5, v___x_1943_);
lean_ctor_set(v_reuseFailAlloc_1974_, 6, v_recordedDeps_1934_);
lean_ctor_set(v_reuseFailAlloc_1974_, 7, v_messages_1935_);
lean_ctor_set(v_reuseFailAlloc_1974_, 8, v_infoState_1936_);
lean_ctor_set(v_reuseFailAlloc_1974_, 9, v_snapshotTasks_1937_);
v___x_1945_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
lean_object* v___x_1946_; 
v___x_1946_ = lean_st_ref_put(v_a_1908_, v___x_1945_);
if (lean_obj_tag(v_decl_1907_) == 0)
{
lean_object* v_info_1947_; lean_object* v_sorryDep_x3f_1948_; 
v_info_1947_ = lean_ctor_get(v_decl_1907_, 4);
v_sorryDep_x3f_1948_ = lean_ctor_get(v_info_1947_, 0);
lean_inc(v_sorryDep_x3f_1948_);
if (lean_obj_tag(v_sorryDep_x3f_1948_) == 1)
{
lean_object* v_f_1949_; lean_object* v_val_1950_; lean_object* v___x_1951_; lean_object* v_env_1952_; lean_object* v_nextMacroScope_1953_; lean_object* v_ngen_1954_; lean_object* v_auxDeclNGen_1955_; lean_object* v_traceState_1956_; lean_object* v_recordedDeps_1957_; lean_object* v_messages_1958_; lean_object* v_infoState_1959_; lean_object* v_snapshotTasks_1960_; lean_object* v___x_1961_; lean_object* v_toEnvExtension_1962_; lean_object* v_addEntryFn_1963_; lean_object* v_asyncMode_1964_; uint8_t v_logWrites_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___f_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v_f_1949_ = lean_ctor_get(v_decl_1907_, 0);
lean_inc(v_f_1949_);
lean_dec_ref_known(v_decl_1907_, 5);
v_val_1950_ = lean_ctor_get(v_sorryDep_x3f_1948_, 0);
lean_inc(v_val_1950_);
lean_dec_ref_known(v_sorryDep_x3f_1948_, 1);
v___x_1951_ = lean_st_ref_take(v_a_1908_);
v_env_1952_ = lean_ctor_get(v___x_1951_, 0);
lean_inc_ref(v_env_1952_);
v_nextMacroScope_1953_ = lean_ctor_get(v___x_1951_, 1);
lean_inc(v_nextMacroScope_1953_);
v_ngen_1954_ = lean_ctor_get(v___x_1951_, 2);
lean_inc_ref(v_ngen_1954_);
v_auxDeclNGen_1955_ = lean_ctor_get(v___x_1951_, 3);
lean_inc_ref(v_auxDeclNGen_1955_);
v_traceState_1956_ = lean_ctor_get(v___x_1951_, 4);
lean_inc_ref(v_traceState_1956_);
v_recordedDeps_1957_ = lean_ctor_get(v___x_1951_, 6);
lean_inc_ref(v_recordedDeps_1957_);
v_messages_1958_ = lean_ctor_get(v___x_1951_, 7);
lean_inc_ref(v_messages_1958_);
v_infoState_1959_ = lean_ctor_get(v___x_1951_, 8);
lean_inc_ref(v_infoState_1959_);
v_snapshotTasks_1960_ = lean_ctor_get(v___x_1951_, 9);
lean_inc_ref(v_snapshotTasks_1960_);
lean_dec(v___x_1951_);
v___x_1961_ = l_Lean_IR_sorryDepExt;
v_toEnvExtension_1962_ = lean_ctor_get(v___x_1961_, 0);
v_addEntryFn_1963_ = lean_ctor_get(v___x_1961_, 3);
v_asyncMode_1964_ = lean_ctor_get(v_toEnvExtension_1962_, 2);
v_logWrites_1965_ = lean_ctor_get_uint8(v_toEnvExtension_1962_, sizeof(void*)*6);
v___x_1966_ = lean_box(0);
v___x_1967_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1967_, 0, v_f_1949_);
lean_ctor_set(v___x_1967_, 1, v_val_1950_);
lean_inc(v_addEntryFn_1963_);
v___f_1968_ = lean_alloc_closure((void*)(l_Lean_IR_addDecl___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1968_, 0, v_addEntryFn_1963_);
lean_closure_set(v___f_1968_, 1, v___x_1967_);
v___x_1969_ = lean_box(0);
v___x_1970_ = 1;
if (v_logWrites_1965_ == 0)
{
lean_object* v___x_1971_; 
lean_inc_ref(v_toEnvExtension_1962_);
v___x_1971_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1962_, v_env_1952_, v___f_1968_, v_asyncMode_1964_, v___x_1969_, v___x_1970_);
v___y_1911_ = v___x_1966_;
v_nextMacroScope_1912_ = v_nextMacroScope_1953_;
v_ngen_1913_ = v_ngen_1954_;
v_auxDeclNGen_1914_ = v_auxDeclNGen_1955_;
v_traceState_1915_ = v_traceState_1956_;
v_recordedDeps_1916_ = v_recordedDeps_1957_;
v_messages_1917_ = v_messages_1958_;
v_infoState_1918_ = v_infoState_1959_;
v_snapshotTasks_1919_ = v_snapshotTasks_1960_;
v___y_1920_ = v___x_1943_;
v___y_1921_ = v___x_1971_;
goto v___jp_1910_;
}
else
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
lean_inc_ref_n(v_toEnvExtension_1962_, 2);
v___x_1972_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1962_, v_env_1952_);
lean_dec_ref(v_env_1952_);
v___x_1973_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1962_, v___x_1972_, v___f_1968_, v_asyncMode_1964_, v___x_1969_, v___x_1970_);
v___y_1911_ = v___x_1966_;
v_nextMacroScope_1912_ = v_nextMacroScope_1953_;
v_ngen_1913_ = v_ngen_1954_;
v_auxDeclNGen_1914_ = v_auxDeclNGen_1955_;
v_traceState_1915_ = v_traceState_1956_;
v_recordedDeps_1916_ = v_recordedDeps_1957_;
v_messages_1917_ = v_messages_1958_;
v_infoState_1918_ = v_infoState_1959_;
v_snapshotTasks_1919_ = v_snapshotTasks_1960_;
v___y_1920_ = v___x_1943_;
v___y_1921_ = v___x_1973_;
goto v___jp_1910_;
}
}
else
{
lean_dec(v_sorryDep_x3f_1948_);
lean_dec_ref_known(v_decl_1907_, 5);
goto v___jp_1925_;
}
}
else
{
lean_dec_ref(v_decl_1907_);
goto v___jp_1925_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___redArg___boxed(lean_object* v_decl_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_){
_start:
{
lean_object* v_res_1991_; 
v_res_1991_ = l_Lean_IR_addDecl___redArg(v_decl_1988_, v_a_1989_);
lean_dec(v_a_1989_);
return v_res_1991_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl(lean_object* v_decl_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Lean_IR_addDecl___redArg(v_decl_1992_, v_a_1994_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecl___boxed(lean_object* v_decl_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l_Lean_IR_addDecl(v_decl_1997_, v_a_1998_, v_a_1999_);
lean_dec(v_a_1999_);
lean_dec_ref(v_a_1998_);
return v_res_2001_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(lean_object* v_as_2002_, size_t v_i_2003_, size_t v_stop_2004_, lean_object* v_b_2005_, lean_object* v___y_2006_){
_start:
{
uint8_t v___x_2008_; 
v___x_2008_ = lean_usize_dec_eq(v_i_2003_, v_stop_2004_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = lean_array_uget_borrowed(v_as_2002_, v_i_2003_);
lean_inc(v___x_2009_);
v___x_2010_ = l_Lean_IR_addDecl___redArg(v___x_2009_, v___y_2006_);
if (lean_obj_tag(v___x_2010_) == 0)
{
lean_object* v_a_2011_; size_t v___x_2012_; size_t v___x_2013_; 
v_a_2011_ = lean_ctor_get(v___x_2010_, 0);
lean_inc(v_a_2011_);
lean_dec_ref_known(v___x_2010_, 1);
v___x_2012_ = ((size_t)1ULL);
v___x_2013_ = lean_usize_add(v_i_2003_, v___x_2012_);
v_i_2003_ = v___x_2013_;
v_b_2005_ = v_a_2011_;
goto _start;
}
else
{
return v___x_2010_;
}
}
else
{
lean_object* v___x_2015_; 
v___x_2015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2015_, 0, v_b_2005_);
return v___x_2015_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg___boxed(lean_object* v_as_2016_, lean_object* v_i_2017_, lean_object* v_stop_2018_, lean_object* v_b_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_){
_start:
{
size_t v_i_boxed_2022_; size_t v_stop_boxed_2023_; lean_object* v_res_2024_; 
v_i_boxed_2022_ = lean_unbox_usize(v_i_2017_);
lean_dec(v_i_2017_);
v_stop_boxed_2023_ = lean_unbox_usize(v_stop_2018_);
lean_dec(v_stop_2018_);
v_res_2024_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2016_, v_i_boxed_2022_, v_stop_boxed_2023_, v_b_2019_, v___y_2020_);
lean_dec(v___y_2020_);
lean_dec_ref(v_as_2016_);
return v_res_2024_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls(lean_object* v_decls_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; uint8_t v___x_2032_; 
v___x_2029_ = lean_unsigned_to_nat(0u);
v___x_2030_ = lean_array_get_size(v_decls_2025_);
v___x_2031_ = lean_box(0);
v___x_2032_ = lean_nat_dec_lt(v___x_2029_, v___x_2030_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; 
v___x_2033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
return v___x_2033_;
}
else
{
size_t v___x_2034_; size_t v___x_2035_; lean_object* v___x_2036_; 
v___x_2034_ = ((size_t)0ULL);
v___x_2035_ = lean_usize_of_nat(v___x_2030_);
v___x_2036_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_decls_2025_, v___x_2034_, v___x_2035_, v___x_2031_, v_a_2027_);
return v___x_2036_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_addDecls___boxed(lean_object* v_decls_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_){
_start:
{
lean_object* v_res_2041_; 
v_res_2041_ = l_Lean_IR_addDecls(v_decls_2037_, v_a_2038_, v_a_2039_);
lean_dec(v_a_2039_);
lean_dec_ref(v_a_2038_);
lean_dec_ref(v_decls_2037_);
return v_res_2041_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(lean_object* v_as_2042_, size_t v_i_2043_, size_t v_stop_2044_, lean_object* v_b_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_){
_start:
{
lean_object* v___x_2049_; 
v___x_2049_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___redArg(v_as_2042_, v_i_2043_, v_stop_2044_, v_b_2045_, v___y_2047_);
return v___x_2049_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0___boxed(lean_object* v_as_2050_, lean_object* v_i_2051_, lean_object* v_stop_2052_, lean_object* v_b_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
size_t v_i_boxed_2057_; size_t v_stop_boxed_2058_; lean_object* v_res_2059_; 
v_i_boxed_2057_ = lean_unbox_usize(v_i_2051_);
lean_dec(v_i_2051_);
v_stop_boxed_2058_ = lean_unbox_usize(v_stop_2052_);
lean_dec(v_stop_2052_);
v_res_2059_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_addDecls_spec__0(v_as_2050_, v_i_boxed_2057_, v_stop_boxed_2058_, v_b_2053_, v___y_2054_, v___y_2055_);
lean_dec(v___y_2055_);
lean_dec_ref(v___y_2054_);
lean_dec_ref(v_as_2050_);
return v_res_2059_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(lean_object* v_n_2063_, lean_object* v_as_2064_, size_t v_sz_2065_, size_t v_i_2066_, lean_object* v_b_2067_){
_start:
{
uint8_t v___x_2068_; 
v___x_2068_ = lean_usize_dec_lt(v_i_2066_, v_sz_2065_);
if (v___x_2068_ == 0)
{
lean_inc_ref(v_b_2067_);
return v_b_2067_;
}
else
{
lean_object* v___x_2069_; lean_object* v_a_2070_; lean_object* v___x_2071_; uint8_t v___x_2072_; 
v___x_2069_ = lean_box(0);
v_a_2070_ = lean_array_uget_borrowed(v_as_2064_, v_i_2066_);
v___x_2071_ = l_Lean_IR_Decl_name(v_a_2070_);
v___x_2072_ = lean_name_eq(v___x_2071_, v_n_2063_);
lean_dec(v___x_2071_);
if (v___x_2072_ == 0)
{
lean_object* v___x_2073_; size_t v___x_2074_; size_t v___x_2075_; 
v___x_2073_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v___x_2074_ = ((size_t)1ULL);
v___x_2075_ = lean_usize_add(v_i_2066_, v___x_2074_);
v_i_2066_ = v___x_2075_;
v_b_2067_ = v___x_2073_;
goto _start;
}
else
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; 
lean_inc(v_a_2070_);
v___x_2077_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2077_, 0, v_a_2070_);
v___x_2078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2077_);
v___x_2079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2079_, 0, v___x_2078_);
lean_ctor_set(v___x_2079_, 1, v___x_2069_);
return v___x_2079_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___boxed(lean_object* v_n_2080_, lean_object* v_as_2081_, lean_object* v_sz_2082_, lean_object* v_i_2083_, lean_object* v_b_2084_){
_start:
{
size_t v_sz_boxed_2085_; size_t v_i_boxed_2086_; lean_object* v_res_2087_; 
v_sz_boxed_2085_ = lean_unbox_usize(v_sz_2082_);
lean_dec(v_sz_2082_);
v_i_boxed_2086_ = lean_unbox_usize(v_i_2083_);
lean_dec(v_i_2083_);
v_res_2087_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2080_, v_as_2081_, v_sz_boxed_2085_, v_i_boxed_2086_, v_b_2084_);
lean_dec_ref(v_b_2084_);
lean_dec_ref(v_as_2081_);
lean_dec(v_n_2080_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27(lean_object* v_env_2088_, lean_object* v_n_2089_, lean_object* v_decls_2090_){
_start:
{
lean_object* v___x_2091_; size_t v_sz_2092_; size_t v___x_2093_; lean_object* v___x_2094_; lean_object* v_fst_2095_; 
v___x_2091_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0___closed__0));
v_sz_2092_ = lean_array_size(v_decls_2090_);
v___x_2093_ = ((size_t)0ULL);
v___x_2094_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_IR_findEnvDecl_x27_spec__0(v_n_2089_, v_decls_2090_, v_sz_2092_, v___x_2093_, v___x_2091_);
v_fst_2095_ = lean_ctor_get(v___x_2094_, 0);
lean_inc(v_fst_2095_);
lean_dec_ref(v___x_2094_);
if (lean_obj_tag(v_fst_2095_) == 0)
{
lean_object* v___x_2096_; 
v___x_2096_ = l_Lean_IR_findEnvDecl(v_env_2088_, v_n_2089_);
return v___x_2096_;
}
else
{
lean_object* v_val_2097_; 
v_val_2097_ = lean_ctor_get(v_fst_2095_, 0);
lean_inc(v_val_2097_);
lean_dec_ref_known(v_fst_2095_, 1);
if (lean_obj_tag(v_val_2097_) == 0)
{
lean_object* v___x_2098_; 
v___x_2098_ = l_Lean_IR_findEnvDecl(v_env_2088_, v_n_2089_);
return v___x_2098_;
}
else
{
lean_dec(v_n_2089_);
lean_dec_ref(v_env_2088_);
return v_val_2097_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findEnvDecl_x27___boxed(lean_object* v_env_2099_, lean_object* v_n_2100_, lean_object* v_decls_2101_){
_start:
{
lean_object* v_res_2102_; 
v_res_2102_ = l_Lean_IR_findEnvDecl_x27(v_env_2099_, v_n_2100_, v_decls_2101_);
lean_dec_ref(v_decls_2101_);
return v_res_2102_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg(lean_object* v_n_2103_, lean_object* v_decls_2104_, lean_object* v_a_2105_){
_start:
{
lean_object* v___x_2107_; lean_object* v_env_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2107_ = lean_st_ref_get(v_a_2105_);
v_env_2108_ = lean_ctor_get(v___x_2107_, 0);
lean_inc_ref(v_env_2108_);
lean_dec(v___x_2107_);
v___x_2109_ = l_Lean_IR_findEnvDecl_x27(v_env_2108_, v_n_2103_, v_decls_2104_);
v___x_2110_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2110_, 0, v___x_2109_);
return v___x_2110_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___redArg___boxed(lean_object* v_n_2111_, lean_object* v_decls_2112_, lean_object* v_a_2113_, lean_object* v_a_2114_){
_start:
{
lean_object* v_res_2115_; 
v_res_2115_ = l_Lean_IR_findDecl_x27___redArg(v_n_2111_, v_decls_2112_, v_a_2113_);
lean_dec(v_a_2113_);
lean_dec_ref(v_decls_2112_);
return v_res_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27(lean_object* v_n_2116_, lean_object* v_decls_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = l_Lean_IR_findDecl_x27___redArg(v_n_2116_, v_decls_2117_, v_a_2119_);
return v___x_2121_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_findDecl_x27___boxed(lean_object* v_n_2122_, lean_object* v_decls_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_){
_start:
{
lean_object* v_res_2127_; 
v_res_2127_ = l_Lean_IR_findDecl_x27(v_n_2122_, v_decls_2123_, v_a_2124_, v_a_2125_);
lean_dec(v_a_2125_);
lean_dec_ref(v_a_2124_);
lean_dec_ref(v_decls_2123_);
return v_res_2127_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(lean_object* v_n_2128_, lean_object* v_as_2129_, size_t v_i_2130_, size_t v_stop_2131_){
_start:
{
uint8_t v___x_2132_; 
v___x_2132_ = lean_usize_dec_eq(v_i_2130_, v_stop_2131_);
if (v___x_2132_ == 0)
{
lean_object* v___x_2133_; lean_object* v___x_2134_; uint8_t v___x_2135_; 
v___x_2133_ = lean_array_uget_borrowed(v_as_2129_, v_i_2130_);
v___x_2134_ = l_Lean_IR_Decl_name(v___x_2133_);
v___x_2135_ = lean_name_eq(v___x_2134_, v_n_2128_);
lean_dec(v___x_2134_);
if (v___x_2135_ == 0)
{
size_t v___x_2136_; size_t v___x_2137_; 
v___x_2136_ = ((size_t)1ULL);
v___x_2137_ = lean_usize_add(v_i_2130_, v___x_2136_);
v_i_2130_ = v___x_2137_;
goto _start;
}
else
{
return v___x_2135_;
}
}
else
{
uint8_t v___x_2139_; 
v___x_2139_ = 0;
return v___x_2139_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0___boxed(lean_object* v_n_2140_, lean_object* v_as_2141_, lean_object* v_i_2142_, lean_object* v_stop_2143_){
_start:
{
size_t v_i_boxed_2144_; size_t v_stop_boxed_2145_; uint8_t v_res_2146_; lean_object* v_r_2147_; 
v_i_boxed_2144_ = lean_unbox_usize(v_i_2142_);
lean_dec(v_i_2142_);
v_stop_boxed_2145_ = lean_unbox_usize(v_stop_2143_);
lean_dec(v_stop_2143_);
v_res_2146_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2140_, v_as_2141_, v_i_boxed_2144_, v_stop_boxed_2145_);
lean_dec_ref(v_as_2141_);
lean_dec(v_n_2140_);
v_r_2147_ = lean_box(v_res_2146_);
return v_r_2147_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg(lean_object* v_n_2148_, lean_object* v_decls_2149_, lean_object* v_a_2150_){
_start:
{
lean_object* v___x_2152_; lean_object* v___x_2153_; uint8_t v___x_2154_; 
v___x_2152_ = lean_unsigned_to_nat(0u);
v___x_2153_ = lean_array_get_size(v_decls_2149_);
v___x_2154_ = lean_nat_dec_lt(v___x_2152_, v___x_2153_);
if (v___x_2154_ == 0)
{
lean_object* v___x_2155_; 
v___x_2155_ = l_Lean_IR_containsDecl___redArg(v_n_2148_, v_a_2150_);
return v___x_2155_;
}
else
{
if (v___x_2154_ == 0)
{
lean_object* v___x_2156_; 
v___x_2156_ = l_Lean_IR_containsDecl___redArg(v_n_2148_, v_a_2150_);
return v___x_2156_;
}
else
{
size_t v___x_2157_; size_t v___x_2158_; uint8_t v___x_2159_; 
v___x_2157_ = ((size_t)0ULL);
v___x_2158_ = lean_usize_of_nat(v___x_2153_);
v___x_2159_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_containsDecl_x27_spec__0(v_n_2148_, v_decls_2149_, v___x_2157_, v___x_2158_);
if (v___x_2159_ == 0)
{
lean_object* v___x_2160_; 
v___x_2160_ = l_Lean_IR_containsDecl___redArg(v_n_2148_, v_a_2150_);
return v___x_2160_;
}
else
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
lean_dec(v_n_2148_);
v___x_2161_ = lean_box(v___x_2154_);
v___x_2162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2162_, 0, v___x_2161_);
return v___x_2162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___redArg___boxed(lean_object* v_n_2163_, lean_object* v_decls_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_){
_start:
{
lean_object* v_res_2167_; 
v_res_2167_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2163_, v_decls_2164_, v_a_2165_);
lean_dec(v_a_2165_);
lean_dec_ref(v_decls_2164_);
return v_res_2167_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27(lean_object* v_n_2168_, lean_object* v_decls_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_){
_start:
{
lean_object* v___x_2173_; 
v___x_2173_ = l_Lean_IR_containsDecl_x27___redArg(v_n_2168_, v_decls_2169_, v_a_2171_);
return v___x_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_containsDecl_x27___boxed(lean_object* v_n_2174_, lean_object* v_decls_2175_, lean_object* v_a_2176_, lean_object* v_a_2177_, lean_object* v_a_2178_){
_start:
{
lean_object* v_res_2179_; 
v_res_2179_ = l_Lean_IR_containsDecl_x27(v_n_2174_, v_decls_2175_, v_a_2176_, v_a_2177_);
lean_dec(v_a_2177_);
lean_dec_ref(v_a_2176_);
lean_dec_ref(v_decls_2175_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27(lean_object* v_n_2180_, lean_object* v_decls_2181_, lean_object* v_a_2182_, lean_object* v_a_2183_){
_start:
{
lean_object* v___x_2185_; lean_object* v_a_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2203_; 
lean_inc(v_n_2180_);
v___x_2185_ = l_Lean_IR_findDecl_x27___redArg(v_n_2180_, v_decls_2181_, v_a_2183_);
v_a_2186_ = lean_ctor_get(v___x_2185_, 0);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___x_2185_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2188_ = v___x_2185_;
v_isShared_2189_ = v_isSharedCheck_2203_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_a_2186_);
lean_dec(v___x_2185_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2203_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
if (lean_obj_tag(v_a_2186_) == 1)
{
lean_object* v_val_2190_; lean_object* v___x_2192_; 
lean_dec(v_n_2180_);
v_val_2190_ = lean_ctor_get(v_a_2186_, 0);
lean_inc(v_val_2190_);
lean_dec_ref_known(v_a_2186_, 1);
if (v_isShared_2189_ == 0)
{
lean_ctor_set(v___x_2188_, 0, v_val_2190_);
v___x_2192_ = v___x_2188_;
goto v_reusejp_2191_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v_val_2190_);
v___x_2192_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2191_;
}
v_reusejp_2191_:
{
return v___x_2192_;
}
}
else
{
lean_object* v___x_2194_; uint8_t v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
lean_del_object(v___x_2188_);
lean_dec(v_a_2186_);
v___x_2194_ = ((lean_object*)(l_Lean_IR_getDecl___closed__0));
v___x_2195_ = 1;
v___x_2196_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_2180_, v___x_2195_);
v___x_2197_ = lean_string_append(v___x_2194_, v___x_2196_);
lean_dec_ref(v___x_2196_);
v___x_2198_ = ((lean_object*)(l_Lean_IR_getDecl___closed__1));
v___x_2199_ = lean_string_append(v___x_2197_, v___x_2198_);
v___x_2200_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2200_, 0, v___x_2199_);
v___x_2201_ = l_Lean_MessageData_ofFormat(v___x_2200_);
v___x_2202_ = l_Lean_throwError___at___00Lean_IR_getDecl_spec__0___redArg(v___x_2201_, v_a_2182_, v_a_2183_);
return v___x_2202_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getDecl_x27___boxed(lean_object* v_n_2204_, lean_object* v_decls_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_){
_start:
{
lean_object* v_res_2209_; 
v_res_2209_ = l_Lean_IR_getDecl_x27(v_n_2204_, v_decls_2205_, v_a_2206_, v_a_2207_);
lean_dec(v_a_2207_);
lean_dec_ref(v_a_2206_);
lean_dec_ref(v_decls_2205_);
return v_res_2209_;
}
}
LEAN_EXPORT lean_object* lean_decl_get_sorry_dep(lean_object* v_env_2210_, lean_object* v_declName_2211_){
_start:
{
lean_object* v___x_2212_; 
lean_inc(v_declName_2211_);
lean_inc_ref(v_env_2210_);
v___x_2212_ = l_Lean_IR_findEnvDecl(v_env_2210_, v_declName_2211_);
if (lean_obj_tag(v___x_2212_) == 1)
{
lean_object* v_val_2213_; 
v_val_2213_ = lean_ctor_get(v___x_2212_, 0);
lean_inc(v_val_2213_);
lean_dec_ref_known(v___x_2212_, 1);
if (lean_obj_tag(v_val_2213_) == 0)
{
lean_object* v_info_2214_; lean_object* v_sorryDep_x3f_2215_; 
v_info_2214_ = lean_ctor_get(v_val_2213_, 4);
lean_inc_ref(v_info_2214_);
lean_dec_ref_known(v_val_2213_, 5);
v_sorryDep_x3f_2215_ = lean_ctor_get(v_info_2214_, 0);
lean_inc(v_sorryDep_x3f_2215_);
lean_dec_ref(v_info_2214_);
if (lean_obj_tag(v_sorryDep_x3f_2215_) == 1)
{
return v_sorryDep_x3f_2215_;
}
else
{
lean_object* v___x_2216_; 
lean_dec(v_sorryDep_x3f_2215_);
lean_inc(v_declName_2211_);
lean_inc_ref(v_env_2210_);
v___x_2216_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2210_, v_declName_2211_);
return v___x_2216_;
}
}
else
{
lean_object* v___x_2217_; 
lean_dec(v_val_2213_);
lean_inc(v_declName_2211_);
lean_inc_ref(v_env_2210_);
v___x_2217_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2210_, v_declName_2211_);
return v___x_2217_;
}
}
else
{
lean_object* v___x_2218_; 
lean_dec(v___x_2212_);
lean_inc(v_declName_2211_);
lean_inc_ref(v_env_2210_);
v___x_2218_ = l_Lean_IR_findRecordedSorryDep_x3f(v_env_2210_, v_declName_2211_);
return v___x_2218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_getSorryDep___boxed(lean_object* v_env_2219_, lean_object* v_declName_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = lean_decl_get_sorry_dep(v_env_2219_, v_declName_2220_);
lean_dec(v_declName_2220_);
lean_dec_ref(v_env_2219_);
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(uint8_t v_level_2222_, lean_object* v_env_2223_, uint8_t v_includeDecls_2224_, lean_object* v_as_2225_, size_t v_i_2226_, size_t v_stop_2227_, lean_object* v_b_2228_){
_start:
{
lean_object* v___y_2230_; uint8_t v___x_2234_; 
v___x_2234_ = lean_usize_dec_eq(v_i_2226_, v_stop_2227_);
if (v___x_2234_ == 0)
{
lean_object* v___x_2235_; 
v___x_2235_ = lean_array_uget_borrowed(v_as_2225_, v_i_2226_);
if (v_includeDecls_2224_ == 0)
{
uint8_t v___x_2246_; uint8_t v___x_2247_; 
v___x_2246_ = 1;
lean_inc(v___x_2235_);
lean_inc_ref(v_env_2223_);
v___x_2247_ = l_Lean_Environment_contains(v_env_2223_, v___x_2235_, v___x_2246_);
if (v___x_2247_ == 0)
{
goto v___jp_2236_;
}
else
{
v___y_2230_ = v_b_2228_;
goto v___jp_2229_;
}
}
else
{
goto v___jp_2236_;
}
v___jp_2236_:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; uint8_t v___x_2240_; 
v___x_2237_ = lean_box(v_level_2222_);
v___x_2238_ = lean_obj_tag_nat(v___x_2237_);
lean_dec(v___x_2237_);
v___x_2239_ = lean_unsigned_to_nat(2u);
v___x_2240_ = lean_nat_dec_eq(v___x_2238_, v___x_2239_);
if (v___x_2240_ == 0)
{
uint8_t v___x_2241_; 
lean_inc_ref(v_env_2223_);
v___x_2241_ = l_Lean_Compiler_LCNF_isDeclPublic(v_env_2223_, v___x_2235_);
if (v___x_2241_ == 0)
{
uint8_t v___x_2242_; 
lean_inc_ref(v_env_2223_);
v___x_2242_ = l_Lean_isDeclMeta(v_env_2223_, v___x_2235_);
if (v___x_2242_ == 0)
{
v___y_2230_ = v_b_2228_;
goto v___jp_2229_;
}
else
{
lean_object* v___x_2243_; 
lean_inc(v___x_2235_);
v___x_2243_ = lean_array_push(v_b_2228_, v___x_2235_);
v___y_2230_ = v___x_2243_;
goto v___jp_2229_;
}
}
else
{
lean_object* v___x_2244_; 
lean_inc(v___x_2235_);
v___x_2244_ = lean_array_push(v_b_2228_, v___x_2235_);
v___y_2230_ = v___x_2244_;
goto v___jp_2229_;
}
}
else
{
lean_object* v___x_2245_; 
lean_inc(v___x_2235_);
v___x_2245_ = lean_array_push(v_b_2228_, v___x_2235_);
v___y_2230_ = v___x_2245_;
goto v___jp_2229_;
}
}
}
else
{
lean_dec_ref(v_env_2223_);
return v_b_2228_;
}
v___jp_2229_:
{
size_t v___x_2231_; size_t v___x_2232_; 
v___x_2231_ = ((size_t)1ULL);
v___x_2232_ = lean_usize_add(v_i_2226_, v___x_2231_);
v_i_2226_ = v___x_2232_;
v_b_2228_ = v___y_2230_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1___boxed(lean_object* v_level_2248_, lean_object* v_env_2249_, lean_object* v_includeDecls_2250_, lean_object* v_as_2251_, lean_object* v_i_2252_, lean_object* v_stop_2253_, lean_object* v_b_2254_){
_start:
{
uint8_t v_level_boxed_2255_; uint8_t v_includeDecls_boxed_2256_; size_t v_i_boxed_2257_; size_t v_stop_boxed_2258_; lean_object* v_res_2259_; 
v_level_boxed_2255_ = lean_unbox(v_level_2248_);
v_includeDecls_boxed_2256_ = lean_unbox(v_includeDecls_2250_);
v_i_boxed_2257_ = lean_unbox_usize(v_i_2252_);
lean_dec(v_i_2252_);
v_stop_boxed_2258_ = lean_unbox_usize(v_stop_2253_);
lean_dec(v_stop_2253_);
v_res_2259_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_boxed_2255_, v_env_2249_, v_includeDecls_boxed_2256_, v_as_2251_, v_i_boxed_2257_, v_stop_boxed_2258_, v_b_2254_);
lean_dec_ref(v_as_2251_);
return v_res_2259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(size_t v_sz_2260_, size_t v_i_2261_, lean_object* v_bs_2262_){
_start:
{
uint8_t v___x_2263_; 
v___x_2263_ = lean_usize_dec_lt(v_i_2261_, v_sz_2260_);
if (v___x_2263_ == 0)
{
return v_bs_2262_;
}
else
{
lean_object* v_v_2264_; lean_object* v___x_2265_; lean_object* v_bs_x27_2266_; lean_object* v___x_2267_; size_t v___x_2268_; size_t v___x_2269_; lean_object* v___x_2270_; 
v_v_2264_ = lean_array_uget(v_bs_2262_, v_i_2261_);
v___x_2265_ = lean_unsigned_to_nat(0u);
v_bs_x27_2266_ = lean_array_uset(v_bs_2262_, v_i_2261_, v___x_2265_);
v___x_2267_ = l_Lean_IR_Decl_name(v_v_2264_);
lean_dec(v_v_2264_);
v___x_2268_ = ((size_t)1ULL);
v___x_2269_ = lean_usize_add(v_i_2261_, v___x_2268_);
v___x_2270_ = lean_array_uset(v_bs_x27_2266_, v_i_2261_, v___x_2267_);
v_i_2261_ = v___x_2269_;
v_bs_2262_ = v___x_2270_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0___boxed(lean_object* v_sz_2272_, lean_object* v_i_2273_, lean_object* v_bs_2274_){
_start:
{
size_t v_sz_boxed_2275_; size_t v_i_boxed_2276_; lean_object* v_res_2277_; 
v_sz_boxed_2275_ = lean_unbox_usize(v_sz_2272_);
lean_dec(v_sz_2272_);
v_i_boxed_2276_ = lean_unbox_usize(v_i_2273_);
lean_dec(v_i_2273_);
v_res_2277_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_boxed_2275_, v_i_boxed_2276_, v_bs_2274_);
return v_res_2277_;
}
}
LEAN_EXPORT lean_object* lean_get_ir_extra_const_names(lean_object* v_env_2280_, uint8_t v_level_2281_, uint8_t v_includeDecls_2282_){
_start:
{
lean_object* v___x_2283_; lean_object* v_toEnvExtension_2284_; lean_object* v_asyncMode_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; uint8_t v___x_2290_; lean_object* v_env_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; size_t v_sz_2294_; size_t v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; uint8_t v___x_2299_; 
v___x_2283_ = l_Lean_IR_declMapExt;
v_toEnvExtension_2284_ = lean_ctor_get(v___x_2283_, 0);
v_asyncMode_2285_ = lean_ctor_get(v_toEnvExtension_2284_, 2);
v___x_2286_ = lean_obj_once(&l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0, &l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0_once, _init_l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_exportIREntries___closed__0);
v___x_2287_ = lean_box(v_level_2281_);
v___x_2288_ = lean_obj_tag_nat(v___x_2287_);
lean_dec(v___x_2287_);
v___x_2289_ = lean_unsigned_to_nat(0u);
v___x_2290_ = lean_nat_dec_eq(v___x_2288_, v___x_2289_);
v_env_2291_ = l_Lean_Environment_setExporting(v_env_2280_, v___x_2290_);
lean_inc_ref(v_env_2291_);
v___x_2292_ = l_Lean_SimplePersistentEnvExtension_getEntries___redArg(v___x_2286_, v___x_2283_, v_env_2291_, v_asyncMode_2285_);
v___x_2293_ = lean_array_mk(v___x_2292_);
v_sz_2294_ = lean_array_size(v___x_2293_);
v___x_2295_ = ((size_t)0ULL);
v___x_2296_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__0(v_sz_2294_, v___x_2295_, v___x_2293_);
v___x_2297_ = lean_array_get_size(v___x_2296_);
v___x_2298_ = ((lean_object*)(l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___closed__0));
v___x_2299_ = lean_nat_dec_lt(v___x_2289_, v___x_2297_);
if (v___x_2299_ == 0)
{
lean_dec_ref(v___x_2296_);
lean_dec_ref(v_env_2291_);
return v___x_2298_;
}
else
{
size_t v___x_2300_; lean_object* v___x_2301_; 
v___x_2300_ = lean_usize_of_nat(v___x_2297_);
v___x_2301_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames_spec__1(v_level_2281_, v_env_2291_, v_includeDecls_2282_, v___x_2296_, v___x_2295_, v___x_2300_, v___x_2298_);
lean_dec_ref(v___x_2296_);
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_IR_CompilerM_0__Lean_IR_getIRExtraConstNames___boxed(lean_object* v_env_2302_, lean_object* v_level_2303_, lean_object* v_includeDecls_2304_){
_start:
{
uint8_t v_level_boxed_2305_; uint8_t v_includeDecls_boxed_2306_; lean_object* v_res_2307_; 
v_level_boxed_2305_ = lean_unbox(v_level_2303_);
v_includeDecls_boxed_2306_ = lean_unbox(v_includeDecls_2304_);
v_res_2307_ = lean_get_ir_extra_const_names(v_env_2302_, v_level_boxed_2305_, v_includeDecls_boxed_2306_);
return v_res_2307_;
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
