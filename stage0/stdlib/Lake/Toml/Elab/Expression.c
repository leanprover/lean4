// Lean compiler output
// Module: Lake.Toml.Elab.Expression
// Imports: public import Lake.Toml.Elab.Value meta import all Lake.Toml.Grammar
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
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_components(lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_findIdx_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_empty___redArg();
size_t lean_usize_of_nat(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lake_Toml_RBDict_appendArray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_push___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_getRef(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_Toml_elabSimpleKey(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lake_Toml_elabVal(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Toml_instInhabitedKeyTy_default;
LEAN_EXPORT uint8_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedKeyTy;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "value"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "table"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "array"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__2_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "dotted"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__3_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "header"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instToStringKeyTy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instToStringKeyTy___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instToStringKeyTy___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instToStringKeyTy = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instToStringKeyTy___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_isValidPrefix(uint8_t);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_isValidPrefix___boxed(lean_object*);
static const lean_array_object l_Lake_Toml_instInhabitedElabState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Toml_instInhabitedElabState_default___closed__0 = (const lean_object*)&l_Lake_Toml_instInhabitedElabState_default___closed__0_value;
static const lean_ctor_object l_Lake_Toml_instInhabitedElabState_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 0, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Toml_instInhabitedElabState_default___closed__0_value)}};
static const lean_object* l_Lake_Toml_instInhabitedElabState_default___closed__1 = (const lean_object*)&l_Lake_Toml_instInhabitedElabState_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lake_Toml_instInhabitedElabState_default = (const lean_object*)&l_Lake_Toml_instInhabitedElabState_default___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedElabState = (const lean_object*)&l_Lake_Toml_instInhabitedElabState_default___closed__1_value;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "cannot redefine "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " key `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Toml"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpleKey"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(187, 51, 117, 190, 121, 223, 170, 220)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "keyval"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 46, 78, 232, 161, 211, 209, 25)}};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "ill-formed key-value pair syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "key"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__4_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__4_value),LEAN_SCALAR_PTR_LITERAL(44, 24, 166, 18, 184, 133, 165, 53)}};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ill-formed key syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__6 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__6_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7;
static const lean_array_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "(internal) bad array key `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stdTable"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__1_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__1_value),LEAN_SCALAR_PTR_LITERAL(204, 45, 156, 80, 41, 178, 181, 196)}};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "ill-formed table syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__3_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "arrayTable"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 220, 56, 86, 146, 203, 81, 19)}};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "ill-formed array table syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "ill-formed expression syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__0_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___closed__0 = (const lean_object*)&l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_TomlElabM_run(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_TomlElabM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2(uint8_t, lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_elabToml___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "toml"};
static const lean_object* l_Lake_Toml_elabToml___closed__0 = (const lean_object*)&l_Lake_Toml_elabToml___closed__0_value;
static const lean_ctor_object l_Lake_Toml_elabToml___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Toml_elabToml___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabToml___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l_Lake_Toml_elabToml___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabToml___closed__1_value_aux_1),((lean_object*)&l_Lake_Toml_elabToml___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 110, 132, 157, 201, 185, 149, 61)}};
static const lean_object* l_Lake_Toml_elabToml___closed__1 = (const lean_object*)&l_Lake_Toml_elabToml___closed__1_value;
static const lean_string_object l_Lake_Toml_elabToml___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ill-formed TOML syntax"};
static const lean_object* l_Lake_Toml_elabToml___closed__2 = (const lean_object*)&l_Lake_Toml_elabToml___closed__2_value;
static lean_once_cell_t l_Lake_Toml_elabToml___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_elabToml___closed__3;
static const lean_ctor_object l_Lake_Toml_elabToml___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Toml_elabToml___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabToml___closed__4_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l_Lake_Toml_elabToml___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabToml___closed__4_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__4_value),LEAN_SCALAR_PTR_LITERAL(169, 19, 11, 35, 86, 242, 57, 11)}};
static const lean_object* l_Lake_Toml_elabToml___closed__4 = (const lean_object*)&l_Lake_Toml_elabToml___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabToml(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_elabToml___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___redArg(lean_object* v_value_22_){
_start:
{
lean_inc(v_value_22_);
return v_value_22_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___redArg___boxed(lean_object* v_value_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___redArg(v_value_23_);
lean_dec(v_value_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_value_28_){
_start:
{
lean_inc(v_value_28_);
return v_value_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_value_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_value_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_value_32_);
lean_dec(v_value_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___redArg(lean_object* v_stdTable_35_){
_start:
{
lean_inc(v_stdTable_35_);
return v_stdTable_35_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___redArg___boxed(lean_object* v_stdTable_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___redArg(v_stdTable_36_);
lean_dec(v_stdTable_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_stdTable_41_){
_start:
{
lean_inc(v_stdTable_41_);
return v_stdTable_41_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_stdTable_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_stdTable_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_stdTable_45_);
lean_dec(v_stdTable_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___redArg(lean_object* v_array_48_){
_start:
{
lean_inc(v_array_48_);
return v_array_48_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___redArg___boxed(lean_object* v_array_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___redArg(v_array_49_);
lean_dec(v_array_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_array_54_){
_start:
{
lean_inc(v_array_54_);
return v_array_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_array_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_array_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_array_58_);
lean_dec(v_array_58_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___redArg(lean_object* v_dottedPrefix_61_){
_start:
{
lean_inc(v_dottedPrefix_61_);
return v_dottedPrefix_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___redArg___boxed(lean_object* v_dottedPrefix_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___redArg(v_dottedPrefix_62_);
lean_dec(v_dottedPrefix_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim(lean_object* v_motive_64_, uint8_t v_t_65_, lean_object* v_h_66_, lean_object* v_dottedPrefix_67_){
_start:
{
lean_inc(v_dottedPrefix_67_);
return v_dottedPrefix_67_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_dottedPrefix_71_){
_start:
{
uint8_t v_t_boxed_72_; lean_object* v_res_73_; 
v_t_boxed_72_ = lean_unbox(v_t_69_);
v_res_73_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_dottedPrefix_elim(v_motive_68_, v_t_boxed_72_, v_h_70_, v_dottedPrefix_71_);
lean_dec(v_dottedPrefix_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___redArg(lean_object* v_headerPrefix_74_){
_start:
{
lean_inc(v_headerPrefix_74_);
return v_headerPrefix_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___redArg___boxed(lean_object* v_headerPrefix_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___redArg(v_headerPrefix_75_);
lean_dec(v_headerPrefix_75_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim(lean_object* v_motive_77_, uint8_t v_t_78_, lean_object* v_h_79_, lean_object* v_headerPrefix_80_){
_start:
{
lean_inc(v_headerPrefix_80_);
return v_headerPrefix_80_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim___boxed(lean_object* v_motive_81_, lean_object* v_t_82_, lean_object* v_h_83_, lean_object* v_headerPrefix_84_){
_start:
{
uint8_t v_t_boxed_85_; lean_object* v_res_86_; 
v_t_boxed_85_ = lean_unbox(v_t_82_);
v_res_86_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_headerPrefix_elim(v_motive_81_, v_t_boxed_85_, v_h_83_, v_headerPrefix_84_);
lean_dec(v_headerPrefix_84_);
return v_res_86_;
}
}
static uint8_t _init_l_Lake_Toml_instInhabitedKeyTy_default(void){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = 0;
return v___x_87_;
}
}
static uint8_t _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedKeyTy(void){
_start:
{
uint8_t v___x_88_; 
v___x_88_ = 0;
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(uint8_t v_ty_94_){
_start:
{
switch(v_ty_94_)
{
case 0:
{
lean_object* v___x_95_; 
v___x_95_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__0));
return v___x_95_;
}
case 1:
{
lean_object* v___x_96_; 
v___x_96_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__1));
return v___x_96_;
}
case 2:
{
lean_object* v___x_97_; 
v___x_97_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__2));
return v___x_97_;
}
case 3:
{
lean_object* v___x_98_; 
v___x_98_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__3));
return v___x_98_;
}
case 4:
{
lean_object* v___x_99_; 
v___x_99_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___closed__4));
return v___x_99_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString___boxed(lean_object* v_ty_100_){
_start:
{
uint8_t v_ty_boxed_101_; lean_object* v_res_102_; 
v_ty_boxed_101_ = lean_unbox(v_ty_100_);
v_res_102_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v_ty_boxed_101_);
return v_res_102_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_isValidPrefix(uint8_t v_ty_105_){
_start:
{
switch(v_ty_105_)
{
case 1:
{
uint8_t v___x_106_; 
v___x_106_ = 1;
return v___x_106_;
}
case 4:
{
uint8_t v___x_107_; 
v___x_107_ = 1;
return v___x_107_;
}
case 3:
{
uint8_t v___x_108_; 
v___x_108_ = 1;
return v___x_108_;
}
default: 
{
uint8_t v___x_109_; 
v___x_109_ = 0;
return v___x_109_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_isValidPrefix___boxed(lean_object* v_ty_110_){
_start:
{
uint8_t v_ty_boxed_111_; uint8_t v_res_112_; lean_object* v_r_113_; 
v_ty_boxed_111_ = lean_unbox(v_ty_110_);
v_res_112_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_isValidPrefix(v_ty_boxed_111_);
v_r_113_ = lean_box(v_res_112_);
return v_r_113_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_122_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_123_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__0);
v___x_124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
return v___x_124_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_125_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1);
v___x_126_ = lean_unsigned_to_nat(0u);
v___x_127_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_127_, 0, v___x_126_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
lean_ctor_set(v___x_127_, 2, v___x_126_);
lean_ctor_set(v___x_127_, 3, v___x_126_);
lean_ctor_set(v___x_127_, 4, v___x_125_);
lean_ctor_set(v___x_127_, 5, v___x_125_);
lean_ctor_set(v___x_127_, 6, v___x_125_);
lean_ctor_set(v___x_127_, 7, v___x_125_);
lean_ctor_set(v___x_127_, 8, v___x_125_);
lean_ctor_set(v___x_127_, 9, v___x_125_);
lean_ctor_set(v___x_127_, 10, v___x_125_);
return v___x_127_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = lean_unsigned_to_nat(32u);
v___x_129_ = lean_mk_empty_array_with_capacity(v___x_128_);
v___x_130_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
return v___x_130_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_131_ = ((size_t)5ULL);
v___x_132_ = lean_unsigned_to_nat(0u);
v___x_133_ = lean_unsigned_to_nat(32u);
v___x_134_ = lean_mk_empty_array_with_capacity(v___x_133_);
v___x_135_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__3);
v___x_136_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v___x_134_);
lean_ctor_set(v___x_136_, 2, v___x_132_);
lean_ctor_set(v___x_136_, 3, v___x_132_);
lean_ctor_set_usize(v___x_136_, 4, v___x_131_);
return v___x_136_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_137_ = lean_box(1);
v___x_138_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__4);
v___x_139_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__1);
v___x_140_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_140_, 0, v___x_139_);
lean_ctor_set(v___x_140_, 1, v___x_138_);
lean_ctor_set(v___x_140_, 2, v___x_137_);
return v___x_140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(lean_object* v_msgData_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
lean_object* v___x_145_; lean_object* v_toCold_146_; lean_object* v_env_147_; lean_object* v_options_148_; uint8_t v___x_149_; lean_object* v_env_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v_tag_155_; 
v___x_145_ = lean_st_ref_get(v___y_143_);
v_toCold_146_ = lean_ctor_get(v___y_142_, 0);
v_env_147_ = lean_ctor_get(v___x_145_, 0);
lean_inc_ref(v_env_147_);
lean_dec(v___x_145_);
v_options_148_ = lean_ctor_get(v_toCold_146_, 2);
v___x_149_ = 0;
v_env_150_ = l_Lean_Environment_setRecordingDeps(v_env_147_, v___x_149_);
v___x_151_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__2);
v___x_152_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_148_);
v___x_153_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_153_, 0, v_env_150_);
lean_ctor_set(v___x_153_, 1, v___x_151_);
lean_ctor_set(v___x_153_, 2, v___x_152_);
lean_ctor_set(v___x_153_, 3, v_options_148_);
v___x_154_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v_msgData_141_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v___x_154_, v_tag_155_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(v_msgData_156_, v___y_157_, v___y_158_);
v_res_160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_160_, 0, _res.v0);
}
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
return v_res_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_){
_start:
{
lean_object* v_ref_165_; lean_object* v___y_166_; uint8_t v___y_167_; lean_object* v___x_168_; uint8_t v_tag_169_; 
v_ref_165_ = lean_ctor_get(v___y_162_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(v_msg_161_, v___y_162_, v___y_163_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
lean_inc(v_ref_165_);
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v_ref_165_);
lean_ctor_set(v___x_168_, 1, v___y_166_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg___boxed(lean_object* v_msg_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(v_msg_170_, v___y_171_, v___y_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(lean_object* v_ref_175_, lean_object* v_msg_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
lean_object* v_toCold_181_; lean_object* v_currRecDepth_182_; lean_object* v_ref_183_; uint16_t v_optionFlags_184_; uint8_t v_suppressElabErrors_185_; uint8_t v_checkDeprecated_186_; uint8_t v_isRecordingDeps_187_; lean_object* v_ref_188_; lean_object* v___x_189_; lean_object* v___y_190_; uint8_t v___y_191_; 
v_toCold_181_ = lean_ctor_get(v___y_178_, 0);
v_currRecDepth_182_ = lean_ctor_get(v___y_178_, 1);
v_ref_183_ = lean_ctor_get(v___y_178_, 2);
v_optionFlags_184_ = lean_ctor_get_uint16(v___y_178_, sizeof(void*)*3);
v_suppressElabErrors_185_ = lean_ctor_get_uint8(v___y_178_, sizeof(void*)*3 + 2);
v_checkDeprecated_186_ = lean_ctor_get_uint8(v___y_178_, sizeof(void*)*3 + 3);
v_isRecordingDeps_187_ = lean_ctor_get_uint8(v___y_178_, sizeof(void*)*3 + 4);
v_ref_188_ = l_Lean_replaceRef(v_ref_175_, v_ref_183_);
lean_inc(v_currRecDepth_182_);
lean_inc_ref(v_toCold_181_);
v___x_189_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_189_, 0, v_toCold_181_);
lean_ctor_set(v___x_189_, 1, v_currRecDepth_182_);
lean_ctor_set(v___x_189_, 2, v_ref_188_);
lean_ctor_set_uint16(v___x_189_, sizeof(void*)*3, v_optionFlags_184_);
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*3 + 2, v_suppressElabErrors_185_);
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*3 + 3, v_checkDeprecated_186_);
lean_ctor_set_uint8(v___x_189_, sizeof(void*)*3 + 4, v_isRecordingDeps_187_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(v_msg_176_, v___x_189_, v___y_179_);
v___y_190_ = _res.v0;
v___y_191_ = _res.v1;
}
lean_dec_ref_known(v___x_189_, 3);
struct lean_results_1 _res = {v___y_190_, v___y_191_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg___boxed(lean_object* v_ref_192_, lean_object* v_msg_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
lean_object* v_res_198_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_ref_192_, v_msg_193_, v___y_194_, v___y_195_, v___y_196_);
v_res_198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_198_, 0, _res.v0);
}
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v_ref_192_);
return v_res_198_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__0));
v___x_201_ = l_Lean_stringToMessageData(v___x_200_);
return v___x_201_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__2));
v___x_204_ = l_Lean_stringToMessageData(v___x_203_);
return v___x_204_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5(void){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__4));
v___x_207_ = l_Lean_stringToMessageData(v___x_206_);
return v___x_207_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1(lean_object* v_as_208_, size_t v_i_209_, size_t v_stop_210_, lean_object* v_b_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_){
_start:
{
lean_object* v_fst_217_; lean_object* v_snd_218_; uint8_t v___x_223_; 
v___x_223_ = lean_usize_dec_eq(v_i_209_, v_stop_210_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; lean_object* v___y_225_; uint8_t v___y_226_; 
v___x_224_ = lean_array_uget_borrowed(v_as_208_, v_i_209_);
lean_inc(v___x_224_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v___x_224_, v___y_213_, v___y_214_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
lean_object* v_keyTys_227_; lean_object* v_arrKeyTys_228_; lean_object* v_arrParents_229_; lean_object* v_currArrKey_230_; lean_object* v_currKey_231_; lean_object* v_items_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v_keyTys_227_ = lean_ctor_get(v___y_212_, 0);
v_arrKeyTys_228_ = lean_ctor_get(v___y_212_, 1);
v_arrParents_229_ = lean_ctor_get(v___y_212_, 2);
v_currArrKey_230_ = lean_ctor_get(v___y_212_, 3);
v_currKey_231_ = lean_ctor_get(v___y_212_, 4);
v_items_232_ = lean_ctor_get(v___y_212_, 5);
v___x_233_ = l_Lean_Name_str___override(v_b_211_, v___y_225_);
v___x_234_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_keyTys_227_, v___x_233_);
if (lean_obj_tag(v___x_234_) == 1)
{
lean_object* v_val_235_; lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_258_; 
v_val_235_ = lean_ctor_get(v___x_234_, 0);
v_isSharedCheck_258_ = !lean_is_exclusive(v___x_234_);
if (v_isSharedCheck_258_ == 0)
{
v___x_237_ = v___x_234_;
v_isShared_238_ = v_isSharedCheck_258_;
goto v_resetjp_236_;
}
else
{
lean_inc(v_val_235_);
lean_dec(v___x_234_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_258_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
uint8_t v___x_239_; 
v___x_239_ = lean_unbox(v_val_235_);
if (v___x_239_ == 3)
{
lean_del_object(v___x_237_);
lean_dec(v_val_235_);
v_fst_217_ = v___x_233_;
v_snd_218_ = v___y_212_;
goto v___jp_216_;
}
else
{
lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_240_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1);
v___x_241_ = lean_unbox(v_val_235_);
lean_dec(v_val_235_);
v___x_242_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v___x_241_);
if (v_isShared_238_ == 0)
{
lean_ctor_set_tag(v___x_237_, 3);
lean_ctor_set(v___x_237_, 0, v___x_242_);
v___x_244_ = v___x_237_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v___x_242_);
v___x_244_ = v_reuseFailAlloc_257_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___y_253_; uint8_t v___y_254_; 
v___x_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_245_, 0, v___x_244_);
v___x_246_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_240_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3);
v___x_248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_246_);
lean_ctor_set(v___x_248_, 1, v___x_247_);
lean_inc(v___x_233_);
v___x_249_ = l_Lean_MessageData_ofName(v___x_233_);
v___x_250_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_250_, 0, v___x_248_);
lean_ctor_set(v___x_250_, 1, v___x_249_);
v___x_251_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_250_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_224_, v___x_252_, v___y_212_, v___y_213_, v___y_214_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
lean_dec_ref(v___y_212_);
if (v___y_254_ == 0)
{
lean_object* v_snd_255_; 
v_snd_255_ = lean_ctor_get(v___y_253_, 1);
lean_inc(v_snd_255_);
lean_dec(v___y_253_);
v_fst_217_ = v___x_233_;
v_snd_218_ = v_snd_255_;
goto v___jp_216_;
}
else
{
uint8_t v_tag_256_; 
lean_dec(v___x_233_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_256_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_268_; 
lean_inc_ref(v_items_232_);
lean_inc(v_currKey_231_);
lean_inc(v_currArrKey_230_);
lean_inc(v_arrParents_229_);
lean_inc(v_arrKeyTys_228_);
lean_inc(v_keyTys_227_);
lean_dec(v___x_234_);
v_isSharedCheck_268_ = !lean_is_exclusive(v___y_212_);
if (v_isSharedCheck_268_ == 0)
{
lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; 
v_unused_269_ = lean_ctor_get(v___y_212_, 5);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v___y_212_, 4);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v___y_212_, 3);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v___y_212_, 2);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v___y_212_, 1);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v___y_212_, 0);
lean_dec(v_unused_274_);
v___x_260_ = v___y_212_;
v_isShared_261_ = v_isSharedCheck_268_;
goto v_resetjp_259_;
}
else
{
lean_dec(v___y_212_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_268_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
uint8_t v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_266_; 
v___x_262_ = 3;
v___x_263_ = lean_box(v___x_262_);
lean_inc(v___x_233_);
v___x_264_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_233_, v___x_263_, v_keyTys_227_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 0, v___x_264_);
v___x_266_ = v___x_260_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_264_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_arrKeyTys_228_);
lean_ctor_set(v_reuseFailAlloc_267_, 2, v_arrParents_229_);
lean_ctor_set(v_reuseFailAlloc_267_, 3, v_currArrKey_230_);
lean_ctor_set(v_reuseFailAlloc_267_, 4, v_currKey_231_);
lean_ctor_set(v_reuseFailAlloc_267_, 5, v_items_232_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
v_fst_217_ = v___x_233_;
v_snd_218_ = v___x_266_;
goto v___jp_216_;
}
}
}
}
else
{
uint8_t v_tag_275_; 
lean_dec_ref(v___y_212_);
lean_dec(v_b_211_);
v_tag_275_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_275_};
return _res;
}
}
else
{
lean_object* v___x_276_; uint8_t v_tag_277_; 
v___x_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_276_, 0, v_b_211_);
lean_ctor_set(v___x_276_, 1, v___y_212_);
v_tag_277_ = 0;
struct lean_results_1 _res = {v___x_276_, v_tag_277_};
return _res;
}
v___jp_216_:
{
size_t v___x_219_; size_t v___x_220_; 
v___x_219_ = ((size_t)1ULL);
v___x_220_ = lean_usize_add(v_i_209_, v___x_219_);
v_i_209_ = v___x_220_;
v_b_211_ = v_fst_217_;
v___y_212_ = v_snd_218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___boxed(lean_object* v_as_278_, lean_object* v_i_279_, lean_object* v_stop_280_, lean_object* v_b_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
size_t v_i_boxed_286_; size_t v_stop_boxed_287_; lean_object* v_res_288_; 
v_i_boxed_286_ = lean_unbox_usize(v_i_279_);
lean_dec(v_i_279_);
v_stop_boxed_287_ = lean_unbox_usize(v_stop_280_);
lean_dec(v_stop_280_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1(v_as_278_, v_i_boxed_286_, v_stop_boxed_287_, v_b_281_, v___y_282_, v___y_283_, v___y_284_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
lean_dec_ref(v_as_278_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys(lean_object* v_ks_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
lean_object* v_currKey_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v_currKey_294_ = lean_ctor_get(v_a_290_, 4);
lean_inc(v_currKey_294_);
v___x_295_ = lean_unsigned_to_nat(0u);
v___x_296_ = lean_array_get_size(v_ks_289_);
v___x_297_ = lean_nat_dec_lt(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; uint8_t v_tag_299_; 
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v_currKey_294_);
lean_ctor_set(v___x_298_, 1, v_a_290_);
v_tag_299_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_299_};
return _res;
}
else
{
size_t v___x_300_; size_t v___x_301_; 
v___x_300_ = ((size_t)0ULL);
v___x_301_ = lean_usize_of_nat(v___x_296_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1(v_ks_289_, v___x_300_, v___x_301_, v_currKey_294_, v_a_290_, v_a_291_, v_a_292_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys___boxed(lean_object* v_ks_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys(v_ks_304_, v_a_305_, v_a_306_, v_a_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec_ref(v_ks_304_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0(lean_object* v_00_u03b1_310_, lean_object* v_ref_311_, lean_object* v_msg_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_ref_311_, v_msg_312_, v___y_313_, v___y_314_, v___y_315_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___boxed(lean_object* v_00_u03b1_319_, lean_object* v_ref_320_, lean_object* v_msg_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0(v_00_u03b1_319_, v_ref_320_, v_msg_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v_ref_320_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0(lean_object* v_00_u03b1_327_, lean_object* v_msg_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(v_msg_328_, v___y_330_, v___y_331_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___boxed(lean_object* v_00_u03b1_335_, lean_object* v_msg_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0(v_00_u03b1_335_, v_msg_336_, v___y_337_, v___y_338_, v___y_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
lean_dec_ref(v___y_337_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(uint8_t v___x_342_, lean_object* v_as_343_, size_t v_i_344_, size_t v_stop_345_, lean_object* v_b_346_){
_start:
{
lean_object* v___y_348_; uint8_t v___x_352_; 
v___x_352_ = lean_usize_dec_eq(v_i_344_, v_stop_345_);
if (v___x_352_ == 0)
{
lean_object* v_fst_353_; uint8_t v___x_354_; 
v_fst_353_ = lean_ctor_get(v_b_346_, 0);
v___x_354_ = lean_unbox(v_fst_353_);
if (v___x_354_ == 0)
{
lean_object* v_snd_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_363_; 
v_snd_355_ = lean_ctor_get(v_b_346_, 1);
v_isSharedCheck_363_ = !lean_is_exclusive(v_b_346_);
if (v_isSharedCheck_363_ == 0)
{
lean_object* v_unused_364_; 
v_unused_364_ = lean_ctor_get(v_b_346_, 0);
lean_dec(v_unused_364_);
v___x_357_ = v_b_346_;
v_isShared_358_ = v_isSharedCheck_363_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_snd_355_);
lean_dec(v_b_346_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_363_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_359_ = lean_box(v___x_342_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 0, v___x_359_);
v___x_361_ = v___x_357_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_snd_355_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
v___y_348_ = v___x_361_;
goto v___jp_347_;
}
}
}
else
{
lean_object* v_snd_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_375_; 
v_snd_365_ = lean_ctor_get(v_b_346_, 1);
v_isSharedCheck_375_ = !lean_is_exclusive(v_b_346_);
if (v_isSharedCheck_375_ == 0)
{
lean_object* v_unused_376_; 
v_unused_376_ = lean_ctor_get(v_b_346_, 0);
lean_dec(v_unused_376_);
v___x_367_ = v_b_346_;
v_isShared_368_ = v_isSharedCheck_375_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_snd_365_);
lean_dec(v_b_346_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_375_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_373_; 
v___x_369_ = lean_array_uget_borrowed(v_as_343_, v_i_344_);
lean_inc(v___x_369_);
v___x_370_ = lean_array_push(v_snd_365_, v___x_369_);
v___x_371_ = lean_box(v___x_352_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 1, v___x_370_);
lean_ctor_set(v___x_367_, 0, v___x_371_);
v___x_373_ = v___x_367_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___x_371_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v___x_370_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
v___y_348_ = v___x_373_;
goto v___jp_347_;
}
}
}
}
else
{
return v_b_346_;
}
v___jp_347_:
{
size_t v___x_349_; size_t v___x_350_; 
v___x_349_ = ((size_t)1ULL);
v___x_350_ = lean_usize_add(v_i_344_, v___x_349_);
v_i_344_ = v___x_350_;
v_b_346_ = v___y_348_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1___boxed(lean_object* v___x_377_, lean_object* v_as_378_, lean_object* v_i_379_, lean_object* v_stop_380_, lean_object* v_b_381_){
_start:
{
uint8_t v___x_2515__boxed_382_; size_t v_i_boxed_383_; size_t v_stop_boxed_384_; lean_object* v_res_385_; 
v___x_2515__boxed_382_ = lean_unbox(v___x_377_);
v_i_boxed_383_ = lean_unbox_usize(v_i_379_);
lean_dec(v_i_379_);
v_stop_boxed_384_ = lean_unbox_usize(v_stop_380_);
lean_dec(v_stop_380_);
v_res_385_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(v___x_2515__boxed_382_, v_as_378_, v_i_boxed_383_, v_stop_boxed_384_, v_b_381_);
lean_dec_ref(v_as_378_);
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(size_t v_sz_393_, size_t v_i_394_, lean_object* v_bs_395_){
_start:
{
uint8_t v___x_396_; 
v___x_396_ = lean_usize_dec_lt(v_i_394_, v_sz_393_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; 
v___x_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_397_, 0, v_bs_395_);
return v___x_397_;
}
else
{
lean_object* v_v_398_; lean_object* v___x_399_; uint8_t v___x_400_; 
v_v_398_ = lean_array_uget(v_bs_395_, v_i_394_);
v___x_399_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___closed__3));
lean_inc(v_v_398_);
v___x_400_ = l_Lean_Syntax_isOfKind(v_v_398_, v___x_399_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; 
lean_dec(v_v_398_);
lean_dec_ref(v_bs_395_);
v___x_401_ = lean_box(0);
return v___x_401_;
}
else
{
lean_object* v___x_402_; lean_object* v_bs_x27_403_; size_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; 
v___x_402_ = lean_unsigned_to_nat(0u);
v_bs_x27_403_ = lean_array_uset(v_bs_395_, v_i_394_, v___x_402_);
v___x_404_ = ((size_t)1ULL);
v___x_405_ = lean_usize_add(v_i_394_, v___x_404_);
v___x_406_ = lean_array_uset(v_bs_x27_403_, v_i_394_, v_v_398_);
v_i_394_ = v___x_405_;
v_bs_395_ = v___x_406_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0___boxed(lean_object* v_sz_408_, lean_object* v_i_409_, lean_object* v_bs_410_){
_start:
{
size_t v_sz_boxed_411_; size_t v_i_boxed_412_; lean_object* v_res_413_; 
v_sz_boxed_411_ = lean_unbox_usize(v_sz_408_);
lean_dec(v_sz_408_);
v_i_boxed_412_ = lean_unbox_usize(v_i_409_);
lean_dec(v_i_409_);
v_res_413_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(v_sz_boxed_411_, v_i_boxed_412_, v_bs_410_);
return v_res_413_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_420_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__2));
v___x_421_ = l_Lean_stringToMessageData(v___x_420_);
return v___x_421_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__6));
v___x_429_ = l_Lean_stringToMessageData(v___x_428_);
return v___x_429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval(lean_object* v_kv_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_){
_start:
{
lean_object* v___x_437_; uint8_t v___x_438_; 
v___x_437_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1));
lean_inc(v_kv_432_);
v___x_438_ = l_Lean_Syntax_isOfKind(v_kv_432_, v___x_437_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___x_439_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_kv_432_, v___x_439_, v_a_433_, v_a_434_, v_a_435_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
lean_dec_ref(v_a_433_);
lean_dec(v_kv_432_);
struct lean_results_1 _res = {v___y_440_, v___y_441_};
return _res;
}
else
{
lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; 
v___x_442_ = lean_unsigned_to_nat(0u);
v___x_443_ = l_Lean_Syntax_getArg(v_kv_432_, v___x_442_);
v___x_444_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5));
lean_inc(v___x_443_);
v___x_445_ = l_Lean_Syntax_isOfKind(v___x_443_, v___x_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___y_447_; uint8_t v___y_448_; 
lean_dec(v_kv_432_);
v___x_446_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_443_, v___x_446_, v_a_433_, v_a_434_, v_a_435_);
v___y_447_ = _res.v0;
v___y_448_ = _res.v1;
}
lean_dec_ref(v_a_433_);
lean_dec(v___x_443_);
struct lean_results_1 _res = {v___y_447_, v___y_448_};
return _res;
}
else
{
lean_object* v___x_449_; lean_object* v_v_450_; lean_object* v___y_452_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_449_ = lean_unsigned_to_nat(2u);
v_v_450_ = l_Lean_Syntax_getArg(v_kv_432_, v___x_449_);
lean_dec(v_kv_432_);
v___x_539_ = l_Lean_Syntax_getArg(v___x_443_, v___x_442_);
v___x_540_ = l_Lean_Syntax_getArgs(v___x_539_);
lean_dec(v___x_539_);
v___x_541_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8));
v___x_542_ = lean_array_get_size(v___x_540_);
v___x_543_ = lean_nat_dec_lt(v___x_442_, v___x_542_);
if (v___x_543_ == 0)
{
lean_dec_ref(v___x_540_);
v___y_452_ = v___x_541_;
goto v___jp_451_;
}
else
{
lean_object* v___x_544_; lean_object* v___x_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v___x_548_; lean_object* v_snd_549_; 
v___x_544_ = lean_box(v___x_543_);
v___x_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
lean_ctor_set(v___x_545_, 1, v___x_541_);
v___x_546_ = ((size_t)0ULL);
v___x_547_ = lean_usize_of_nat(v___x_542_);
v___x_548_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(v___x_445_, v___x_540_, v___x_546_, v___x_547_, v___x_545_);
lean_dec_ref(v___x_540_);
v_snd_549_ = lean_ctor_get(v___x_548_, 1);
lean_inc(v_snd_549_);
lean_dec_ref(v___x_548_);
v___y_452_ = v_snd_549_;
goto v___jp_451_;
}
v___jp_451_:
{
size_t v_sz_453_; size_t v___x_454_; lean_object* v___x_455_; 
v_sz_453_ = lean_array_size(v___y_452_);
v___x_454_ = ((size_t)0ULL);
v___x_455_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(v_sz_453_, v___x_454_, v___y_452_);
if (!lean_is_scalar(v___x_455_))
{
lean_object* v_val_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_538_; 
v_val_459_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_538_ == 0)
{
v___x_461_ = v___x_455_;
v_isShared_462_ = v_isSharedCheck_538_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_val_459_);
lean_dec(v___x_455_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_538_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v_tailKeyStx_467_; lean_object* v___x_468_; lean_object* v___y_469_; uint8_t v___y_470_; 
v___x_463_ = lean_box(0);
v___x_464_ = lean_array_get_size(v_val_459_);
v___x_465_ = lean_unsigned_to_nat(1u);
v___x_466_ = lean_nat_sub(v___x_464_, v___x_465_);
v_tailKeyStx_467_ = lean_array_get(v___x_463_, v_val_459_, v___x_466_);
lean_dec(v___x_466_);
v___x_468_ = lean_array_pop(v_val_459_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys(v___x_468_, v_a_433_, v_a_434_, v_a_435_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
lean_dec_ref(v___x_468_);
if (v___y_470_ == 0)
{
lean_object* v_fst_471_; lean_object* v_snd_472_; lean_object* v___x_474_; uint8_t v_isShared_475_; uint8_t v_isSharedCheck_536_; 
v_fst_471_ = lean_ctor_get(v___y_469_, 0);
v_snd_472_ = lean_ctor_get(v___y_469_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v___y_469_);
if (v_isSharedCheck_536_ == 0)
{
v___x_474_ = v___y_469_;
v_isShared_475_ = v_isSharedCheck_536_;
goto v_resetjp_473_;
}
else
{
lean_inc(v_snd_472_);
lean_inc(v_fst_471_);
lean_dec(v___y_469_);
v___x_474_ = lean_box(0);
v_isShared_475_ = v_isSharedCheck_536_;
goto v_resetjp_473_;
}
v_resetjp_473_:
{
lean_object* v___y_476_; uint8_t v___y_477_; 
lean_inc(v_tailKeyStx_467_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v_tailKeyStx_467_, v_a_434_, v_a_435_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v_keyTys_478_; lean_object* v_arrKeyTys_479_; lean_object* v_arrParents_480_; lean_object* v_currArrKey_481_; lean_object* v_currKey_482_; lean_object* v_items_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v_keyTys_478_ = lean_ctor_get(v_snd_472_, 0);
v_arrKeyTys_479_ = lean_ctor_get(v_snd_472_, 1);
v_arrParents_480_ = lean_ctor_get(v_snd_472_, 2);
v_currArrKey_481_ = lean_ctor_get(v_snd_472_, 3);
v_currKey_482_ = lean_ctor_get(v_snd_472_, 4);
v_items_483_ = lean_ctor_get(v_snd_472_, 5);
v___x_484_ = l_Lean_Name_str___override(v_fst_471_, v___y_476_);
v___x_485_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_keyTys_478_, v___x_484_);
if (lean_obj_tag(v___x_485_) == 1)
{
lean_object* v_val_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_508_; 
lean_del_object(v___x_474_);
lean_dec(v_v_450_);
lean_dec(v___x_443_);
v_val_486_ = lean_ctor_get(v___x_485_, 0);
v_isSharedCheck_508_ = !lean_is_exclusive(v___x_485_);
if (v_isSharedCheck_508_ == 0)
{
v___x_488_ = v___x_485_;
v_isShared_489_ = v_isSharedCheck_508_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_val_486_);
lean_dec(v___x_485_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_508_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v___x_490_; uint8_t v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_490_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1);
v___x_491_ = lean_unbox(v_val_486_);
lean_dec(v_val_486_);
v___x_492_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v___x_491_);
if (v_isShared_489_ == 0)
{
lean_ctor_set_tag(v___x_488_, 3);
lean_ctor_set(v___x_488_, 0, v___x_492_);
v___x_494_ = v___x_488_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v___x_492_);
v___x_494_ = v_reuseFailAlloc_507_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_496_; 
if (v_isShared_462_ == 0)
{
lean_ctor_set_tag(v___x_461_, 0);
lean_ctor_set(v___x_461_, 0, v___x_494_);
v___x_496_ = v___x_461_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v___x_494_);
v___x_496_ = v_reuseFailAlloc_506_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; 
v___x_497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_490_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
v___x_498_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3);
v___x_499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_497_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = l_Lean_MessageData_ofName(v___x_484_);
v___x_501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_499_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
v___x_502_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_tailKeyStx_467_, v___x_503_, v_snd_472_, v_a_434_, v_a_435_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
lean_dec(v_snd_472_);
lean_dec(v_tailKeyStx_467_);
struct lean_results_1 _res = {v___y_504_, v___y_505_};
return _res;
}
}
}
}
else
{
lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_528_; 
lean_inc_ref(v_items_483_);
lean_inc(v_currKey_482_);
lean_inc(v_currArrKey_481_);
lean_inc(v_arrParents_480_);
lean_inc(v_arrKeyTys_479_);
lean_inc(v_keyTys_478_);
lean_dec(v___x_485_);
lean_dec(v_tailKeyStx_467_);
lean_del_object(v___x_461_);
v_isSharedCheck_528_ = !lean_is_exclusive(v_snd_472_);
if (v_isSharedCheck_528_ == 0)
{
lean_object* v_unused_529_; lean_object* v_unused_530_; lean_object* v_unused_531_; lean_object* v_unused_532_; lean_object* v_unused_533_; lean_object* v_unused_534_; 
v_unused_529_ = lean_ctor_get(v_snd_472_, 5);
lean_dec(v_unused_529_);
v_unused_530_ = lean_ctor_get(v_snd_472_, 4);
lean_dec(v_unused_530_);
v_unused_531_ = lean_ctor_get(v_snd_472_, 3);
lean_dec(v_unused_531_);
v_unused_532_ = lean_ctor_get(v_snd_472_, 2);
lean_dec(v_unused_532_);
v_unused_533_ = lean_ctor_get(v_snd_472_, 1);
lean_dec(v_unused_533_);
v_unused_534_ = lean_ctor_get(v_snd_472_, 0);
lean_dec(v_unused_534_);
v___x_510_ = v_snd_472_;
v_isShared_511_ = v_isSharedCheck_528_;
goto v_resetjp_509_;
}
else
{
lean_dec(v_snd_472_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_528_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___y_512_; uint8_t v___y_513_; 
{
struct lean_results_1 _res = l_Lake_Toml_elabVal(v_v_450_, v_a_434_, v_a_435_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___x_514_; uint8_t v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_521_; 
v___x_514_ = lean_box(0);
v___x_515_ = 0;
v___x_516_ = lean_box(v___x_515_);
lean_inc(v___x_484_);
v___x_517_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_484_, v___x_516_, v_keyTys_478_);
v___x_518_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_518_, 0, v___x_443_);
lean_ctor_set(v___x_518_, 1, v___x_484_);
lean_ctor_set(v___x_518_, 2, v___y_512_);
v___x_519_ = lean_array_push(v_items_483_, v___x_518_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 5, v___x_519_);
lean_ctor_set(v___x_510_, 0, v___x_517_);
v___x_521_ = v___x_510_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v___x_517_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_arrKeyTys_479_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_arrParents_480_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_currArrKey_481_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v_currKey_482_);
lean_ctor_set(v_reuseFailAlloc_526_, 5, v___x_519_);
v___x_521_ = v_reuseFailAlloc_526_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
lean_object* v___x_523_; 
if (v_isShared_475_ == 0)
{
lean_ctor_set(v___x_474_, 1, v___x_521_);
lean_ctor_set(v___x_474_, 0, v___x_514_);
v___x_523_ = v___x_474_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v___x_521_);
v___x_523_ = v_reuseFailAlloc_525_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
uint8_t v_tag_524_; 
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
}
}
else
{
uint8_t v_tag_527_; 
lean_del_object(v___x_510_);
lean_dec(v___x_484_);
lean_dec_ref(v_items_483_);
lean_dec(v_currKey_482_);
lean_dec(v_currArrKey_481_);
lean_dec(v_arrParents_480_);
lean_dec(v_arrKeyTys_479_);
lean_dec(v_keyTys_478_);
lean_del_object(v___x_474_);
lean_dec(v___x_443_);
v_tag_527_ = 1;
struct lean_results_1 _res = {v___y_512_, v_tag_527_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_535_; 
lean_del_object(v___x_474_);
lean_dec(v_snd_472_);
lean_dec(v_fst_471_);
lean_dec(v_tailKeyStx_467_);
lean_del_object(v___x_461_);
lean_dec(v_v_450_);
lean_dec(v___x_443_);
v_tag_535_ = 1;
struct lean_results_1 _res = {v___y_476_, v_tag_535_};
return _res;
}
}
}
else
{
uint8_t v_tag_537_; 
lean_dec(v_tailKeyStx_467_);
lean_del_object(v___x_461_);
lean_dec(v_v_450_);
lean_dec(v___x_443_);
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_469_, v_tag_537_};
return _res;
}
}
}
else
{
lean_object* v___x_456_; lean_object* v___y_457_; uint8_t v___y_458_; 
lean_dec(v_v_450_);
v___x_456_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_443_, v___x_456_, v_a_433_, v_a_434_, v_a_435_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
lean_dec_ref(v_a_433_);
lean_dec(v___x_443_);
struct lean_results_1 _res = {v___y_457_, v___y_458_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___boxed(lean_object* v_kv_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_res_555_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval(v_kv_550_, v_a_551_, v_a_552_, v_a_553_);
v_res_555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_555_, 0, _res.v0);
}
lean_dec(v_a_553_);
lean_dec_ref(v_a_552_);
return v_res_555_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1(void){
_start:
{
lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__0));
v___x_558_ = l_Lean_stringToMessageData(v___x_557_);
return v___x_558_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0(lean_object* v_as_559_, size_t v_i_560_, size_t v_stop_561_, lean_object* v_b_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
lean_object* v_fst_568_; lean_object* v_snd_569_; uint8_t v___x_574_; 
v___x_574_ = lean_usize_dec_eq(v_i_560_, v_stop_561_);
if (v___x_574_ == 0)
{
lean_object* v___x_575_; lean_object* v___y_576_; uint8_t v___y_577_; 
v___x_575_ = lean_array_uget_borrowed(v_as_559_, v_i_560_);
lean_inc(v___x_575_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v___x_575_, v___y_564_, v___y_565_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
lean_object* v_keyTys_578_; lean_object* v_arrKeyTys_579_; lean_object* v_arrParents_580_; lean_object* v_currArrKey_581_; lean_object* v_currKey_582_; lean_object* v_items_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v_keyTys_578_ = lean_ctor_get(v___y_563_, 0);
v_arrKeyTys_579_ = lean_ctor_get(v___y_563_, 1);
v_arrParents_580_ = lean_ctor_get(v___y_563_, 2);
v_currArrKey_581_ = lean_ctor_get(v___y_563_, 3);
v_currKey_582_ = lean_ctor_get(v___y_563_, 4);
v_items_583_ = lean_ctor_get(v___y_563_, 5);
v___x_584_ = l_Lean_Name_str___override(v_b_562_, v___y_576_);
v___x_585_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_keyTys_578_, v___x_584_);
if (lean_obj_tag(v___x_585_) == 1)
{
lean_object* v_val_586_; lean_object* v___x_588_; uint8_t v_isShared_589_; uint8_t v_isSharedCheck_633_; 
v_val_586_ = lean_ctor_get(v___x_585_, 0);
v_isSharedCheck_633_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_633_ == 0)
{
v___x_588_ = v___x_585_;
v_isShared_589_ = v_isSharedCheck_633_;
goto v_resetjp_587_;
}
else
{
lean_inc(v_val_586_);
lean_dec(v___x_585_);
v___x_588_ = lean_box(0);
v_isShared_589_ = v_isSharedCheck_633_;
goto v_resetjp_587_;
}
v_resetjp_587_:
{
uint8_t v___x_590_; 
v___x_590_ = lean_unbox(v_val_586_);
switch(v___x_590_)
{
case 2:
{
lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_608_; 
lean_inc_ref(v_items_583_);
lean_inc(v_currKey_582_);
lean_inc(v_arrParents_580_);
lean_inc(v_arrKeyTys_579_);
lean_del_object(v___x_588_);
lean_dec(v_val_586_);
v_isSharedCheck_608_ = !lean_is_exclusive(v___y_563_);
if (v_isSharedCheck_608_ == 0)
{
lean_object* v_unused_609_; lean_object* v_unused_610_; lean_object* v_unused_611_; lean_object* v_unused_612_; lean_object* v_unused_613_; lean_object* v_unused_614_; 
v_unused_609_ = lean_ctor_get(v___y_563_, 5);
lean_dec(v_unused_609_);
v_unused_610_ = lean_ctor_get(v___y_563_, 4);
lean_dec(v_unused_610_);
v_unused_611_ = lean_ctor_get(v___y_563_, 3);
lean_dec(v_unused_611_);
v_unused_612_ = lean_ctor_get(v___y_563_, 2);
lean_dec(v_unused_612_);
v_unused_613_ = lean_ctor_get(v___y_563_, 1);
lean_dec(v_unused_613_);
v_unused_614_ = lean_ctor_get(v___y_563_, 0);
lean_dec(v_unused_614_);
v___x_592_ = v___y_563_;
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
else
{
lean_dec(v___y_563_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v___x_594_; 
v___x_594_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_arrKeyTys_579_, v___x_584_);
if (lean_obj_tag(v___x_594_) == 1)
{
lean_object* v_val_595_; lean_object* v___x_597_; 
v_val_595_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_val_595_);
lean_dec_ref_known(v___x_594_, 1);
lean_inc(v___x_584_);
if (v_isShared_593_ == 0)
{
lean_ctor_set(v___x_592_, 3, v___x_584_);
lean_ctor_set(v___x_592_, 0, v_val_595_);
v___x_597_ = v___x_592_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v_val_595_);
lean_ctor_set(v_reuseFailAlloc_598_, 1, v_arrKeyTys_579_);
lean_ctor_set(v_reuseFailAlloc_598_, 2, v_arrParents_580_);
lean_ctor_set(v_reuseFailAlloc_598_, 3, v___x_584_);
lean_ctor_set(v_reuseFailAlloc_598_, 4, v_currKey_582_);
lean_ctor_set(v_reuseFailAlloc_598_, 5, v_items_583_);
v___x_597_ = v_reuseFailAlloc_598_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
v_fst_568_ = v___x_584_;
v_snd_569_ = v___x_597_;
goto v___jp_567_;
}
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___y_604_; uint8_t v___y_605_; 
lean_dec(v___x_594_);
lean_del_object(v___x_592_);
lean_dec_ref(v_items_583_);
lean_dec(v_currKey_582_);
lean_dec(v_arrParents_580_);
lean_dec(v_arrKeyTys_579_);
v___x_599_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1);
lean_inc(v___x_584_);
v___x_600_ = l_Lean_MessageData_ofName(v___x_584_);
v___x_601_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_599_);
lean_ctor_set(v___x_601_, 1, v___x_600_);
v___x_602_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_603_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_601_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(v___x_603_, v___y_564_, v___y_565_);
v___y_604_ = _res.v0;
v___y_605_ = _res.v1;
}
if (v___y_605_ == 0)
{
lean_object* v_snd_606_; 
v_snd_606_ = lean_ctor_get(v___y_604_, 1);
lean_inc(v_snd_606_);
lean_dec(v___y_604_);
v_fst_568_ = v___x_584_;
v_snd_569_ = v_snd_606_;
goto v___jp_567_;
}
else
{
uint8_t v_tag_607_; 
lean_dec(v___x_584_);
v_tag_607_ = 1;
struct lean_results_1 _res = {v___y_604_, v_tag_607_};
return _res;
}
}
}
}
case 1:
{
lean_del_object(v___x_588_);
lean_dec(v_val_586_);
v_fst_568_ = v___x_584_;
v_snd_569_ = v___y_563_;
goto v___jp_567_;
}
case 4:
{
lean_del_object(v___x_588_);
lean_dec(v_val_586_);
v_fst_568_ = v___x_584_;
v_snd_569_ = v___y_563_;
goto v___jp_567_;
}
case 3:
{
lean_del_object(v___x_588_);
lean_dec(v_val_586_);
v_fst_568_ = v___x_584_;
v_snd_569_ = v___y_563_;
goto v___jp_567_;
}
default: 
{
lean_object* v___x_615_; uint8_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_619_; 
v___x_615_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1);
v___x_616_ = lean_unbox(v_val_586_);
lean_dec(v_val_586_);
v___x_617_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v___x_616_);
if (v_isShared_589_ == 0)
{
lean_ctor_set_tag(v___x_588_, 3);
lean_ctor_set(v___x_588_, 0, v___x_617_);
v___x_619_ = v___x_588_;
goto v_reusejp_618_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v___x_617_);
v___x_619_ = v_reuseFailAlloc_632_;
goto v_reusejp_618_;
}
v_reusejp_618_:
{
lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___y_628_; uint8_t v___y_629_; 
v___x_620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_620_, 0, v___x_619_);
v___x_621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_615_);
lean_ctor_set(v___x_621_, 1, v___x_620_);
v___x_622_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3);
v___x_623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_621_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
lean_inc(v___x_584_);
v___x_624_ = l_Lean_MessageData_ofName(v___x_584_);
v___x_625_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_623_);
lean_ctor_set(v___x_625_, 1, v___x_624_);
v___x_626_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_627_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_625_);
lean_ctor_set(v___x_627_, 1, v___x_626_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_575_, v___x_627_, v___y_563_, v___y_564_, v___y_565_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
lean_dec_ref(v___y_563_);
if (v___y_629_ == 0)
{
lean_object* v_snd_630_; 
v_snd_630_ = lean_ctor_get(v___y_628_, 1);
lean_inc(v_snd_630_);
lean_dec(v___y_628_);
v_fst_568_ = v___x_584_;
v_snd_569_ = v_snd_630_;
goto v___jp_567_;
}
else
{
uint8_t v_tag_631_; 
lean_dec(v___x_584_);
v_tag_631_ = 1;
struct lean_results_1 _res = {v___y_628_, v_tag_631_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_643_; 
lean_inc_ref(v_items_583_);
lean_inc(v_currKey_582_);
lean_inc(v_currArrKey_581_);
lean_inc(v_arrParents_580_);
lean_inc(v_arrKeyTys_579_);
lean_inc(v_keyTys_578_);
lean_dec(v___x_585_);
v_isSharedCheck_643_ = !lean_is_exclusive(v___y_563_);
if (v_isSharedCheck_643_ == 0)
{
lean_object* v_unused_644_; lean_object* v_unused_645_; lean_object* v_unused_646_; lean_object* v_unused_647_; lean_object* v_unused_648_; lean_object* v_unused_649_; 
v_unused_644_ = lean_ctor_get(v___y_563_, 5);
lean_dec(v_unused_644_);
v_unused_645_ = lean_ctor_get(v___y_563_, 4);
lean_dec(v_unused_645_);
v_unused_646_ = lean_ctor_get(v___y_563_, 3);
lean_dec(v_unused_646_);
v_unused_647_ = lean_ctor_get(v___y_563_, 2);
lean_dec(v_unused_647_);
v_unused_648_ = lean_ctor_get(v___y_563_, 1);
lean_dec(v_unused_648_);
v_unused_649_ = lean_ctor_get(v___y_563_, 0);
lean_dec(v_unused_649_);
v___x_635_ = v___y_563_;
v_isShared_636_ = v_isSharedCheck_643_;
goto v_resetjp_634_;
}
else
{
lean_dec(v___y_563_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_643_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
uint8_t v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_641_; 
v___x_637_ = 4;
v___x_638_ = lean_box(v___x_637_);
lean_inc(v___x_584_);
v___x_639_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_584_, v___x_638_, v_keyTys_578_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_639_);
v___x_641_ = v___x_635_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_arrKeyTys_579_);
lean_ctor_set(v_reuseFailAlloc_642_, 2, v_arrParents_580_);
lean_ctor_set(v_reuseFailAlloc_642_, 3, v_currArrKey_581_);
lean_ctor_set(v_reuseFailAlloc_642_, 4, v_currKey_582_);
lean_ctor_set(v_reuseFailAlloc_642_, 5, v_items_583_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
v_fst_568_ = v___x_584_;
v_snd_569_ = v___x_641_;
goto v___jp_567_;
}
}
}
}
else
{
uint8_t v_tag_650_; 
lean_dec_ref(v___y_563_);
lean_dec(v_b_562_);
v_tag_650_ = 1;
struct lean_results_1 _res = {v___y_576_, v_tag_650_};
return _res;
}
}
else
{
lean_object* v___x_651_; uint8_t v_tag_652_; 
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v_b_562_);
lean_ctor_set(v___x_651_, 1, v___y_563_);
v_tag_652_ = 0;
struct lean_results_1 _res = {v___x_651_, v_tag_652_};
return _res;
}
v___jp_567_:
{
size_t v___x_570_; size_t v___x_571_; 
v___x_570_ = ((size_t)1ULL);
v___x_571_ = lean_usize_add(v_i_560_, v___x_570_);
v_i_560_ = v___x_571_;
v_b_562_ = v_fst_568_;
v___y_563_ = v_snd_569_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___boxed(lean_object* v_as_653_, lean_object* v_i_654_, lean_object* v_stop_655_, lean_object* v_b_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
size_t v_i_boxed_661_; size_t v_stop_boxed_662_; lean_object* v_res_663_; 
v_i_boxed_661_ = lean_unbox_usize(v_i_654_);
lean_dec(v_i_654_);
v_stop_boxed_662_ = lean_unbox_usize(v_stop_655_);
lean_dec(v_stop_655_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0(v_as_653_, v_i_boxed_661_, v_stop_boxed_662_, v_b_656_, v___y_657_, v___y_658_, v___y_659_);
v_res_663_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_663_, 0, _res.v0);
}
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec_ref(v_as_653_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg(lean_object* v_t_664_, lean_object* v_k_665_){
_start:
{
if (!lean_is_scalar(v_t_664_))
{
lean_object* v_k_666_; lean_object* v_v_667_; lean_object* v_l_668_; lean_object* v_r_669_; uint8_t v___x_670_; 
v_k_666_ = lean_ctor_get(v_t_664_, 1);
v_v_667_ = lean_ctor_get(v_t_664_, 2);
v_l_668_ = lean_ctor_get(v_t_664_, 3);
v_r_669_ = lean_ctor_get(v_t_664_, 4);
v___x_670_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_665_, v_k_666_);
switch(v___x_670_)
{
case 0:
{
v_t_664_ = v_l_668_;
goto _start;
}
case 1:
{
lean_object* v___x_672_; 
lean_inc(v_v_667_);
v___x_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_672_, 0, v_v_667_);
return v___x_672_;
}
case 2:
{
v_t_664_ = v_r_669_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_674_; 
v___x_674_ = lean_box(0);
return v___x_674_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg___boxed(lean_object* v_t_675_, lean_object* v_k_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg(v_t_675_, v_k_676_);
lean_dec(v_k_676_);
lean_dec(v_t_675_);
return v_res_677_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys(lean_object* v_ks_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
lean_object* v_keyTys_683_; lean_object* v_arrKeyTys_684_; lean_object* v_arrParents_685_; lean_object* v_currArrKey_686_; lean_object* v_currKey_687_; lean_object* v_items_688_; lean_object* v___x_690_; uint8_t v_isShared_691_; uint8_t v_isSharedCheck_711_; 
v_keyTys_683_ = lean_ctor_get(v_a_679_, 0);
v_arrKeyTys_684_ = lean_ctor_get(v_a_679_, 1);
v_arrParents_685_ = lean_ctor_get(v_a_679_, 2);
v_currArrKey_686_ = lean_ctor_get(v_a_679_, 3);
v_currKey_687_ = lean_ctor_get(v_a_679_, 4);
v_items_688_ = lean_ctor_get(v_a_679_, 5);
v_isSharedCheck_711_ = !lean_is_exclusive(v_a_679_);
if (v_isSharedCheck_711_ == 0)
{
v___x_690_ = v_a_679_;
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
else
{
lean_inc(v_items_688_);
lean_inc(v_currKey_687_);
lean_inc(v_currArrKey_686_);
lean_inc(v_arrParents_685_);
lean_inc(v_arrKeyTys_684_);
lean_inc(v_keyTys_683_);
lean_dec(v_a_679_);
v___x_690_ = lean_box(0);
v_isShared_691_ = v_isSharedCheck_711_;
goto v_resetjp_689_;
}
v_resetjp_689_:
{
lean_object* v_arrKeyTys_692_; lean_object* v___x_693_; lean_object* v___y_695_; lean_object* v___x_708_; 
v_arrKeyTys_692_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_currArrKey_686_, v_keyTys_683_, v_arrKeyTys_684_);
v___x_693_ = lean_box(0);
v___x_708_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg(v_arrKeyTys_692_, v___x_693_);
if (!lean_is_scalar(v___x_708_))
{
lean_object* v_val_710_; 
v_val_710_ = lean_ctor_get(v___x_708_, 0);
lean_inc(v_val_710_);
lean_dec_ref_known(v___x_708_, 1);
v___y_695_ = v_val_710_;
goto v___jp_694_;
}
else
{
lean_object* v___x_709_; 
v___x_709_ = lean_box(1);
v___y_695_ = v___x_709_;
goto v___jp_694_;
}
v___jp_694_:
{
lean_object* v___x_697_; 
if (v_isShared_691_ == 0)
{
lean_ctor_set(v___x_690_, 3, v___x_693_);
lean_ctor_set(v___x_690_, 1, v_arrKeyTys_692_);
lean_ctor_set(v___x_690_, 0, v___y_695_);
v___x_697_ = v___x_690_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v___y_695_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_arrKeyTys_692_);
lean_ctor_set(v_reuseFailAlloc_707_, 2, v_arrParents_685_);
lean_ctor_set(v_reuseFailAlloc_707_, 3, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_707_, 4, v_currKey_687_);
lean_ctor_set(v_reuseFailAlloc_707_, 5, v_items_688_);
v___x_697_ = v_reuseFailAlloc_707_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = lean_array_get_size(v_ks_678_);
v___x_700_ = lean_nat_dec_lt(v___x_698_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; uint8_t v_tag_702_; 
v___x_701_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_693_);
lean_ctor_set(v___x_701_, 1, v___x_697_);
v_tag_702_ = 0;
struct lean_results_1 _res = {v___x_701_, v_tag_702_};
return _res;
}
else
{
size_t v___x_703_; size_t v___x_704_; 
v___x_703_ = ((size_t)0ULL);
v___x_704_ = lean_usize_of_nat(v___x_699_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0(v_ks_678_, v___x_703_, v___x_704_, v___x_693_, v___x_697_, v_a_680_, v_a_681_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys___boxed(lean_object* v_ks_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_){
_start:
{
lean_object* v_res_717_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys(v_ks_712_, v_a_713_, v_a_714_, v_a_715_);
v_res_717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_717_, 0, _res.v0);
}
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec_ref(v_ks_712_);
return v_res_717_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1(lean_object* v_00_u03b4_718_, lean_object* v_t_719_, lean_object* v_k_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___redArg(v_t_719_, v_k_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1___boxed(lean_object* v_00_u03b4_722_, lean_object* v_t_723_, lean_object* v_k_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__1(v_00_u03b4_722_, v_t_723_, v_k_724_);
lean_dec(v_k_724_);
lean_dec(v_t_723_);
return v_res_725_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0(void){
_start:
{
lean_object* v___x_726_; 
v___x_726_ = l_Lake_Toml_RBDict_empty___redArg();
return v___x_726_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__3));
v___x_734_ = l_Lean_stringToMessageData(v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable(lean_object* v_x_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v___y_741_; lean_object* v_keyTys_742_; lean_object* v_arrKeyTys_743_; lean_object* v_arrParents_744_; lean_object* v_currArrKey_745_; lean_object* v_items_746_; lean_object* v_toCold_758_; lean_object* v_currRecDepth_759_; lean_object* v_ref_760_; uint16_t v_optionFlags_761_; uint8_t v_suppressElabErrors_762_; uint8_t v_checkDeprecated_763_; uint8_t v_isRecordingDeps_764_; lean_object* v___x_765_; uint8_t v___x_766_; lean_object* v_ref_767_; lean_object* v___x_768_; 
v_toCold_758_ = lean_ctor_get(v_a_737_, 0);
v_currRecDepth_759_ = lean_ctor_get(v_a_737_, 1);
v_ref_760_ = lean_ctor_get(v_a_737_, 2);
v_optionFlags_761_ = lean_ctor_get_uint16(v_a_737_, sizeof(void*)*3);
v_suppressElabErrors_762_ = lean_ctor_get_uint8(v_a_737_, sizeof(void*)*3 + 2);
v_checkDeprecated_763_ = lean_ctor_get_uint8(v_a_737_, sizeof(void*)*3 + 3);
v_isRecordingDeps_764_ = lean_ctor_get_uint8(v_a_737_, sizeof(void*)*3 + 4);
v___x_765_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2));
lean_inc(v_x_735_);
v___x_766_ = l_Lean_Syntax_isOfKind(v_x_735_, v___x_765_);
v_ref_767_ = l_Lean_replaceRef(v_x_735_, v_ref_760_);
lean_inc(v_currRecDepth_759_);
lean_inc_ref(v_toCold_758_);
v___x_768_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_768_, 0, v_toCold_758_);
lean_ctor_set(v___x_768_, 1, v_currRecDepth_759_);
lean_ctor_set(v___x_768_, 2, v_ref_767_);
lean_ctor_set_uint16(v___x_768_, sizeof(void*)*3, v_optionFlags_761_);
lean_ctor_set_uint8(v___x_768_, sizeof(void*)*3 + 2, v_suppressElabErrors_762_);
lean_ctor_set_uint8(v___x_768_, sizeof(void*)*3 + 3, v_checkDeprecated_763_);
lean_ctor_set_uint8(v___x_768_, sizeof(void*)*3 + 4, v_isRecordingDeps_764_);
if (v___x_766_ == 0)
{
lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v___x_769_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__4);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_x_735_, v___x_769_, v_a_736_, v___x_768_, v_a_738_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
lean_dec_ref_known(v___x_768_, 3);
lean_dec_ref(v_a_736_);
lean_dec(v_x_735_);
struct lean_results_1 _res = {v___y_770_, v___y_771_};
return _res;
}
else
{
lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___y_775_; lean_object* v___x_837_; uint8_t v___x_838_; 
v___x_772_ = lean_unsigned_to_nat(1u);
v___x_773_ = l_Lean_Syntax_getArg(v_x_735_, v___x_772_);
v___x_837_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5));
lean_inc(v___x_773_);
v___x_838_ = l_Lean_Syntax_isOfKind(v___x_773_, v___x_837_);
if (v___x_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___y_840_; uint8_t v___y_841_; 
lean_dec(v_x_735_);
v___x_839_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_773_, v___x_839_, v_a_736_, v___x_768_, v_a_738_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
lean_dec_ref_known(v___x_768_, 3);
lean_dec_ref(v_a_736_);
lean_dec(v___x_773_);
struct lean_results_1 _res = {v___y_840_, v___y_841_};
return _res;
}
else
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_842_ = lean_unsigned_to_nat(0u);
v___x_843_ = l_Lean_Syntax_getArg(v___x_773_, v___x_842_);
v___x_844_ = l_Lean_Syntax_getArgs(v___x_843_);
lean_dec(v___x_843_);
v___x_845_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8));
v___x_846_ = lean_array_get_size(v___x_844_);
v___x_847_ = lean_nat_dec_lt(v___x_842_, v___x_846_);
if (v___x_847_ == 0)
{
lean_dec_ref(v___x_844_);
v___y_775_ = v___x_845_;
goto v___jp_774_;
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; size_t v___x_850_; size_t v___x_851_; lean_object* v___x_852_; lean_object* v_snd_853_; 
v___x_848_ = lean_box(v___x_847_);
v___x_849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
lean_ctor_set(v___x_849_, 1, v___x_845_);
v___x_850_ = ((size_t)0ULL);
v___x_851_ = lean_usize_of_nat(v___x_846_);
v___x_852_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(v___x_838_, v___x_844_, v___x_850_, v___x_851_, v___x_849_);
lean_dec_ref(v___x_844_);
v_snd_853_ = lean_ctor_get(v___x_852_, 1);
lean_inc(v_snd_853_);
lean_dec_ref(v___x_852_);
v___y_775_ = v_snd_853_;
goto v___jp_774_;
}
}
v___jp_774_:
{
size_t v_sz_776_; size_t v___x_777_; lean_object* v___x_778_; 
v_sz_776_ = lean_array_size(v___y_775_);
v___x_777_ = ((size_t)0ULL);
v___x_778_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(v_sz_776_, v___x_777_, v___y_775_);
if (!lean_is_scalar(v___x_778_))
{
lean_object* v_val_782_; lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_836_; 
lean_dec(v___x_773_);
v_val_782_ = lean_ctor_get(v___x_778_, 0);
v_isSharedCheck_836_ = !lean_is_exclusive(v___x_778_);
if (v_isSharedCheck_836_ == 0)
{
v___x_784_ = v___x_778_;
v_isShared_785_ = v_isSharedCheck_836_;
goto v_resetjp_783_;
}
else
{
lean_inc(v_val_782_);
lean_dec(v___x_778_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_836_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v_tailKey_789_; lean_object* v___x_790_; lean_object* v___y_791_; uint8_t v___y_792_; 
v___x_786_ = lean_box(0);
v___x_787_ = lean_array_get_size(v_val_782_);
v___x_788_ = lean_nat_sub(v___x_787_, v___x_772_);
v_tailKey_789_ = lean_array_get(v___x_786_, v_val_782_, v___x_788_);
lean_dec(v___x_788_);
v___x_790_ = lean_array_pop(v_val_782_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys(v___x_790_, v_a_736_, v___x_768_, v_a_738_);
v___y_791_ = _res.v0;
v___y_792_ = _res.v1;
}
lean_dec_ref(v___x_790_);
if (v___y_792_ == 0)
{
lean_object* v_fst_793_; lean_object* v_snd_794_; lean_object* v___x_796_; uint8_t v_isShared_797_; uint8_t v_isSharedCheck_834_; 
v_fst_793_ = lean_ctor_get(v___y_791_, 0);
v_snd_794_ = lean_ctor_get(v___y_791_, 1);
v_isSharedCheck_834_ = !lean_is_exclusive(v___y_791_);
if (v_isSharedCheck_834_ == 0)
{
v___x_796_ = v___y_791_;
v_isShared_797_ = v_isSharedCheck_834_;
goto v_resetjp_795_;
}
else
{
lean_inc(v_snd_794_);
lean_inc(v_fst_793_);
lean_dec(v___y_791_);
v___x_796_ = lean_box(0);
v_isShared_797_ = v_isSharedCheck_834_;
goto v_resetjp_795_;
}
v_resetjp_795_:
{
lean_object* v___y_798_; uint8_t v___y_799_; 
lean_inc(v_tailKey_789_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v_tailKey_789_, v___x_768_, v_a_738_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
lean_object* v_keyTys_800_; lean_object* v_arrKeyTys_801_; lean_object* v_arrParents_802_; lean_object* v_currArrKey_803_; lean_object* v_items_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_keyTys_800_ = lean_ctor_get(v_snd_794_, 0);
v_arrKeyTys_801_ = lean_ctor_get(v_snd_794_, 1);
v_arrParents_802_ = lean_ctor_get(v_snd_794_, 2);
v_currArrKey_803_ = lean_ctor_get(v_snd_794_, 3);
v_items_804_ = lean_ctor_get(v_snd_794_, 5);
v___x_805_ = l_Lean_Name_str___override(v_fst_793_, v___y_798_);
v___x_806_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_keyTys_800_, v___x_805_);
if (lean_obj_tag(v___x_806_) == 1)
{
lean_object* v_val_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_832_; 
v_val_807_ = lean_ctor_get(v___x_806_, 0);
v_isSharedCheck_832_ = !lean_is_exclusive(v___x_806_);
if (v_isSharedCheck_832_ == 0)
{
v___x_809_ = v___x_806_;
v_isShared_810_ = v_isSharedCheck_832_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_val_807_);
lean_dec(v___x_806_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_832_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
uint8_t v___x_811_; 
v___x_811_ = lean_unbox(v_val_807_);
if (v___x_811_ == 4)
{
lean_inc_ref(v_items_804_);
lean_inc(v_currArrKey_803_);
lean_inc(v_arrParents_802_);
lean_inc(v_arrKeyTys_801_);
lean_inc(v_keyTys_800_);
lean_del_object(v___x_809_);
lean_dec(v_val_807_);
lean_del_object(v___x_796_);
lean_dec(v_snd_794_);
lean_dec(v_tailKey_789_);
lean_del_object(v___x_784_);
lean_dec_ref_known(v___x_768_, 3);
v___y_741_ = v___x_805_;
v_keyTys_742_ = v_keyTys_800_;
v_arrKeyTys_743_ = v_arrKeyTys_801_;
v_arrParents_744_ = v_arrParents_802_;
v_currArrKey_745_ = v_currArrKey_803_;
v_items_746_ = v_items_804_;
goto v___jp_740_;
}
else
{
lean_object* v___x_812_; uint8_t v___x_813_; lean_object* v___x_814_; lean_object* v___x_816_; 
lean_dec(v_x_735_);
v___x_812_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__1);
v___x_813_ = lean_unbox(v_val_807_);
lean_dec(v_val_807_);
v___x_814_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v___x_813_);
if (v_isShared_810_ == 0)
{
lean_ctor_set_tag(v___x_809_, 3);
lean_ctor_set(v___x_809_, 0, v___x_814_);
v___x_816_ = v___x_809_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_831_; 
v_reuseFailAlloc_831_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_831_, 0, v___x_814_);
v___x_816_ = v_reuseFailAlloc_831_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
lean_object* v___x_818_; 
if (v_isShared_785_ == 0)
{
lean_ctor_set_tag(v___x_784_, 0);
lean_ctor_set(v___x_784_, 0, v___x_816_);
v___x_818_ = v___x_784_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_816_);
v___x_818_ = v_reuseFailAlloc_830_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
lean_object* v___x_820_; 
if (v_isShared_797_ == 0)
{
lean_ctor_set_tag(v___x_796_, 8);
lean_ctor_set(v___x_796_, 1, v___x_818_);
lean_ctor_set(v___x_796_, 0, v___x_812_);
v___x_820_ = v___x_796_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_812_);
lean_ctor_set(v_reuseFailAlloc_829_, 1, v___x_818_);
v___x_820_ = v_reuseFailAlloc_829_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___y_827_; uint8_t v___y_828_; 
v___x_821_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__3);
v___x_822_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_822_, 0, v___x_820_);
lean_ctor_set(v___x_822_, 1, v___x_821_);
v___x_823_ = l_Lean_MessageData_ofName(v___x_805_);
v___x_824_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_824_, 0, v___x_822_);
lean_ctor_set(v___x_824_, 1, v___x_823_);
v___x_825_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_826_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_824_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_tailKey_789_, v___x_826_, v_snd_794_, v___x_768_, v_a_738_);
v___y_827_ = _res.v0;
v___y_828_ = _res.v1;
}
lean_dec_ref_known(v___x_768_, 3);
lean_dec(v_snd_794_);
lean_dec(v_tailKey_789_);
struct lean_results_1 _res = {v___y_827_, v___y_828_};
return _res;
}
}
}
}
}
}
else
{
lean_inc_ref(v_items_804_);
lean_inc(v_currArrKey_803_);
lean_inc(v_arrParents_802_);
lean_inc(v_arrKeyTys_801_);
lean_inc(v_keyTys_800_);
lean_dec(v___x_806_);
lean_del_object(v___x_796_);
lean_dec(v_snd_794_);
lean_dec(v_tailKey_789_);
lean_del_object(v___x_784_);
lean_dec_ref_known(v___x_768_, 3);
v___y_741_ = v___x_805_;
v_keyTys_742_ = v_keyTys_800_;
v_arrKeyTys_743_ = v_arrKeyTys_801_;
v_arrParents_744_ = v_arrParents_802_;
v_currArrKey_745_ = v_currArrKey_803_;
v_items_746_ = v_items_804_;
goto v___jp_740_;
}
}
else
{
uint8_t v_tag_833_; 
lean_del_object(v___x_796_);
lean_dec(v_snd_794_);
lean_dec(v_fst_793_);
lean_dec(v_tailKey_789_);
lean_del_object(v___x_784_);
lean_dec_ref_known(v___x_768_, 3);
lean_dec(v_x_735_);
v_tag_833_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_833_};
return _res;
}
}
}
else
{
uint8_t v_tag_835_; 
lean_dec(v_tailKey_789_);
lean_del_object(v___x_784_);
lean_dec_ref_known(v___x_768_, 3);
lean_dec(v_x_735_);
v_tag_835_ = 1;
struct lean_results_1 _res = {v___y_791_, v_tag_835_};
return _res;
}
}
}
else
{
lean_object* v___x_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
lean_dec(v_x_735_);
v___x_779_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v___x_773_, v___x_779_, v_a_736_, v___x_768_, v_a_738_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
lean_dec_ref_known(v___x_768_, 3);
lean_dec_ref(v_a_736_);
lean_dec(v___x_773_);
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
}
}
v___jp_740_:
{
lean_object* v___x_747_; uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; uint8_t v_tag_757_; 
v___x_747_ = lean_box(0);
v___x_748_ = 1;
v___x_749_ = lean_box(v___x_748_);
lean_inc_n(v___y_741_, 2);
v___x_750_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___y_741_, v___x_749_, v_keyTys_742_);
v___x_751_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
lean_inc(v_x_735_);
v___x_752_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_752_, 0, v_x_735_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_753_, 0, v_x_735_);
lean_ctor_set(v___x_753_, 1, v___y_741_);
lean_ctor_set(v___x_753_, 2, v___x_752_);
v___x_754_ = lean_array_push(v_items_746_, v___x_753_);
v___x_755_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_755_, 0, v___x_750_);
lean_ctor_set(v___x_755_, 1, v_arrKeyTys_743_);
lean_ctor_set(v___x_755_, 2, v_arrParents_744_);
lean_ctor_set(v___x_755_, 3, v_currArrKey_745_);
lean_ctor_set(v___x_755_, 4, v___y_741_);
lean_ctor_set(v___x_755_, 5, v___x_754_);
v___x_756_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_756_, 0, v___x_747_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
v_tag_757_ = 0;
struct lean_results_1 _res = {v___x_756_, v_tag_757_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___boxed(lean_object* v_x_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable(v_x_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
return v_res_859_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__2));
v___x_867_ = l_Lean_stringToMessageData(v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable(lean_object* v_x_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_){
_start:
{
lean_object* v_toCold_873_; lean_object* v_currRecDepth_874_; lean_object* v_ref_875_; uint16_t v_optionFlags_876_; uint8_t v_suppressElabErrors_877_; uint8_t v_checkDeprecated_878_; uint8_t v_isRecordingDeps_879_; lean_object* v___x_880_; uint8_t v___x_881_; lean_object* v_ref_882_; lean_object* v___x_883_; lean_object* v___y_885_; 
v_toCold_873_ = lean_ctor_get(v_a_870_, 0);
v_currRecDepth_874_ = lean_ctor_get(v_a_870_, 1);
v_ref_875_ = lean_ctor_get(v_a_870_, 2);
v_optionFlags_876_ = lean_ctor_get_uint16(v_a_870_, sizeof(void*)*3);
v_suppressElabErrors_877_ = lean_ctor_get_uint8(v_a_870_, sizeof(void*)*3 + 2);
v_checkDeprecated_878_ = lean_ctor_get_uint8(v_a_870_, sizeof(void*)*3 + 3);
v_isRecordingDeps_879_ = lean_ctor_get_uint8(v_a_870_, sizeof(void*)*3 + 4);
v___x_880_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1));
lean_inc(v_x_868_);
v___x_881_ = l_Lean_Syntax_isOfKind(v_x_868_, v___x_880_);
v_ref_882_ = l_Lean_replaceRef(v_x_868_, v_ref_875_);
lean_inc(v_currRecDepth_874_);
lean_inc_ref(v_toCold_873_);
v___x_883_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_883_, 0, v_toCold_873_);
lean_ctor_set(v___x_883_, 1, v_currRecDepth_874_);
lean_ctor_set(v___x_883_, 2, v_ref_882_);
lean_ctor_set_uint16(v___x_883_, sizeof(void*)*3, v_optionFlags_876_);
lean_ctor_set_uint8(v___x_883_, sizeof(void*)*3 + 2, v_suppressElabErrors_877_);
lean_ctor_set_uint8(v___x_883_, sizeof(void*)*3 + 3, v_checkDeprecated_878_);
lean_ctor_set_uint8(v___x_883_, sizeof(void*)*3 + 4, v_isRecordingDeps_879_);
if (v___x_881_ == 0)
{
lean_object* v___x_893_; lean_object* v___y_894_; uint8_t v___y_895_; 
v___x_893_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_x_868_, v___x_893_, v_a_869_, v___x_883_, v_a_871_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
lean_dec_ref_known(v___x_883_, 3);
lean_dec_ref(v_a_869_);
lean_dec(v_x_868_);
struct lean_results_1 _res = {v___y_894_, v___y_895_};
return _res;
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; uint8_t v___x_899_; lean_object* v___y_901_; 
v___x_896_ = lean_unsigned_to_nat(2u);
v___x_897_ = l_Lean_Syntax_getArg(v_x_868_, v___x_896_);
v___x_898_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__5));
lean_inc(v___x_897_);
v___x_899_ = l_Lean_Syntax_isOfKind(v___x_897_, v___x_898_);
if (v___x_899_ == 0)
{
lean_object* v___x_1021_; lean_object* v___y_1022_; uint8_t v___y_1023_; 
lean_dec(v___x_897_);
v___x_1021_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_x_868_, v___x_1021_, v_a_869_, v___x_883_, v_a_871_);
v___y_1022_ = _res.v0;
v___y_1023_ = _res.v1;
}
lean_dec_ref_known(v___x_883_, 3);
lean_dec_ref(v_a_869_);
lean_dec(v_x_868_);
struct lean_results_1 _res = {v___y_1022_, v___y_1023_};
return _res;
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; uint8_t v___x_1029_; 
v___x_1024_ = lean_unsigned_to_nat(0u);
v___x_1025_ = l_Lean_Syntax_getArg(v___x_897_, v___x_1024_);
lean_dec(v___x_897_);
v___x_1026_ = l_Lean_Syntax_getArgs(v___x_1025_);
lean_dec(v___x_1025_);
v___x_1027_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__8));
v___x_1028_ = lean_array_get_size(v___x_1026_);
v___x_1029_ = lean_nat_dec_lt(v___x_1024_, v___x_1028_);
if (v___x_1029_ == 0)
{
lean_dec_ref(v___x_1026_);
v___y_901_ = v___x_1027_;
goto v___jp_900_;
}
else
{
lean_object* v___x_1030_; lean_object* v___x_1031_; size_t v___x_1032_; size_t v___x_1033_; lean_object* v___x_1034_; lean_object* v_snd_1035_; 
v___x_1030_ = lean_box(v___x_1029_);
v___x_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
lean_ctor_set(v___x_1031_, 1, v___x_1027_);
v___x_1032_ = ((size_t)0ULL);
v___x_1033_ = lean_usize_of_nat(v___x_1028_);
v___x_1034_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__1(v___x_899_, v___x_1026_, v___x_1032_, v___x_1033_, v___x_1031_);
lean_dec_ref(v___x_1026_);
v_snd_1035_ = lean_ctor_get(v___x_1034_, 1);
lean_inc(v_snd_1035_);
lean_dec_ref(v___x_1034_);
v___y_901_ = v_snd_1035_;
goto v___jp_900_;
}
}
v___jp_900_:
{
size_t v_sz_902_; size_t v___x_903_; lean_object* v___x_904_; 
v_sz_902_ = lean_array_size(v___y_901_);
v___x_903_ = ((size_t)0ULL);
v___x_904_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval_spec__0(v_sz_902_, v___x_903_, v___y_901_);
if (!lean_is_scalar(v___x_904_))
{
lean_object* v_val_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_1020_; 
v_val_908_ = lean_ctor_get(v___x_904_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_904_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_910_ = v___x_904_;
v_isShared_911_ = v_isSharedCheck_1020_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_val_908_);
lean_dec(v___x_904_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_1020_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v_tailKey_916_; lean_object* v___x_917_; lean_object* v___y_918_; uint8_t v___y_919_; 
v___x_912_ = lean_box(0);
v___x_913_ = lean_array_get_size(v_val_908_);
v___x_914_ = lean_unsigned_to_nat(1u);
v___x_915_ = lean_nat_sub(v___x_913_, v___x_914_);
v_tailKey_916_ = lean_array_get(v___x_912_, v_val_908_, v___x_915_);
lean_dec(v___x_915_);
v___x_917_ = lean_array_pop(v_val_908_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys(v___x_917_, v_a_869_, v___x_883_, v_a_871_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
lean_dec_ref(v___x_917_);
if (v___y_919_ == 0)
{
lean_object* v_fst_920_; lean_object* v_snd_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_1018_; 
v_fst_920_ = lean_ctor_get(v___y_918_, 0);
v_snd_921_ = lean_ctor_get(v___y_918_, 1);
v_isSharedCheck_1018_ = !lean_is_exclusive(v___y_918_);
if (v_isSharedCheck_1018_ == 0)
{
v___x_923_ = v___y_918_;
v_isShared_924_ = v_isSharedCheck_1018_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_snd_921_);
lean_inc(v_fst_920_);
lean_dec(v___y_918_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_1018_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v___y_925_; uint8_t v___y_926_; 
lean_inc(v_tailKey_916_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v_tailKey_916_, v___x_883_, v_a_871_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
lean_object* v_keyTys_927_; lean_object* v_arrKeyTys_928_; lean_object* v_arrParents_929_; lean_object* v_currArrKey_930_; lean_object* v_items_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v_keyTys_927_ = lean_ctor_get(v_snd_921_, 0);
v_arrKeyTys_928_ = lean_ctor_get(v_snd_921_, 1);
v_arrParents_929_ = lean_ctor_get(v_snd_921_, 2);
v_currArrKey_930_ = lean_ctor_get(v_snd_921_, 3);
v_items_931_ = lean_ctor_get(v_snd_921_, 5);
v___x_932_ = l_Lean_Name_str___override(v_fst_920_, v___y_925_);
v___x_933_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_keyTys_927_, v___x_932_);
if (lean_obj_tag(v___x_933_) == 1)
{
lean_object* v_val_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_986_; 
v_val_934_ = lean_ctor_get(v___x_933_, 0);
v_isSharedCheck_986_ = !lean_is_exclusive(v___x_933_);
if (v_isSharedCheck_986_ == 0)
{
v___x_936_ = v___x_933_;
v_isShared_937_ = v_isSharedCheck_986_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_val_934_);
lean_dec(v___x_933_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_986_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
uint8_t v___x_938_; 
v___x_938_ = lean_unbox(v_val_934_);
if (v___x_938_ == 2)
{
lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_961_; 
lean_inc_ref(v_items_931_);
lean_inc(v_arrParents_929_);
lean_inc(v_arrKeyTys_928_);
lean_del_object(v___x_936_);
lean_dec(v_val_934_);
lean_dec(v_tailKey_916_);
lean_del_object(v___x_910_);
v_isSharedCheck_961_ = !lean_is_exclusive(v_snd_921_);
if (v_isSharedCheck_961_ == 0)
{
lean_object* v_unused_962_; lean_object* v_unused_963_; lean_object* v_unused_964_; lean_object* v_unused_965_; lean_object* v_unused_966_; lean_object* v_unused_967_; 
v_unused_962_ = lean_ctor_get(v_snd_921_, 5);
lean_dec(v_unused_962_);
v_unused_963_ = lean_ctor_get(v_snd_921_, 4);
lean_dec(v_unused_963_);
v_unused_964_ = lean_ctor_get(v_snd_921_, 3);
lean_dec(v_unused_964_);
v_unused_965_ = lean_ctor_get(v_snd_921_, 2);
lean_dec(v_unused_965_);
v_unused_966_ = lean_ctor_get(v_snd_921_, 1);
lean_dec(v_unused_966_);
v_unused_967_ = lean_ctor_get(v_snd_921_, 0);
lean_dec(v_unused_967_);
v___x_940_ = v_snd_921_;
v_isShared_941_ = v_isSharedCheck_961_;
goto v_resetjp_939_;
}
else
{
lean_dec(v_snd_921_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_961_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_942_; 
v___x_942_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_arrParents_929_, v___x_932_);
if (!lean_is_scalar(v___x_942_))
{
lean_object* v_val_943_; lean_object* v___x_944_; 
v_val_943_ = lean_ctor_get(v___x_942_, 0);
lean_inc(v_val_943_);
lean_dec_ref_known(v___x_942_, 1);
v___x_944_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_arrKeyTys_928_, v_val_943_);
lean_dec(v_val_943_);
if (lean_obj_tag(v___x_944_) == 1)
{
lean_object* v_val_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
lean_dec_ref_known(v___x_883_, 3);
v_val_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_val_945_);
lean_dec_ref_known(v___x_944_, 1);
v___x_946_ = lean_box(0);
v___x_947_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
lean_inc_n(v_x_868_, 2);
v___x_948_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_948_, 0, v_x_868_);
lean_ctor_set(v___x_948_, 1, v___x_947_);
v___x_949_ = lean_mk_empty_array_with_capacity(v___x_914_);
v___x_950_ = lean_array_push(v___x_949_, v___x_948_);
v___x_951_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_951_, 0, v_x_868_);
lean_ctor_set(v___x_951_, 1, v___x_950_);
lean_inc_n(v___x_932_, 2);
v___x_952_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_952_, 0, v_x_868_);
lean_ctor_set(v___x_952_, 1, v___x_932_);
lean_ctor_set(v___x_952_, 2, v___x_951_);
v___x_953_ = lean_array_push(v_items_931_, v___x_952_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 5, v___x_953_);
lean_ctor_set(v___x_940_, 4, v___x_932_);
lean_ctor_set(v___x_940_, 3, v___x_932_);
lean_ctor_set(v___x_940_, 0, v_val_945_);
v___x_955_ = v___x_940_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v_val_945_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_arrKeyTys_928_);
lean_ctor_set(v_reuseFailAlloc_960_, 2, v_arrParents_929_);
lean_ctor_set(v_reuseFailAlloc_960_, 3, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_960_, 4, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_960_, 5, v___x_953_);
v___x_955_ = v_reuseFailAlloc_960_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_957_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_955_);
lean_ctor_set(v___x_923_, 0, v___x_946_);
v___x_957_ = v___x_923_;
goto v_reusejp_956_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_946_);
lean_ctor_set(v_reuseFailAlloc_959_, 1, v___x_955_);
v___x_957_ = v_reuseFailAlloc_959_;
goto v_reusejp_956_;
}
v_reusejp_956_:
{
uint8_t v_tag_958_; 
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
}
}
else
{
lean_dec(v___x_944_);
lean_del_object(v___x_940_);
lean_dec_ref(v_items_931_);
lean_dec(v_arrParents_929_);
lean_dec(v_arrKeyTys_928_);
lean_del_object(v___x_923_);
lean_dec(v_x_868_);
v___y_885_ = v___x_932_;
goto v___jp_884_;
}
}
else
{
lean_del_object(v___x_940_);
lean_dec_ref(v_items_931_);
lean_dec(v_arrParents_929_);
lean_dec(v_arrKeyTys_928_);
lean_del_object(v___x_923_);
lean_dec(v_x_868_);
v___y_885_ = v___x_932_;
goto v___jp_884_;
}
}
}
else
{
lean_object* v___x_968_; uint8_t v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_979_; 
lean_del_object(v___x_923_);
lean_dec(v_x_868_);
v___x_968_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__0));
v___x_969_ = lean_unbox(v_val_934_);
lean_dec(v_val_934_);
v___x_970_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_KeyTy_toString(v___x_969_);
v___x_971_ = lean_string_append(v___x_968_, v___x_970_);
lean_dec_ref(v___x_970_);
v___x_972_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__2));
v___x_973_ = lean_string_append(v___x_971_, v___x_972_);
v___x_974_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_932_, v___x_899_);
v___x_975_ = lean_string_append(v___x_973_, v___x_974_);
lean_dec_ref(v___x_974_);
v___x_976_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__4));
v___x_977_ = lean_string_append(v___x_975_, v___x_976_);
if (v_isShared_937_ == 0)
{
lean_ctor_set_tag(v___x_936_, 3);
lean_ctor_set(v___x_936_, 0, v___x_977_);
v___x_979_ = v___x_936_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v___x_977_);
v___x_979_ = v_reuseFailAlloc_985_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
lean_object* v___x_981_; 
if (v_isShared_911_ == 0)
{
lean_ctor_set_tag(v___x_910_, 0);
lean_ctor_set(v___x_910_, 0, v___x_979_);
v___x_981_ = v___x_910_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_979_);
v___x_981_ = v_reuseFailAlloc_984_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___y_982_; uint8_t v___y_983_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_tailKey_916_, v___x_981_, v_snd_921_, v___x_883_, v_a_871_);
v___y_982_ = _res.v0;
v___y_983_ = _res.v1;
}
lean_dec_ref_known(v___x_883_, 3);
lean_dec(v_snd_921_);
lean_dec(v_tailKey_916_);
struct lean_results_1 _res = {v___y_982_, v___y_983_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_988_; uint8_t v_isShared_989_; uint8_t v_isSharedCheck_1010_; 
lean_inc_ref(v_items_931_);
lean_inc(v_currArrKey_930_);
lean_inc(v_arrParents_929_);
lean_inc(v_arrKeyTys_928_);
lean_inc(v_keyTys_927_);
lean_dec(v___x_933_);
lean_dec(v_tailKey_916_);
lean_del_object(v___x_910_);
lean_dec_ref_known(v___x_883_, 3);
v_isSharedCheck_1010_ = !lean_is_exclusive(v_snd_921_);
if (v_isSharedCheck_1010_ == 0)
{
lean_object* v_unused_1011_; lean_object* v_unused_1012_; lean_object* v_unused_1013_; lean_object* v_unused_1014_; lean_object* v_unused_1015_; lean_object* v_unused_1016_; 
v_unused_1011_ = lean_ctor_get(v_snd_921_, 5);
lean_dec(v_unused_1011_);
v_unused_1012_ = lean_ctor_get(v_snd_921_, 4);
lean_dec(v_unused_1012_);
v_unused_1013_ = lean_ctor_get(v_snd_921_, 3);
lean_dec(v_unused_1013_);
v_unused_1014_ = lean_ctor_get(v_snd_921_, 2);
lean_dec(v_unused_1014_);
v_unused_1015_ = lean_ctor_get(v_snd_921_, 1);
lean_dec(v_unused_1015_);
v_unused_1016_ = lean_ctor_get(v_snd_921_, 0);
lean_dec(v_unused_1016_);
v___x_988_ = v_snd_921_;
v_isShared_989_ = v_isSharedCheck_1010_;
goto v_resetjp_987_;
}
else
{
lean_dec(v_snd_921_);
v___x_988_ = lean_box(0);
v_isShared_989_ = v_isSharedCheck_1010_;
goto v_resetjp_987_;
}
v_resetjp_987_:
{
lean_object* v___x_990_; uint8_t v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1004_; 
v___x_990_ = lean_box(0);
v___x_991_ = 2;
v___x_992_ = lean_box(v___x_991_);
lean_inc_n(v___x_932_, 4);
v___x_993_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_932_, v___x_992_, v_keyTys_927_);
lean_inc(v___x_993_);
lean_inc(v_currArrKey_930_);
v___x_994_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_currArrKey_930_, v___x_993_, v_arrKeyTys_928_);
v___x_995_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_932_, v_currArrKey_930_, v_arrParents_929_);
v___x_996_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
lean_inc_n(v_x_868_, 2);
v___x_997_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_997_, 0, v_x_868_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = lean_mk_empty_array_with_capacity(v___x_914_);
v___x_999_ = lean_array_push(v___x_998_, v___x_997_);
v___x_1000_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1000_, 0, v_x_868_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1001_, 0, v_x_868_);
lean_ctor_set(v___x_1001_, 1, v___x_932_);
lean_ctor_set(v___x_1001_, 2, v___x_1000_);
v___x_1002_ = lean_array_push(v_items_931_, v___x_1001_);
if (v_isShared_989_ == 0)
{
lean_ctor_set(v___x_988_, 5, v___x_1002_);
lean_ctor_set(v___x_988_, 4, v___x_932_);
lean_ctor_set(v___x_988_, 3, v___x_932_);
lean_ctor_set(v___x_988_, 2, v___x_995_);
lean_ctor_set(v___x_988_, 1, v___x_994_);
lean_ctor_set(v___x_988_, 0, v___x_993_);
v___x_1004_ = v___x_988_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_993_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v___x_994_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1009_, 3, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_1009_, 4, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_1009_, 5, v___x_1002_);
v___x_1004_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1006_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 1, v___x_1004_);
lean_ctor_set(v___x_923_, 0, v___x_990_);
v___x_1006_ = v___x_923_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1008_; 
v_reuseFailAlloc_1008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1008_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_1008_, 1, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1008_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
uint8_t v_tag_1007_; 
v_tag_1007_ = 0;
struct lean_results_1 _res = {v___x_1006_, v_tag_1007_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1017_; 
lean_del_object(v___x_923_);
lean_dec(v_snd_921_);
lean_dec(v_fst_920_);
lean_dec(v_tailKey_916_);
lean_del_object(v___x_910_);
lean_dec_ref_known(v___x_883_, 3);
lean_dec(v_x_868_);
v_tag_1017_ = 1;
struct lean_results_1 _res = {v___y_925_, v_tag_1017_};
return _res;
}
}
}
else
{
uint8_t v_tag_1019_; 
lean_dec(v_tailKey_916_);
lean_del_object(v___x_910_);
lean_dec_ref_known(v___x_883_, 3);
lean_dec(v_x_868_);
v_tag_1019_ = 1;
struct lean_results_1 _res = {v___y_918_, v_tag_1019_};
return _res;
}
}
}
else
{
lean_object* v___x_905_; lean_object* v___y_906_; uint8_t v___y_907_; 
v___x_905_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_x_868_, v___x_905_, v_a_869_, v___x_883_, v_a_871_);
v___y_906_ = _res.v0;
v___y_907_ = _res.v1;
}
lean_dec_ref_known(v___x_883_, 3);
lean_dec_ref(v_a_869_);
lean_dec(v_x_868_);
struct lean_results_1 _res = {v___y_906_, v___y_907_};
return _res;
}
}
}
v___jp_884_:
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___y_891_; uint8_t v___y_892_; 
v___x_886_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabHeaderKeys_spec__0___closed__1);
v___x_887_ = l_Lean_MessageData_ofName(v___y_885_);
v___x_888_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_888_, 0, v___x_886_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
v___x_889_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__1___closed__5);
v___x_890_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_890_, 0, v___x_888_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0___redArg(v___x_890_, v___x_883_, v_a_871_);
v___y_891_ = _res.v0;
v___y_892_ = _res.v1;
}
lean_dec_ref_known(v___x_883_, 3);
struct lean_results_1 _res = {v___y_891_, v___y_892_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___boxed(lean_object* v_x_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable(v_x_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
return v_res_1041_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__0));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression(lean_object* v_x_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_){
_start:
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1));
lean_inc(v_x_1045_);
v___x_1051_ = l_Lean_Syntax_isOfKind(v_x_1045_, v___x_1050_);
if (v___x_1051_ == 0)
{
lean_object* v___x_1052_; uint8_t v___x_1053_; 
v___x_1052_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2));
lean_inc(v_x_1045_);
v___x_1053_ = l_Lean_Syntax_isOfKind(v_x_1045_, v___x_1052_);
if (v___x_1053_ == 0)
{
lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1054_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1));
lean_inc(v_x_1045_);
v___x_1055_ = l_Lean_Syntax_isOfKind(v_x_1045_, v___x_1054_);
if (v___x_1055_ == 0)
{
lean_object* v___x_1056_; lean_object* v___y_1057_; uint8_t v___y_1058_; 
v___x_1056_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0___redArg(v_x_1045_, v___x_1056_, v_a_1046_, v_a_1047_, v_a_1048_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
lean_dec_ref(v_a_1046_);
lean_dec(v_x_1045_);
struct lean_results_1 _res = {v___y_1057_, v___y_1058_};
return _res;
}
else
{
return l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable(v_x_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
}
}
else
{
return l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable(v_x_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
}
}
else
{
return l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval(v_x_1045_, v_a_1046_, v_a_1047_, v_a_1048_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression___boxed(lean_object* v_x_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_){
_start:
{
lean_object* v_res_1070_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabExpression(v_x_1065_, v_a_1066_, v_a_1067_, v_a_1068_);
v_res_1070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1070_, 0, _res.v0);
}
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0(lean_object* v_ref_1072_, lean_object* v_as_1073_, size_t v_i_1074_, size_t v_stop_1075_, lean_object* v_b_1076_){
_start:
{
lean_object* v___y_1078_; uint8_t v___x_1082_; 
v___x_1082_ = lean_usize_dec_eq(v_i_1074_, v_stop_1075_);
if (v___x_1082_ == 0)
{
lean_object* v___x_1083_; lean_object* v_fst_1084_; lean_object* v_snd_1085_; lean_object* v___x_1086_; 
v___x_1083_ = lean_array_uget_borrowed(v_as_1073_, v_i_1074_);
v_fst_1084_ = lean_ctor_get(v___x_1083_, 0);
v_snd_1085_ = lean_ctor_get(v___x_1083_, 1);
lean_inc(v_fst_1084_);
v___x_1086_ = l_Lean_Name_components(v_fst_1084_);
if (!lean_is_scalar(v___x_1086_))
{
lean_object* v_head_1087_; lean_object* v_tail_1088_; lean_object* v___x_1089_; 
v_head_1087_ = lean_ctor_get(v___x_1086_, 0);
lean_inc(v_head_1087_);
v_tail_1088_ = lean_ctor_get(v___x_1086_, 1);
lean_inc(v_tail_1088_);
lean_dec_ref_known(v___x_1086_, 2);
lean_inc(v_snd_1085_);
lean_inc(v_ref_1072_);
v___x_1089_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v_b_1076_, v_ref_1072_, v_head_1087_, v_tail_1088_, v_snd_1085_);
v___y_1078_ = v___x_1089_;
goto v___jp_1077_;
}
else
{
v___y_1078_ = v_b_1076_;
goto v___jp_1077_;
}
}
else
{
lean_dec(v_ref_1072_);
return v_b_1076_;
}
v___jp_1077_:
{
size_t v___x_1079_; size_t v___x_1080_; 
v___x_1079_ = ((size_t)1ULL);
v___x_1080_ = lean_usize_add(v_i_1074_, v___x_1079_);
v_i_1074_ = v___x_1080_;
v_b_1076_ = v___y_1078_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1(size_t v_sz_1090_, size_t v_i_1091_, lean_object* v_bs_1092_){
_start:
{
uint8_t v___x_1093_; 
v___x_1093_ = lean_usize_dec_lt(v_i_1091_, v_sz_1090_);
if (v___x_1093_ == 0)
{
return v_bs_1092_;
}
else
{
lean_object* v_v_1094_; lean_object* v___x_1095_; lean_object* v_bs_x27_1096_; lean_object* v___x_1097_; size_t v___x_1098_; size_t v___x_1099_; lean_object* v___x_1100_; 
v_v_1094_ = lean_array_uget(v_bs_1092_, v_i_1091_);
v___x_1095_ = lean_unsigned_to_nat(0u);
v_bs_x27_1096_ = lean_array_uset(v_bs_1092_, v_i_1091_, v___x_1095_);
v___x_1097_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(v_v_1094_);
v___x_1098_ = ((size_t)1ULL);
v___x_1099_ = lean_usize_add(v_i_1091_, v___x_1098_);
v___x_1100_ = lean_array_uset(v_bs_x27_1096_, v_i_1091_, v___x_1097_);
v_i_1091_ = v___x_1099_;
v_bs_1092_ = v___x_1100_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(lean_object* v_a_1102_){
_start:
{
switch(lean_ptr_tag(v_a_1102_))
{
case 6:
{
lean_object* v_xs_1103_; lean_object* v_ref_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1122_; 
v_xs_1103_ = lean_ctor_get(v_a_1102_, 1);
v_ref_1104_ = lean_ctor_get(v_a_1102_, 0);
v_isSharedCheck_1122_ = !lean_is_exclusive(v_a_1102_);
if (v_isSharedCheck_1122_ == 0)
{
v___x_1106_ = v_a_1102_;
v_isShared_1107_ = v_isSharedCheck_1122_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_xs_1103_);
lean_inc(v_ref_1104_);
lean_dec(v_a_1102_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1122_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v_items_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; uint8_t v___x_1112_; 
v_items_1108_ = lean_ctor_get(v_xs_1103_, 0);
lean_inc_ref(v_items_1108_);
lean_dec_ref(v_xs_1103_);
v___x_1109_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
v___x_1110_ = lean_unsigned_to_nat(0u);
v___x_1111_ = lean_array_get_size(v_items_1108_);
v___x_1112_ = lean_nat_dec_lt(v___x_1110_, v___x_1111_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1114_; 
lean_dec_ref(v_items_1108_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 1, v___x_1109_);
v___x_1114_ = v___x_1106_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_ref_1104_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v___x_1109_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
else
{
size_t v___x_1116_; size_t v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1120_; 
v___x_1116_ = ((size_t)0ULL);
v___x_1117_ = lean_usize_of_nat(v___x_1111_);
lean_inc(v_ref_1104_);
v___x_1118_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0(v_ref_1104_, v_items_1108_, v___x_1116_, v___x_1117_, v___x_1109_);
lean_dec_ref(v_items_1108_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set(v___x_1106_, 1, v___x_1118_);
v___x_1120_ = v___x_1106_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_ref_1104_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v___x_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
case 5:
{
lean_object* v_ref_1123_; lean_object* v_xs_1124_; lean_object* v___x_1126_; uint8_t v_isShared_1127_; uint8_t v_isSharedCheck_1134_; 
v_ref_1123_ = lean_ctor_get(v_a_1102_, 0);
v_xs_1124_ = lean_ctor_get(v_a_1102_, 1);
v_isSharedCheck_1134_ = !lean_is_exclusive(v_a_1102_);
if (v_isSharedCheck_1134_ == 0)
{
v___x_1126_ = v_a_1102_;
v_isShared_1127_ = v_isSharedCheck_1134_;
goto v_resetjp_1125_;
}
else
{
lean_inc(v_xs_1124_);
lean_inc(v_ref_1123_);
lean_dec(v_a_1102_);
v___x_1126_ = lean_box(0);
v_isShared_1127_ = v_isSharedCheck_1134_;
goto v_resetjp_1125_;
}
v_resetjp_1125_:
{
size_t v_sz_1128_; size_t v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v_sz_1128_ = lean_array_size(v_xs_1124_);
v___x_1129_ = ((size_t)0ULL);
v___x_1130_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1(v_sz_1128_, v___x_1129_, v_xs_1124_);
if (v_isShared_1127_ == 0)
{
lean_ctor_set(v___x_1126_, 1, v___x_1130_);
v___x_1132_ = v___x_1126_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v_ref_1123_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___x_1130_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
}
default: 
{
return v_a_1102_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___lam__0(lean_object* v_newV_1135_, lean_object* v___x_1136_, lean_object* v_v_x3f_1137_){
_start:
{
if (lean_obj_tag(v_v_x3f_1137_) == 1)
{
lean_object* v_val_1138_; 
v_val_1138_ = lean_ctor_get(v_v_x3f_1137_, 0);
lean_inc(v_val_1138_);
lean_dec_ref_known(v_v_x3f_1137_, 1);
switch(lean_obj_tag(v_val_1138_))
{
case 6:
{
lean_object* v_ref_1139_; lean_object* v_xs_1140_; lean_object* v___x_1141_; 
v_ref_1139_ = lean_ctor_get(v_val_1138_, 0);
lean_inc(v_ref_1139_);
v_xs_1140_ = lean_ctor_get(v_val_1138_, 1);
lean_inc_ref(v_xs_1140_);
lean_dec_ref_known(v_val_1138_, 2);
v___x_1141_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(v_newV_1135_);
if (lean_ptr_tag(v___x_1141_) == 6)
{
lean_object* v_xs_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1151_; 
v_xs_1142_ = lean_ctor_get(v___x_1141_, 1);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1151_ == 0)
{
lean_object* v_unused_1152_; 
v_unused_1152_ = lean_ctor_get(v___x_1141_, 0);
lean_dec(v_unused_1152_);
v___x_1144_ = v___x_1141_;
v_isShared_1145_ = v_isSharedCheck_1151_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_xs_1142_);
lean_dec(v___x_1141_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1151_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v_items_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v_items_1146_ = lean_ctor_get(v_xs_1142_, 0);
lean_inc_ref(v_items_1146_);
lean_dec_ref(v_xs_1142_);
v___x_1147_ = l_Lake_Toml_RBDict_appendArray___redArg(v___x_1136_, v_xs_1140_, v_items_1146_);
lean_dec_ref(v_items_1146_);
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 1, v___x_1147_);
lean_ctor_set(v___x_1144_, 0, v_ref_1139_);
v___x_1149_ = v___x_1144_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_ref_1139_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v___x_1147_);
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
lean_dec_ref(v_xs_1140_);
lean_dec(v_ref_1139_);
lean_dec_ref(v___x_1136_);
return v___x_1141_;
}
}
case 5:
{
lean_object* v_ref_1153_; lean_object* v_xs_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1173_; 
lean_dec_ref(v___x_1136_);
v_ref_1153_ = lean_ctor_get(v_val_1138_, 0);
v_xs_1154_ = lean_ctor_get(v_val_1138_, 1);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_val_1138_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1156_ = v_val_1138_;
v_isShared_1157_ = v_isSharedCheck_1173_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_xs_1154_);
lean_inc(v_ref_1153_);
lean_dec(v_val_1138_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1173_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1158_; 
v___x_1158_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(v_newV_1135_);
if (lean_ptr_tag(v___x_1158_) == 5)
{
lean_object* v_xs_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1167_; 
lean_del_object(v___x_1156_);
v_xs_1159_ = lean_ctor_get(v___x_1158_, 1);
v_isSharedCheck_1167_ = !lean_is_exclusive(v___x_1158_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; 
v_unused_1168_ = lean_ctor_get(v___x_1158_, 0);
lean_dec(v_unused_1168_);
v___x_1161_ = v___x_1158_;
v_isShared_1162_ = v_isSharedCheck_1167_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_xs_1159_);
lean_dec(v___x_1158_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1167_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1163_; lean_object* v___x_1165_; 
v___x_1163_ = l_Array_append___redArg(v_xs_1154_, v_xs_1159_);
lean_dec_ref(v_xs_1159_);
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 1, v___x_1163_);
lean_ctor_set(v___x_1161_, 0, v_ref_1153_);
v___x_1165_ = v___x_1161_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_ref_1153_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v___x_1163_);
v___x_1165_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
return v___x_1165_;
}
}
}
else
{
lean_object* v___x_1169_; lean_object* v___x_1171_; 
v___x_1169_ = lean_array_push(v_xs_1154_, v___x_1158_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 1, v___x_1169_);
v___x_1171_ = v___x_1156_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v_ref_1153_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v___x_1169_);
v___x_1171_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
return v___x_1171_;
}
}
}
}
default: 
{
lean_object* v___x_1174_; 
lean_dec(v_val_1138_);
lean_dec_ref(v___x_1136_);
v___x_1174_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(v_newV_1135_);
return v___x_1174_;
}
}
}
else
{
lean_object* v___x_1175_; 
lean_dec(v_v_x3f_1137_);
lean_dec_ref(v___x_1136_);
v___x_1175_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal(v_newV_1135_);
return v___x_1175_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3(lean_object* v_newV_1176_, lean_object* v_k_1177_, lean_object* v_t_1178_){
_start:
{
lean_object* v___x_1179_; lean_object* v___x_1180_; 
v___x_1179_ = ((lean_object*)(l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___closed__0));
lean_inc_ref(v_t_1178_);
lean_inc(v_k_1177_);
v___x_1180_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v___x_1179_, v_k_1177_, v_t_1178_);
if (lean_obj_tag(v___x_1180_) == 1)
{
lean_object* v_val_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1216_; 
lean_dec(v_k_1177_);
v_val_1181_ = lean_ctor_get(v___x_1180_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1180_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1183_ = v___x_1180_;
v_isShared_1184_ = v_isSharedCheck_1216_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_val_1181_);
lean_dec(v___x_1180_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1216_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v_items_1185_; lean_object* v_indices_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1215_; 
v_items_1185_ = lean_ctor_get(v_t_1178_, 0);
v_indices_1186_ = lean_ctor_get(v_t_1178_, 1);
v_isSharedCheck_1215_ = !lean_is_exclusive(v_t_1178_);
if (v_isSharedCheck_1215_ == 0)
{
v___x_1188_ = v_t_1178_;
v_isShared_1189_ = v_isSharedCheck_1215_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_indices_1186_);
lean_inc(v_items_1185_);
lean_dec(v_t_1178_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1215_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1190_ = lean_array_get_size(v_items_1185_);
v___x_1191_ = lean_nat_dec_lt(v_val_1181_, v___x_1190_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1193_; 
lean_del_object(v___x_1183_);
lean_dec(v_val_1181_);
lean_dec_ref(v_newV_1176_);
if (v_isShared_1189_ == 0)
{
v___x_1193_ = v___x_1188_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v_items_1185_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v_indices_1186_);
v___x_1193_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
return v___x_1193_;
}
}
else
{
lean_object* v_v_1195_; lean_object* v_fst_1196_; lean_object* v_snd_1197_; lean_object* v___x_1199_; uint8_t v_isShared_1200_; uint8_t v_isSharedCheck_1214_; 
v_v_1195_ = lean_array_fget(v_items_1185_, v_val_1181_);
v_fst_1196_ = lean_ctor_get(v_v_1195_, 0);
v_snd_1197_ = lean_ctor_get(v_v_1195_, 1);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_v_1195_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1199_ = v_v_1195_;
v_isShared_1200_ = v_isSharedCheck_1214_;
goto v_resetjp_1198_;
}
else
{
lean_inc(v_snd_1197_);
lean_inc(v_fst_1196_);
lean_dec(v_v_1195_);
v___x_1199_ = lean_box(0);
v_isShared_1200_ = v_isSharedCheck_1214_;
goto v_resetjp_1198_;
}
v_resetjp_1198_:
{
lean_object* v___x_1201_; lean_object* v_xs_x27_1202_; lean_object* v___x_1204_; 
v___x_1201_ = lean_box(0);
v_xs_x27_1202_ = lean_array_fset(v_items_1185_, v_val_1181_, v___x_1201_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 0, v_snd_1197_);
v___x_1204_ = v___x_1183_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1213_; 
v_reuseFailAlloc_1213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1213_, 0, v_snd_1197_);
v___x_1204_ = v_reuseFailAlloc_1213_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
lean_object* v___x_1205_; lean_object* v___x_1207_; 
v___x_1205_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___lam__0(v_newV_1176_, v___x_1179_, v___x_1204_);
if (v_isShared_1200_ == 0)
{
lean_ctor_set(v___x_1199_, 1, v___x_1205_);
v___x_1207_ = v___x_1199_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_fst_1196_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v___x_1205_);
v___x_1207_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1208_ = lean_array_fset(v_xs_x27_1202_, v_val_1181_, v___x_1207_);
lean_dec(v_val_1181_);
if (v_isShared_1189_ == 0)
{
lean_ctor_set(v___x_1188_, 0, v___x_1208_);
v___x_1210_ = v___x_1188_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_indices_1186_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
lean_dec(v___x_1180_);
v___x_1217_ = lean_box(0);
v___x_1218_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___lam__0(v_newV_1176_, v___x_1179_, v___x_1217_);
v___x_1219_ = l_Lake_Toml_RBDict_push___redArg(v___x_1179_, v_k_1177_, v___x_1218_, v_t_1178_);
return v___x_1219_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4___lam__0(lean_object* v_kRef_1220_, lean_object* v_head_1221_, lean_object* v_tail_1222_, lean_object* v_newV_1223_, lean_object* v_v_x3f_1224_){
_start:
{
if (lean_obj_tag(v_v_x3f_1224_) == 1)
{
lean_object* v_val_1225_; 
v_val_1225_ = lean_ctor_get(v_v_x3f_1224_, 0);
lean_inc(v_val_1225_);
lean_dec_ref_known(v_v_x3f_1224_, 1);
switch(lean_obj_tag(v_val_1225_))
{
case 5:
{
lean_object* v_ref_1226_; lean_object* v_xs_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
v_ref_1226_ = lean_ctor_get(v_val_1225_, 0);
v_xs_1227_ = lean_ctor_get(v_val_1225_, 1);
v___x_1228_ = lean_array_get_size(v_xs_1227_);
v___x_1229_ = lean_unsigned_to_nat(1u);
v___x_1230_ = lean_nat_sub(v___x_1228_, v___x_1229_);
v___x_1231_ = lean_nat_dec_lt(v___x_1230_, v___x_1228_);
if (v___x_1231_ == 0)
{
lean_dec(v___x_1230_);
lean_dec_ref(v_newV_1223_);
lean_dec(v_tail_1222_);
lean_dec(v_head_1221_);
lean_dec(v_kRef_1220_);
return v_val_1225_;
}
else
{
lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1257_; 
lean_inc_ref(v_xs_1227_);
lean_inc(v_ref_1226_);
v_isSharedCheck_1257_ = !lean_is_exclusive(v_val_1225_);
if (v_isSharedCheck_1257_ == 0)
{
lean_object* v_unused_1258_; lean_object* v_unused_1259_; 
v_unused_1258_ = lean_ctor_get(v_val_1225_, 1);
lean_dec(v_unused_1258_);
v_unused_1259_ = lean_ctor_get(v_val_1225_, 0);
lean_dec(v_unused_1259_);
v___x_1233_ = v_val_1225_;
v_isShared_1234_ = v_isSharedCheck_1257_;
goto v_resetjp_1232_;
}
else
{
lean_dec(v_val_1225_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1257_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v_xs_1235_; lean_object* v_v_1236_; lean_object* v___x_1237_; lean_object* v_xs_x27_1238_; lean_object* v___y_1240_; 
v_xs_1235_ = lean_ensure_exclusive_array(v_xs_1227_);
v_v_1236_ = lean_array_fget_borrowed(v_xs_1235_, v___x_1230_);
v___x_1237_ = lean_box(0);
v_xs_x27_1238_ = lean_array_fset_exclusive_no_dec(v_xs_1235_, v___x_1230_, v___x_1237_);
if (lean_obj_tag(v_v_1236_) == 6)
{
lean_object* v_ref_1245_; lean_object* v_xs_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1254_; 
v_ref_1245_ = lean_ctor_get(v_v_1236_, 0);
v_xs_1246_ = lean_ctor_get(v_v_1236_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_v_1236_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1248_ = v_v_1236_;
v_isShared_1249_ = v_isSharedCheck_1254_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_xs_1246_);
lean_inc(v_ref_1245_);
lean_dec(v_v_1236_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1254_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1250_; lean_object* v___x_1252_; 
v___x_1250_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v_xs_1246_, v_kRef_1220_, v_head_1221_, v_tail_1222_, v_newV_1223_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set(v___x_1248_, 1, v___x_1250_);
v___x_1252_ = v___x_1248_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_ref_1245_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v___x_1250_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
v___y_1240_ = v___x_1252_;
goto v___jp_1239_;
}
}
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
lean_dec(v_v_1236_);
lean_dec_ref(v_newV_1223_);
lean_dec(v_tail_1222_);
lean_dec(v_head_1221_);
v___x_1255_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
v___x_1256_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1256_, 0, v_kRef_1220_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
v___y_1240_ = v___x_1256_;
goto v___jp_1239_;
}
v___jp_1239_:
{
lean_object* v___x_1241_; lean_object* v___x_1243_; 
v___x_1241_ = lean_array_fset(v_xs_x27_1238_, v___x_1230_, v___y_1240_);
lean_dec(v___x_1230_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set(v___x_1233_, 1, v___x_1241_);
v___x_1243_ = v___x_1233_;
goto v_reusejp_1242_;
}
else
{
lean_object* v_reuseFailAlloc_1244_; 
v_reuseFailAlloc_1244_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1244_, 0, v_ref_1226_);
lean_ctor_set(v_reuseFailAlloc_1244_, 1, v___x_1241_);
v___x_1243_ = v_reuseFailAlloc_1244_;
goto v_reusejp_1242_;
}
v_reusejp_1242_:
{
return v___x_1243_;
}
}
}
}
}
case 6:
{
lean_object* v_ref_1260_; lean_object* v_xs_1261_; lean_object* v___x_1263_; uint8_t v_isShared_1264_; uint8_t v_isSharedCheck_1269_; 
v_ref_1260_ = lean_ctor_get(v_val_1225_, 0);
v_xs_1261_ = lean_ctor_get(v_val_1225_, 1);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_val_1225_);
if (v_isSharedCheck_1269_ == 0)
{
v___x_1263_ = v_val_1225_;
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
else
{
lean_inc(v_xs_1261_);
lean_inc(v_ref_1260_);
lean_dec(v_val_1225_);
v___x_1263_ = lean_box(0);
v_isShared_1264_ = v_isSharedCheck_1269_;
goto v_resetjp_1262_;
}
v_resetjp_1262_:
{
lean_object* v___x_1265_; lean_object* v___x_1267_; 
v___x_1265_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v_xs_1261_, v_kRef_1220_, v_head_1221_, v_tail_1222_, v_newV_1223_);
if (v_isShared_1264_ == 0)
{
lean_ctor_set(v___x_1263_, 1, v___x_1265_);
v___x_1267_ = v___x_1263_;
goto v_reusejp_1266_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_ref_1260_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v___x_1265_);
v___x_1267_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1266_;
}
v_reusejp_1266_:
{
return v___x_1267_;
}
}
}
default: 
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec(v_val_1225_);
v___x_1270_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
lean_inc(v_kRef_1220_);
v___x_1271_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v___x_1270_, v_kRef_1220_, v_head_1221_, v_tail_1222_, v_newV_1223_);
v___x_1272_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1272_, 0, v_kRef_1220_);
lean_ctor_set(v___x_1272_, 1, v___x_1271_);
return v___x_1272_;
}
}
}
else
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
lean_dec(v_v_x3f_1224_);
v___x_1273_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
lean_inc(v_kRef_1220_);
v___x_1274_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v___x_1273_, v_kRef_1220_, v_head_1221_, v_tail_1222_, v_newV_1223_);
v___x_1275_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1275_, 0, v_kRef_1220_);
lean_ctor_set(v___x_1275_, 1, v___x_1274_);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4(lean_object* v_kRef_1276_, lean_object* v_head_1277_, lean_object* v_tail_1278_, lean_object* v_newV_1279_, lean_object* v_k_1280_, lean_object* v_t_1281_){
_start:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1282_ = ((lean_object*)(l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3___closed__0));
lean_inc_ref(v_t_1281_);
lean_inc(v_k_1280_);
v___x_1283_ = l_Lake_Toml_RBDict_findIdx_x3f___redArg(v___x_1282_, v_k_1280_, v_t_1281_);
if (lean_obj_tag(v___x_1283_) == 1)
{
lean_object* v_val_1284_; lean_object* v___x_1286_; uint8_t v_isShared_1287_; uint8_t v_isSharedCheck_1319_; 
lean_dec(v_k_1280_);
v_val_1284_ = lean_ctor_get(v___x_1283_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v___x_1283_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1286_ = v___x_1283_;
v_isShared_1287_ = v_isSharedCheck_1319_;
goto v_resetjp_1285_;
}
else
{
lean_inc(v_val_1284_);
lean_dec(v___x_1283_);
v___x_1286_ = lean_box(0);
v_isShared_1287_ = v_isSharedCheck_1319_;
goto v_resetjp_1285_;
}
v_resetjp_1285_:
{
lean_object* v_items_1288_; lean_object* v_indices_1289_; lean_object* v___x_1291_; uint8_t v_isShared_1292_; uint8_t v_isSharedCheck_1318_; 
v_items_1288_ = lean_ctor_get(v_t_1281_, 0);
v_indices_1289_ = lean_ctor_get(v_t_1281_, 1);
v_isSharedCheck_1318_ = !lean_is_exclusive(v_t_1281_);
if (v_isSharedCheck_1318_ == 0)
{
v___x_1291_ = v_t_1281_;
v_isShared_1292_ = v_isSharedCheck_1318_;
goto v_resetjp_1290_;
}
else
{
lean_inc(v_indices_1289_);
lean_inc(v_items_1288_);
lean_dec(v_t_1281_);
v___x_1291_ = lean_box(0);
v_isShared_1292_ = v_isSharedCheck_1318_;
goto v_resetjp_1290_;
}
v_resetjp_1290_:
{
lean_object* v___x_1293_; uint8_t v___x_1294_; 
v___x_1293_ = lean_array_get_size(v_items_1288_);
v___x_1294_ = lean_nat_dec_lt(v_val_1284_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1296_; 
lean_del_object(v___x_1286_);
lean_dec(v_val_1284_);
lean_dec_ref(v_newV_1279_);
lean_dec(v_tail_1278_);
lean_dec(v_head_1277_);
lean_dec(v_kRef_1276_);
if (v_isShared_1292_ == 0)
{
v___x_1296_ = v___x_1291_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v_items_1288_);
lean_ctor_set(v_reuseFailAlloc_1297_, 1, v_indices_1289_);
v___x_1296_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
return v___x_1296_;
}
}
else
{
lean_object* v_v_1298_; lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1317_; 
v_v_1298_ = lean_array_fget(v_items_1288_, v_val_1284_);
v_fst_1299_ = lean_ctor_get(v_v_1298_, 0);
v_snd_1300_ = lean_ctor_get(v_v_1298_, 1);
v_isSharedCheck_1317_ = !lean_is_exclusive(v_v_1298_);
if (v_isSharedCheck_1317_ == 0)
{
v___x_1302_ = v_v_1298_;
v_isShared_1303_ = v_isSharedCheck_1317_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snd_1300_);
lean_inc(v_fst_1299_);
lean_dec(v_v_1298_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1317_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v_xs_x27_1305_; lean_object* v___x_1307_; 
v___x_1304_ = lean_box(0);
v_xs_x27_1305_ = lean_array_fset(v_items_1288_, v_val_1284_, v___x_1304_);
if (v_isShared_1287_ == 0)
{
lean_ctor_set(v___x_1286_, 0, v_snd_1300_);
v___x_1307_ = v___x_1286_;
goto v_reusejp_1306_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_snd_1300_);
v___x_1307_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1306_;
}
v_reusejp_1306_:
{
lean_object* v___x_1308_; lean_object* v___x_1310_; 
v___x_1308_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4___lam__0(v_kRef_1276_, v_head_1277_, v_tail_1278_, v_newV_1279_, v___x_1307_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 1, v___x_1308_);
v___x_1310_ = v___x_1302_;
goto v_reusejp_1309_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_fst_1299_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v___x_1308_);
v___x_1310_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1309_;
}
v_reusejp_1309_:
{
lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1311_ = lean_array_fset(v_xs_x27_1305_, v_val_1284_, v___x_1310_);
lean_dec(v_val_1284_);
if (v_isShared_1292_ == 0)
{
lean_ctor_set(v___x_1291_, 0, v___x_1311_);
v___x_1313_ = v___x_1291_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1314_; 
v_reuseFailAlloc_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1314_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1314_, 1, v_indices_1289_);
v___x_1313_ = v_reuseFailAlloc_1314_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
return v___x_1313_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
lean_dec(v___x_1283_);
v___x_1320_ = lean_box(0);
v___x_1321_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4___lam__0(v_kRef_1276_, v_head_1277_, v_tail_1278_, v_newV_1279_, v___x_1320_);
v___x_1322_ = l_Lake_Toml_RBDict_push___redArg(v___x_1282_, v_k_1280_, v___x_1321_, v_t_1281_);
return v___x_1322_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(lean_object* v_t_1323_, lean_object* v_kRef_1324_, lean_object* v_k_1325_, lean_object* v_ks_1326_, lean_object* v_newV_1327_){
_start:
{
if (!lean_is_scalar(v_ks_1326_))
{
lean_object* v_head_1329_; lean_object* v_tail_1330_; lean_object* v___x_1331_; 
v_head_1329_ = lean_ctor_get(v_ks_1326_, 0);
lean_inc(v_head_1329_);
v_tail_1330_ = lean_ctor_get(v_ks_1326_, 1);
lean_inc(v_tail_1330_);
lean_dec_ref_known(v_ks_1326_, 2);
v___x_1331_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__4(v_kRef_1324_, v_head_1329_, v_tail_1330_, v_newV_1327_, v_k_1325_, v_t_1323_);
return v___x_1331_;
}
else
{
lean_object* v___x_1328_; 
lean_dec(v_kRef_1324_);
v___x_1328_ = l_Lake_Toml_RBDict_alter___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert_spec__3(v_newV_1327_, v_k_1325_, v_t_1323_);
return v___x_1328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1___boxed(lean_object* v_sz_1332_, lean_object* v_i_1333_, lean_object* v_bs_1334_){
_start:
{
size_t v_sz_boxed_1335_; size_t v_i_boxed_1336_; lean_object* v_res_1337_; 
v_sz_boxed_1335_ = lean_unbox_usize(v_sz_1332_);
lean_dec(v_sz_1332_);
v_i_boxed_1336_ = lean_unbox_usize(v_i_1333_);
lean_dec(v_i_1333_);
v_res_1337_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__1(v_sz_boxed_1335_, v_i_boxed_1336_, v_bs_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0___boxed(lean_object* v_ref_1338_, lean_object* v_as_1339_, lean_object* v_i_1340_, lean_object* v_stop_1341_, lean_object* v_b_1342_){
_start:
{
size_t v_i_boxed_1343_; size_t v_stop_boxed_1344_; lean_object* v_res_1345_; 
v_i_boxed_1343_ = lean_unbox_usize(v_i_1340_);
lean_dec(v_i_1340_);
v_stop_boxed_1344_ = lean_unbox_usize(v_stop_1341_);
lean_dec(v_stop_1341_);
v_res_1345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_simpVal_spec__0(v_ref_1338_, v_as_1339_, v_i_boxed_1343_, v_stop_boxed_1344_, v_b_1342_);
lean_dec_ref(v_as_1339_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0(lean_object* v_as_1346_, size_t v_i_1347_, size_t v_stop_1348_, lean_object* v_b_1349_){
_start:
{
lean_object* v___y_1351_; uint8_t v___x_1355_; 
v___x_1355_ = lean_usize_dec_eq(v_i_1347_, v_stop_1348_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v_ref_1357_; lean_object* v_key_1358_; lean_object* v_val_1359_; lean_object* v___x_1360_; 
v___x_1356_ = lean_array_uget_borrowed(v_as_1346_, v_i_1347_);
v_ref_1357_ = lean_ctor_get(v___x_1356_, 0);
v_key_1358_ = lean_ctor_get(v___x_1356_, 1);
v_val_1359_ = lean_ctor_get(v___x_1356_, 2);
lean_inc(v_key_1358_);
v___x_1360_ = l_Lean_Name_components(v_key_1358_);
if (!lean_is_scalar(v___x_1360_))
{
lean_object* v_head_1361_; lean_object* v_tail_1362_; lean_object* v___x_1363_; 
v_head_1361_ = lean_ctor_get(v___x_1360_, 0);
lean_inc(v_head_1361_);
v_tail_1362_ = lean_ctor_get(v___x_1360_, 1);
lean_inc(v_tail_1362_);
lean_dec_ref_known(v___x_1360_, 2);
lean_inc_ref(v_val_1359_);
lean_inc(v_ref_1357_);
v___x_1363_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_insert(v_b_1349_, v_ref_1357_, v_head_1361_, v_tail_1362_, v_val_1359_);
v___y_1351_ = v___x_1363_;
goto v___jp_1350_;
}
else
{
v___y_1351_ = v_b_1349_;
goto v___jp_1350_;
}
}
else
{
return v_b_1349_;
}
v___jp_1350_:
{
size_t v___x_1352_; size_t v___x_1353_; 
v___x_1352_ = ((size_t)1ULL);
v___x_1353_ = lean_usize_add(v_i_1347_, v___x_1352_);
v_i_1347_ = v___x_1353_;
v_b_1349_ = v___y_1351_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0___boxed(lean_object* v_as_1364_, lean_object* v_i_1365_, lean_object* v_stop_1366_, lean_object* v_b_1367_){
_start:
{
size_t v_i_boxed_1368_; size_t v_stop_boxed_1369_; lean_object* v_res_1370_; 
v_i_boxed_1368_ = lean_unbox_usize(v_i_1365_);
lean_dec(v_i_1365_);
v_stop_boxed_1369_ = lean_unbox_usize(v_stop_1366_);
lean_dec(v_stop_1366_);
v_res_1370_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0(v_as_1364_, v_i_boxed_1368_, v_stop_boxed_1369_, v_b_1367_);
lean_dec_ref(v_as_1364_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable(lean_object* v_items_1371_){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; uint8_t v___x_1375_; 
v___x_1372_ = lean_obj_once(&l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0, &l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0_once, _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__0);
v___x_1373_ = lean_unsigned_to_nat(0u);
v___x_1374_ = lean_array_get_size(v_items_1371_);
v___x_1375_ = lean_nat_dec_lt(v___x_1373_, v___x_1374_);
if (v___x_1375_ == 0)
{
return v___x_1372_;
}
else
{
size_t v___x_1376_; size_t v___x_1377_; lean_object* v___x_1378_; 
v___x_1376_ = ((size_t)0ULL);
v___x_1377_ = lean_usize_of_nat(v___x_1374_);
v___x_1378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable_spec__0(v_items_1371_, v___x_1376_, v___x_1377_, v___x_1372_);
return v___x_1378_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable___boxed(lean_object* v_items_1379_){
_start:
{
lean_object* v_res_1380_; 
v_res_1380_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable(v_items_1379_);
lean_dec_ref(v_items_1379_);
return v_res_1380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_TomlElabM_run(lean_object* v_x_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = ((lean_object*)(l_Lake_Toml_instInhabitedElabState_default___closed__1));
lean_inc(v_a_1383_);
lean_inc_ref(v_a_1382_);
v___x_1386_ = lean_apply_4(v_x_1381_, v___x_1385_, v_a_1382_, v_a_1383_, lean_box(0));
if (lean_ptr_tag(v___x_1386_) == 0)
{
lean_object* v_a_1387_; lean_object* v_snd_1388_; lean_object* v_items_1389_; lean_object* v___x_1390_; uint8_t v_tag_1391_; 
v_a_1387_ = lean_ctor_get(v___x_1386_, 0);
lean_inc(v_a_1387_);
lean_dec_ref_known(v___x_1386_, 1);
v_snd_1388_ = lean_ctor_get(v_a_1387_, 1);
lean_inc(v_snd_1388_);
lean_dec(v_a_1387_);
v_items_1389_ = lean_ctor_get(v_snd_1388_, 5);
lean_inc_ref(v_items_1389_);
lean_dec(v_snd_1388_);
v___x_1390_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable(v_items_1389_);
lean_dec_ref(v_items_1389_);
v_tag_1391_ = 0;
struct lean_results_1 _res = {v___x_1390_, v_tag_1391_};
return _res;
}
else
{
lean_object* v_a_1392_; uint8_t v_tag_1393_; 
v_a_1392_ = lean_ctor_get(v___x_1386_, 0);
lean_inc(v_a_1392_);
lean_dec_ref_known(v___x_1386_, 1);
v_tag_1393_ = 1;
struct lean_results_1 _res = {v_a_1392_, v_tag_1393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_TomlElabM_run___boxed(lean_object* v_x_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_){
_start:
{
lean_object* v_res_1398_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_TomlElabM_run(v_x_1394_, v_a_1395_, v_a_1396_);
v_res_1398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1398_, 0, _res.v0);
}
lean_dec(v_a_1396_);
lean_dec_ref(v_a_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0(uint8_t v_suppressElabErrors_1407_, lean_object* v_x_1408_){
_start:
{
if (lean_obj_tag(v_x_1408_) == 1)
{
lean_object* v_pre_1409_; 
v_pre_1409_ = lean_ctor_get(v_x_1408_, 0);
switch(lean_obj_tag(v_pre_1409_))
{
case 1:
{
lean_object* v_pre_1410_; 
v_pre_1410_ = lean_ctor_get(v_pre_1409_, 0);
switch(lean_obj_tag(v_pre_1410_))
{
case 0:
{
lean_object* v_str_1411_; lean_object* v_str_1412_; lean_object* v___x_1413_; uint8_t v___x_1414_; 
v_str_1411_ = lean_ctor_get(v_x_1408_, 1);
v_str_1412_ = lean_ctor_get(v_pre_1409_, 1);
v___x_1413_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__0));
v___x_1414_ = lean_string_dec_eq(v_str_1412_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; uint8_t v___x_1416_; 
v___x_1415_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__1));
v___x_1416_ = lean_string_dec_eq(v_str_1412_, v___x_1415_);
if (v___x_1416_ == 0)
{
return v___x_1416_;
}
else
{
lean_object* v___x_1417_; uint8_t v___x_1418_; 
v___x_1417_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__2));
v___x_1418_ = lean_string_dec_eq(v_str_1411_, v___x_1417_);
if (v___x_1418_ == 0)
{
return v___x_1418_;
}
else
{
return v_suppressElabErrors_1407_;
}
}
}
else
{
lean_object* v___x_1419_; uint8_t v___x_1420_; 
v___x_1419_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__3));
v___x_1420_ = lean_string_dec_eq(v_str_1411_, v___x_1419_);
if (v___x_1420_ == 0)
{
return v___x_1420_;
}
else
{
return v_suppressElabErrors_1407_;
}
}
}
case 1:
{
lean_object* v_pre_1421_; 
v_pre_1421_ = lean_ctor_get(v_pre_1410_, 0);
if (lean_obj_tag(v_pre_1421_) == 0)
{
lean_object* v_str_1422_; lean_object* v_str_1423_; lean_object* v_str_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; 
v_str_1422_ = lean_ctor_get(v_x_1408_, 1);
v_str_1423_ = lean_ctor_get(v_pre_1409_, 1);
v_str_1424_ = lean_ctor_get(v_pre_1410_, 1);
v___x_1425_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__4));
v___x_1426_ = lean_string_dec_eq(v_str_1424_, v___x_1425_);
if (v___x_1426_ == 0)
{
return v___x_1426_;
}
else
{
lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__5));
v___x_1428_ = lean_string_dec_eq(v_str_1423_, v___x_1427_);
if (v___x_1428_ == 0)
{
return v___x_1428_;
}
else
{
lean_object* v___x_1429_; uint8_t v___x_1430_; 
v___x_1429_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__6));
v___x_1430_ = lean_string_dec_eq(v_str_1422_, v___x_1429_);
if (v___x_1430_ == 0)
{
return v___x_1430_;
}
else
{
return v_suppressElabErrors_1407_;
}
}
}
}
else
{
uint8_t v___x_1431_; 
v___x_1431_ = 0;
return v___x_1431_;
}
}
default: 
{
uint8_t v___x_1432_; 
v___x_1432_ = 0;
return v___x_1432_;
}
}
}
case 0:
{
lean_object* v_str_1433_; lean_object* v___x_1434_; uint8_t v___x_1435_; 
v_str_1433_ = lean_ctor_get(v_x_1408_, 1);
v___x_1434_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___closed__7));
v___x_1435_ = lean_string_dec_eq(v_str_1433_, v___x_1434_);
if (v___x_1435_ == 0)
{
return v___x_1435_;
}
else
{
return v_suppressElabErrors_1407_;
}
}
default: 
{
uint8_t v___x_1436_; 
v___x_1436_ = 0;
return v___x_1436_;
}
}
}
else
{
uint8_t v___x_1437_; 
v___x_1437_ = 0;
return v___x_1437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_1438_, lean_object* v_x_1439_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1440_; uint8_t v_res_1441_; lean_object* v_r_1442_; 
v_suppressElabErrors_boxed_1440_ = lean_unbox(v_suppressElabErrors_1438_);
v_res_1441_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0(v_suppressElabErrors_boxed_1440_, v_x_1439_);
lean_dec(v_x_1439_);
v_r_1442_ = lean_box(v_res_1441_);
return v_r_1442_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3(lean_object* v_opts_1443_, lean_object* v_opt_1444_){
_start:
{
lean_object* v_name_1445_; lean_object* v_defValue_1446_; lean_object* v_map_1447_; lean_object* v___x_1448_; 
v_name_1445_ = lean_ctor_get(v_opt_1444_, 0);
v_defValue_1446_ = lean_ctor_get(v_opt_1444_, 1);
v_map_1447_ = lean_ctor_get(v_opts_1443_, 0);
v___x_1448_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1447_, v_name_1445_);
if (!lean_is_scalar(v___x_1448_))
{
lean_object* v_val_1450_; 
v_val_1450_ = lean_ctor_get(v___x_1448_, 0);
lean_inc(v_val_1450_);
lean_dec_ref_known(v___x_1448_, 1);
if (lean_obj_tag(v_val_1450_) == 1)
{
uint8_t v_v_1451_; 
v_v_1451_ = lean_ctor_get_uint8(v_val_1450_, 0);
lean_dec_ref_known(v_val_1450_, 0);
return v_v_1451_;
}
else
{
uint8_t v___x_1452_; 
lean_dec(v_val_1450_);
v___x_1452_ = lean_unbox(v_defValue_1446_);
return v___x_1452_;
}
}
else
{
uint8_t v___x_1449_; 
v___x_1449_ = lean_unbox(v_defValue_1446_);
return v___x_1449_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3___boxed(lean_object* v_opts_1453_, lean_object* v_opt_1454_){
_start:
{
uint8_t v_res_1455_; lean_object* v_r_1456_; 
v_res_1455_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3(v_opts_1453_, v_opt_1454_);
lean_dec_ref(v_opt_1454_);
lean_dec_ref(v_opts_1453_);
v_r_1456_ = lean_box(v_res_1455_);
return v_r_1456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2(lean_object* v_ref_1458_, lean_object* v_msgData_1459_, uint8_t v_severity_1460_, uint8_t v_isSilent_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_){
_start:
{
lean_object* v_a_1467_; uint8_t v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; uint8_t v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v_toCold_1478_; lean_object* v___y_1479_; lean_object* v___y_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; uint8_t v___y_1510_; uint8_t v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; uint8_t v___y_1527_; lean_object* v___y_1528_; lean_object* v___y_1529_; uint8_t v___y_1530_; uint8_t v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; uint8_t v___y_1537_; uint8_t v___y_1538_; uint8_t v___x_1548_; uint8_t v___y_1550_; uint8_t v___x_1556_; 
v___x_1548_ = 2;
v___x_1556_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1460_, v___x_1548_);
if (v___x_1556_ == 0)
{
v___y_1550_ = v___x_1556_;
goto v___jp_1549_;
}
else
{
uint8_t v___x_1557_; 
lean_inc_ref(v_msgData_1459_);
v___x_1557_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1459_);
if (v___x_1557_ == 0)
{
v___y_1550_ = v___x_1557_;
goto v___jp_1549_;
}
else
{
lean_object* v___x_1558_; lean_object* v___x_1559_; uint8_t v_tag_1560_; 
lean_dec_ref(v_msgData_1459_);
v___x_1558_ = lean_box(0);
v___x_1559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
lean_ctor_set(v___x_1559_, 1, v___y_1462_);
v_tag_1560_ = 0;
struct lean_results_1 _res = {v___x_1559_, v_tag_1560_};
return _res;
}
}
v___jp_1466_:
{
lean_object* v___x_1468_; uint8_t v_tag_1469_; 
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v_a_1467_);
lean_ctor_set(v___x_1468_, 1, v___y_1462_);
v_tag_1469_ = 0;
struct lean_results_1 _res = {v___x_1468_, v_tag_1469_};
return _res;
}
v___jp_1470_:
{
lean_object* v_currNamespace_1480_; lean_object* v_openDecls_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v_env_1486_; lean_object* v_nextMacroScope_1487_; lean_object* v_ngen_1488_; lean_object* v_auxDeclNGen_1489_; lean_object* v_traceState_1490_; lean_object* v_cache_1491_; lean_object* v_recordedDeps_1492_; lean_object* v_messages_1493_; lean_object* v_infoState_1494_; lean_object* v_snapshotTasks_1495_; lean_object* v___x_1497_; uint8_t v_isShared_1498_; uint8_t v_isSharedCheck_1505_; 
v_currNamespace_1480_ = lean_ctor_get(v_toCold_1478_, 4);
v_openDecls_1481_ = lean_ctor_get(v_toCold_1478_, 5);
lean_inc(v_openDecls_1481_);
lean_inc(v_currNamespace_1480_);
v___x_1482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1482_, 0, v_currNamespace_1480_);
lean_ctor_set(v___x_1482_, 1, v_openDecls_1481_);
v___x_1483_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1482_);
lean_ctor_set(v___x_1483_, 1, v___y_1477_);
lean_inc_ref(v___y_1473_);
lean_inc_ref(v___y_1472_);
v___x_1484_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1484_, 0, v___y_1472_);
lean_ctor_set(v___x_1484_, 1, v___y_1474_);
lean_ctor_set(v___x_1484_, 2, v___y_1476_);
lean_ctor_set(v___x_1484_, 3, v___y_1473_);
lean_ctor_set(v___x_1484_, 4, v___x_1483_);
lean_ctor_set_uint8(v___x_1484_, sizeof(void*)*5, v___y_1471_);
lean_ctor_set_uint8(v___x_1484_, sizeof(void*)*5 + 1, v___y_1475_);
lean_ctor_set_uint8(v___x_1484_, sizeof(void*)*5 + 2, v_isSilent_1461_);
v___x_1485_ = lean_st_ref_take(v___y_1479_);
v_env_1486_ = lean_ctor_get(v___x_1485_, 0);
v_nextMacroScope_1487_ = lean_ctor_get(v___x_1485_, 1);
v_ngen_1488_ = lean_ctor_get(v___x_1485_, 2);
v_auxDeclNGen_1489_ = lean_ctor_get(v___x_1485_, 3);
v_traceState_1490_ = lean_ctor_get(v___x_1485_, 4);
v_cache_1491_ = lean_ctor_get(v___x_1485_, 5);
v_recordedDeps_1492_ = lean_ctor_get(v___x_1485_, 6);
v_messages_1493_ = lean_ctor_get(v___x_1485_, 7);
v_infoState_1494_ = lean_ctor_get(v___x_1485_, 8);
v_snapshotTasks_1495_ = lean_ctor_get(v___x_1485_, 9);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1485_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1497_ = v___x_1485_;
v_isShared_1498_ = v_isSharedCheck_1505_;
goto v_resetjp_1496_;
}
else
{
lean_inc(v_snapshotTasks_1495_);
lean_inc(v_infoState_1494_);
lean_inc(v_messages_1493_);
lean_inc(v_recordedDeps_1492_);
lean_inc(v_cache_1491_);
lean_inc(v_traceState_1490_);
lean_inc(v_auxDeclNGen_1489_);
lean_inc(v_ngen_1488_);
lean_inc(v_nextMacroScope_1487_);
lean_inc(v_env_1486_);
lean_dec(v___x_1485_);
v___x_1497_ = lean_box(0);
v_isShared_1498_ = v_isSharedCheck_1505_;
goto v_resetjp_1496_;
}
v_resetjp_1496_:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1502_; 
v___x_1499_ = lean_box(0);
v___x_1500_ = l_Lean_MessageLog_add(v___x_1484_, v_messages_1493_);
if (v_isShared_1498_ == 0)
{
lean_ctor_set(v___x_1497_, 7, v___x_1500_);
v___x_1502_ = v___x_1497_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_env_1486_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_nextMacroScope_1487_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v_ngen_1488_);
lean_ctor_set(v_reuseFailAlloc_1504_, 3, v_auxDeclNGen_1489_);
lean_ctor_set(v_reuseFailAlloc_1504_, 4, v_traceState_1490_);
lean_ctor_set(v_reuseFailAlloc_1504_, 5, v_cache_1491_);
lean_ctor_set(v_reuseFailAlloc_1504_, 6, v_recordedDeps_1492_);
lean_ctor_set(v_reuseFailAlloc_1504_, 7, v___x_1500_);
lean_ctor_set(v_reuseFailAlloc_1504_, 8, v_infoState_1494_);
lean_ctor_set(v_reuseFailAlloc_1504_, 9, v_snapshotTasks_1495_);
v___x_1502_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
lean_object* v___x_1503_; 
v___x_1503_ = lean_st_ref_put(v___y_1479_, v___x_1502_);
v_a_1467_ = v___x_1499_;
goto v___jp_1466_;
}
}
}
v___jp_1506_:
{
lean_object* v_fileName_1515_; lean_object* v_fileMap_1516_; lean_object* v___x_1517_; lean_object* v___y_1518_; uint8_t v___y_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v_fileName_1515_ = lean_ctor_get(v___y_1513_, 0);
v_fileMap_1516_ = lean_ctor_get(v___y_1513_, 1);
v___x_1517_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1459_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(v___x_1517_, v___y_1463_, v___y_1464_);
v___y_1518_ = _res.v0;
v___y_1519_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1516_, 2);
v___x_1520_ = l_Lean_FileMap_toPosition(v_fileMap_1516_, v___y_1512_);
lean_dec(v___y_1512_);
v___x_1521_ = l_Lean_FileMap_toPosition(v_fileMap_1516_, v___y_1514_);
lean_dec(v___y_1514_);
v___x_1522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1521_);
v___x_1523_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___closed__0));
if (v___y_1510_ == 0)
{
lean_dec_ref(v___y_1507_);
v___y_1471_ = v___y_1509_;
v___y_1472_ = v_fileName_1515_;
v___y_1473_ = v___x_1523_;
v___y_1474_ = v___x_1520_;
v___y_1475_ = v___y_1511_;
v___y_1476_ = v___x_1522_;
v___y_1477_ = v___y_1518_;
v_toCold_1478_ = v___y_1508_;
v___y_1479_ = v___y_1464_;
goto v___jp_1470_;
}
else
{
uint8_t v___x_1524_; 
lean_inc(v___y_1518_);
v___x_1524_ = l_Lean_MessageData_hasTag(v___y_1507_, v___y_1518_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; 
lean_dec_ref_known(v___x_1522_, 1);
lean_dec_ref(v___x_1520_);
lean_dec(v___y_1518_);
v___x_1525_ = lean_box(0);
v_a_1467_ = v___x_1525_;
goto v___jp_1466_;
}
else
{
v___y_1471_ = v___y_1509_;
v___y_1472_ = v_fileName_1515_;
v___y_1473_ = v___x_1523_;
v___y_1474_ = v___x_1520_;
v___y_1475_ = v___y_1511_;
v___y_1476_ = v___x_1522_;
v___y_1477_ = v___y_1518_;
v_toCold_1478_ = v___y_1508_;
v___y_1479_ = v___y_1464_;
goto v___jp_1470_;
}
}
}
v___jp_1526_:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_Syntax_getTailPos_x3f(v___y_1532_, v___y_1530_);
lean_dec(v___y_1532_);
if (!lean_is_scalar(v___x_1534_))
{
lean_object* v_val_1535_; 
v_val_1535_ = lean_ctor_get(v___x_1534_, 0);
lean_inc(v_val_1535_);
lean_dec_ref_known(v___x_1534_, 1);
v___y_1507_ = v___y_1528_;
v___y_1508_ = v___y_1529_;
v___y_1509_ = v___y_1530_;
v___y_1510_ = v___y_1527_;
v___y_1511_ = v___y_1531_;
v___y_1512_ = v___y_1533_;
v___y_1513_ = v___y_1529_;
v___y_1514_ = v_val_1535_;
goto v___jp_1506_;
}
else
{
lean_inc(v___y_1533_);
v___y_1507_ = v___y_1528_;
v___y_1508_ = v___y_1529_;
v___y_1509_ = v___y_1530_;
v___y_1510_ = v___y_1527_;
v___y_1511_ = v___y_1531_;
v___y_1512_ = v___y_1533_;
v___y_1513_ = v___y_1529_;
v___y_1514_ = v___y_1533_;
goto v___jp_1506_;
}
}
v___jp_1536_:
{
lean_object* v_toCold_1539_; lean_object* v_ref_1540_; uint8_t v_suppressElabErrors_1541_; lean_object* v___x_1542_; lean_object* v___f_1543_; lean_object* v_ref_1544_; lean_object* v___x_1545_; 
v_toCold_1539_ = lean_ctor_get(v___y_1463_, 0);
v_ref_1540_ = lean_ctor_get(v___y_1463_, 2);
v_suppressElabErrors_1541_ = lean_ctor_get_uint8(v___y_1463_, sizeof(void*)*3 + 2);
v___x_1542_ = lean_box(v_suppressElabErrors_1541_);
v___f_1543_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1543_, 0, v___x_1542_);
v_ref_1544_ = l_Lean_replaceRef(v_ref_1458_, v_ref_1540_);
v___x_1545_ = l_Lean_Syntax_getPos_x3f(v_ref_1544_, v___y_1537_);
if (!lean_is_scalar(v___x_1545_))
{
lean_object* v_val_1547_; 
v_val_1547_ = lean_ctor_get(v___x_1545_, 0);
lean_inc(v_val_1547_);
lean_dec_ref_known(v___x_1545_, 1);
v___y_1527_ = v_suppressElabErrors_1541_;
v___y_1528_ = v___f_1543_;
v___y_1529_ = v_toCold_1539_;
v___y_1530_ = v___y_1537_;
v___y_1531_ = v___y_1538_;
v___y_1532_ = v_ref_1544_;
v___y_1533_ = v_val_1547_;
goto v___jp_1526_;
}
else
{
lean_object* v___x_1546_; 
v___x_1546_ = lean_unsigned_to_nat(0u);
v___y_1527_ = v_suppressElabErrors_1541_;
v___y_1528_ = v___f_1543_;
v___y_1529_ = v_toCold_1539_;
v___y_1530_ = v___y_1537_;
v___y_1531_ = v___y_1538_;
v___y_1532_ = v_ref_1544_;
v___y_1533_ = v___x_1546_;
goto v___jp_1526_;
}
}
v___jp_1549_:
{
uint8_t v___x_1551_; uint8_t v___x_1552_; 
v___x_1551_ = 1;
v___x_1552_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1460_, v___x_1551_);
if (v___x_1552_ == 0)
{
v___y_1537_ = v___y_1550_;
v___y_1538_ = v_severity_1460_;
goto v___jp_1536_;
}
else
{
lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; 
v___x_1553_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1463_);
v___x_1554_ = l_Lean_warningAsError;
v___x_1555_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2_spec__3(v___x_1553_, v___x_1554_);
lean_dec_ref(v___x_1553_);
if (v___x_1555_ == 0)
{
v___y_1537_ = v___y_1550_;
v___y_1538_ = v_severity_1460_;
goto v___jp_1536_;
}
else
{
v___y_1537_ = v___y_1550_;
v___y_1538_ = v___x_1548_;
goto v___jp_1536_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2___boxed(lean_object* v_ref_1561_, lean_object* v_msgData_1562_, lean_object* v_severity_1563_, lean_object* v_isSilent_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
uint8_t v_severity_boxed_1569_; uint8_t v_isSilent_boxed_1570_; lean_object* v_res_1571_; 
v_severity_boxed_1569_ = lean_unbox(v_severity_1563_);
v_isSilent_boxed_1570_ = lean_unbox(v_isSilent_1564_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2(v_ref_1561_, v_msgData_1562_, v_severity_boxed_1569_, v_isSilent_boxed_1570_, v___y_1565_, v___y_1566_, v___y_1567_);
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v_ref_1561_);
return v_res_1571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1(lean_object* v_ref_1572_, lean_object* v_msgData_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
uint8_t v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = 2;
v___x_1579_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1_spec__2(v_ref_1572_, v_msgData_1573_, v___x_1578_, v___x_1579_, v___y_1574_, v___y_1575_, v___y_1576_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1___boxed(lean_object* v_ref_1582_, lean_object* v_msgData_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1(v_ref_1582_, v_msgData_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
v_res_1588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1588_, 0, _res.v0);
}
lean_dec(v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec(v_ref_1582_);
return v_res_1588_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2(uint8_t v_recovering_1593_, lean_object* v_as_1594_, size_t v_sz_1595_, size_t v_i_1596_, uint8_t v_b_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_){
_start:
{
lean_object* v_snd_1603_; lean_object* v_snd_1604_; lean_object* v_a_1611_; uint8_t v___x_1623_; 
v___x_1623_ = lean_usize_dec_lt(v_i_1596_, v_sz_1595_);
if (v___x_1623_ == 0)
{
lean_object* v___x_1624_; lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v___x_1624_ = lean_box(v_b_1597_);
v___x_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1624_);
lean_ctor_set(v___x_1625_, 1, v___y_1598_);
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___x_1625_, v_tag_1626_};
return _res;
}
else
{
lean_object* v_a_1627_; lean_object* v___x_1628_; uint8_t v_recovering_1629_; 
v_a_1627_ = lean_array_uget_borrowed(v_as_1594_, v_i_1596_);
v___x_1628_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval___closed__1));
lean_inc(v_a_1627_);
v_recovering_1629_ = l_Lean_Syntax_isOfKind(v_a_1627_, v___x_1628_);
if (v_recovering_1629_ == 0)
{
lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable___closed__2));
lean_inc(v_a_1627_);
v___x_1631_ = l_Lean_Syntax_isOfKind(v_a_1627_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; uint8_t v___x_1633_; 
v___x_1632_ = ((lean_object*)(l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable___closed__1));
lean_inc(v_a_1627_);
v___x_1633_ = l_Lean_Syntax_isOfKind(v_a_1627_, v___x_1632_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v___x_1634_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___closed__1));
lean_inc_ref(v___y_1598_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1(v_a_1627_, v___x_1634_, v___y_1598_, v___y_1599_, v___y_1600_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
lean_object* v_snd_1637_; lean_object* v___x_1638_; 
lean_dec_ref(v___y_1598_);
v_snd_1637_ = lean_ctor_get(v___y_1635_, 1);
lean_inc(v_snd_1637_);
lean_dec(v___y_1635_);
v___x_1638_ = lean_box(v_b_1597_);
v_snd_1603_ = v___x_1638_;
v_snd_1604_ = v_snd_1637_;
goto v___jp_1602_;
}
else
{
v_a_1611_ = v___y_1635_;
goto v___jp_1610_;
}
}
else
{
lean_object* v___y_1639_; uint8_t v___y_1640_; 
lean_inc_ref(v___y_1598_);
lean_inc(v_a_1627_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabArrayTable(v_a_1627_, v___y_1598_, v___y_1599_, v___y_1600_);
v___y_1639_ = _res.v0;
v___y_1640_ = _res.v1;
}
if (v___y_1640_ == 0)
{
lean_object* v_snd_1641_; lean_object* v___x_1642_; 
lean_dec_ref(v___y_1598_);
v_snd_1641_ = lean_ctor_get(v___y_1639_, 1);
lean_inc(v_snd_1641_);
lean_dec(v___y_1639_);
v___x_1642_ = lean_box(v_recovering_1629_);
v_snd_1603_ = v___x_1642_;
v_snd_1604_ = v_snd_1641_;
goto v___jp_1602_;
}
else
{
v_a_1611_ = v___y_1639_;
goto v___jp_1610_;
}
}
}
else
{
lean_object* v___y_1643_; uint8_t v___y_1644_; 
lean_inc_ref(v___y_1598_);
lean_inc(v_a_1627_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabStdTable(v_a_1627_, v___y_1598_, v___y_1599_, v___y_1600_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
lean_object* v_snd_1645_; lean_object* v___x_1646_; 
lean_dec_ref(v___y_1598_);
v_snd_1645_ = lean_ctor_get(v___y_1643_, 1);
lean_inc(v_snd_1645_);
lean_dec(v___y_1643_);
v___x_1646_ = lean_box(v_recovering_1629_);
v_snd_1603_ = v___x_1646_;
v_snd_1604_ = v_snd_1645_;
goto v___jp_1602_;
}
else
{
v_a_1611_ = v___y_1643_;
goto v___jp_1610_;
}
}
}
else
{
if (v_b_1597_ == 0)
{
lean_object* v___y_1647_; uint8_t v___y_1648_; 
lean_inc_ref(v___y_1598_);
lean_inc(v_a_1627_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabKeyval(v_a_1627_, v___y_1598_, v___y_1599_, v___y_1600_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v_snd_1649_; lean_object* v___x_1650_; 
lean_dec_ref(v___y_1598_);
v_snd_1649_ = lean_ctor_get(v___y_1647_, 1);
lean_inc(v_snd_1649_);
lean_dec(v___y_1647_);
v___x_1650_ = lean_box(v_b_1597_);
v_snd_1603_ = v___x_1650_;
v_snd_1604_ = v_snd_1649_;
goto v___jp_1602_;
}
else
{
v_a_1611_ = v___y_1647_;
goto v___jp_1610_;
}
}
else
{
lean_object* v___x_1651_; 
v___x_1651_ = lean_box(v_b_1597_);
v_snd_1603_ = v___x_1651_;
v_snd_1604_ = v___y_1598_;
goto v___jp_1602_;
}
}
}
v___jp_1602_:
{
size_t v___x_1605_; size_t v___x_1606_; uint8_t v___x_1607_; 
v___x_1605_ = ((size_t)1ULL);
v___x_1606_ = lean_usize_add(v_i_1596_, v___x_1605_);
v___x_1607_ = lean_unbox(v_snd_1603_);
lean_dec(v_snd_1603_);
v_i_1596_ = v___x_1606_;
v_b_1597_ = v___x_1607_;
v___y_1598_ = v_snd_1604_;
goto _start;
}
v___jp_1610_:
{
uint8_t v___x_1612_; 
v___x_1612_ = l_Lean_Exception_isInterrupt(v_a_1611_);
if (v___x_1612_ == 0)
{
uint8_t v___x_1613_; 
lean_inc_ref(v_a_1611_);
v___x_1613_ = l_Lean_Exception_isRuntime(v_a_1611_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___y_1616_; uint8_t v___y_1617_; 
v___x_1614_ = l_Lean_Exception_getRef(v_a_1611_);
v___x_1615_ = l_Lean_Exception_toMessageData(v_a_1611_);
lean_dec_ref(v_a_1611_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lake_Toml_elabToml_spec__1(v___x_1614_, v___x_1615_, v___y_1598_, v___y_1599_, v___y_1600_);
v___y_1616_ = _res.v0;
v___y_1617_ = _res.v1;
}
lean_dec(v___x_1614_);
if (v___y_1617_ == 0)
{
lean_object* v_snd_1618_; lean_object* v___x_1619_; 
v_snd_1618_ = lean_ctor_get(v___y_1616_, 1);
lean_inc(v_snd_1618_);
lean_dec(v___y_1616_);
v___x_1619_ = lean_box(v_recovering_1593_);
v_snd_1603_ = v___x_1619_;
v_snd_1604_ = v_snd_1618_;
goto v___jp_1602_;
}
else
{
uint8_t v_tag_1620_; 
v_tag_1620_ = 1;
struct lean_results_1 _res = {v___y_1616_, v_tag_1620_};
return _res;
}
}
else
{
uint8_t v_tag_1621_; 
lean_dec_ref(v___y_1598_);
v_tag_1621_ = 1;
struct lean_results_1 _res = {v_a_1611_, v_tag_1621_};
return _res;
}
}
else
{
uint8_t v_tag_1622_; 
lean_dec_ref(v___y_1598_);
v_tag_1622_ = 1;
struct lean_results_1 _res = {v_a_1611_, v_tag_1622_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2___boxed(lean_object* v_recovering_1652_, lean_object* v_as_1653_, lean_object* v_sz_1654_, lean_object* v_i_1655_, lean_object* v_b_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_){
_start:
{
uint8_t v_recovering_boxed_1661_; size_t v_sz_boxed_1662_; size_t v_i_boxed_1663_; uint8_t v_b_boxed_1664_; lean_object* v_res_1665_; 
v_recovering_boxed_1661_ = lean_unbox(v_recovering_1652_);
v_sz_boxed_1662_ = lean_unbox_usize(v_sz_1654_);
lean_dec(v_sz_1654_);
v_i_boxed_1663_ = lean_unbox_usize(v_i_1655_);
lean_dec(v_i_1655_);
v_b_boxed_1664_ = lean_unbox(v_b_1656_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2(v_recovering_boxed_1661_, v_as_1653_, v_sz_boxed_1662_, v_i_boxed_1663_, v_b_boxed_1664_, v___y_1657_, v___y_1658_, v___y_1659_);
v_res_1665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1665_, 0, _res.v0);
}
lean_dec(v___y_1659_);
lean_dec_ref(v___y_1658_);
lean_dec_ref(v_as_1653_);
return v_res_1665_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg(lean_object* v_msg_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
lean_object* v_ref_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; lean_object* v___x_1673_; uint8_t v_tag_1674_; 
v_ref_1670_ = lean_ctor_get(v___y_1667_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Expression_0__Lake_Toml_elabSubKeys_spec__0_spec__0_spec__1(v_msg_1666_, v___y_1667_, v___y_1668_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
lean_inc(v_ref_1670_);
v___x_1673_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1673_, 0, v_ref_1670_);
lean_ctor_set(v___x_1673_, 1, v___y_1671_);
v_tag_1674_ = 1;
struct lean_results_1 _res = {v___x_1673_, v_tag_1674_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg(v_msg_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(lean_object* v_ref_1680_, lean_object* v_msg_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v_toCold_1685_; lean_object* v_currRecDepth_1686_; lean_object* v_ref_1687_; uint16_t v_optionFlags_1688_; uint8_t v_suppressElabErrors_1689_; uint8_t v_checkDeprecated_1690_; uint8_t v_isRecordingDeps_1691_; lean_object* v_ref_1692_; lean_object* v___x_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v_toCold_1685_ = lean_ctor_get(v___y_1682_, 0);
v_currRecDepth_1686_ = lean_ctor_get(v___y_1682_, 1);
v_ref_1687_ = lean_ctor_get(v___y_1682_, 2);
v_optionFlags_1688_ = lean_ctor_get_uint16(v___y_1682_, sizeof(void*)*3);
v_suppressElabErrors_1689_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 2);
v_checkDeprecated_1690_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1691_ = lean_ctor_get_uint8(v___y_1682_, sizeof(void*)*3 + 4);
v_ref_1692_ = l_Lean_replaceRef(v_ref_1680_, v_ref_1687_);
lean_inc(v_currRecDepth_1686_);
lean_inc_ref(v_toCold_1685_);
v___x_1693_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1693_, 0, v_toCold_1685_);
lean_ctor_set(v___x_1693_, 1, v_currRecDepth_1686_);
lean_ctor_set(v___x_1693_, 2, v_ref_1692_);
lean_ctor_set_uint16(v___x_1693_, sizeof(void*)*3, v_optionFlags_1688_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 2, v_suppressElabErrors_1689_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 3, v_checkDeprecated_1690_);
lean_ctor_set_uint8(v___x_1693_, sizeof(void*)*3 + 4, v_isRecordingDeps_1691_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg(v_msg_1681_, v___x_1693_, v___y_1683_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
lean_dec_ref_known(v___x_1693_, 3);
struct lean_results_1 _res = {v___y_1694_, v___y_1695_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg___boxed(lean_object* v_ref_1696_, lean_object* v_msg_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v_res_1701_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(v_ref_1696_, v_msg_1697_, v___y_1698_, v___y_1699_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v___y_1699_);
lean_dec_ref(v___y_1698_);
lean_dec(v_ref_1696_);
return v_res_1701_;
}
}
static lean_object* _init_l_Lake_Toml_elabToml___closed__3(void){
_start:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = ((lean_object*)(l_Lake_Toml_elabToml___closed__2));
v___x_1709_ = l_Lean_stringToMessageData(v___x_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabToml(lean_object* v_x_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_){
_start:
{
lean_object* v___x_1718_; uint8_t v___x_1719_; 
v___x_1718_ = ((lean_object*)(l_Lake_Toml_elabToml___closed__1));
lean_inc(v_x_1714_);
v___x_1719_ = l_Lean_Syntax_isOfKind(v_x_1714_, v___x_1718_);
if (v___x_1719_ == 0)
{
lean_object* v___x_1720_; lean_object* v___y_1721_; uint8_t v___y_1722_; 
v___x_1720_ = lean_obj_once(&l_Lake_Toml_elabToml___closed__3, &l_Lake_Toml_elabToml___closed__3_once, _init_l_Lake_Toml_elabToml___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(v_x_1714_, v___x_1720_, v_a_1715_, v_a_1716_);
v___y_1721_ = _res.v0;
v___y_1722_ = _res.v1;
}
lean_dec(v_x_1714_);
struct lean_results_1 _res = {v___y_1721_, v___y_1722_};
return _res;
}
else
{
lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v_recovering_1726_; 
v___x_1723_ = lean_unsigned_to_nat(0u);
v___x_1724_ = l_Lean_Syntax_getArg(v_x_1714_, v___x_1723_);
v___x_1725_ = ((lean_object*)(l_Lake_Toml_elabToml___closed__4));
v_recovering_1726_ = l_Lean_Syntax_isOfKind(v___x_1724_, v___x_1725_);
if (v_recovering_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___y_1728_; uint8_t v___y_1729_; 
v___x_1727_ = lean_obj_once(&l_Lake_Toml_elabToml___closed__3, &l_Lake_Toml_elabToml___closed__3_once, _init_l_Lake_Toml_elabToml___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(v_x_1714_, v___x_1727_, v_a_1715_, v_a_1716_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
lean_dec(v_x_1714_);
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v_xs_1732_; uint8_t v_recovering_1733_; lean_object* v___x_1734_; size_t v_sz_1735_; size_t v___x_1736_; lean_object* v___x_1737_; lean_object* v___y_1738_; uint8_t v___y_1739_; 
v___x_1730_ = lean_unsigned_to_nat(1u);
v___x_1731_ = l_Lean_Syntax_getArg(v_x_1714_, v___x_1730_);
lean_dec(v_x_1714_);
v_xs_1732_ = l_Lean_Syntax_getArgs(v___x_1731_);
lean_dec(v___x_1731_);
v_recovering_1733_ = 0;
v___x_1734_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_xs_1732_);
lean_dec_ref(v_xs_1732_);
v_sz_1735_ = lean_array_size(v___x_1734_);
v___x_1736_ = ((size_t)0ULL);
v___x_1737_ = ((lean_object*)(l_Lake_Toml_instInhabitedElabState_default___closed__1));
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Toml_elabToml_spec__2(v_recovering_1726_, v___x_1734_, v_sz_1735_, v___x_1736_, v_recovering_1733_, v___x_1737_, v_a_1715_, v_a_1716_);
v___y_1738_ = _res.v0;
v___y_1739_ = _res.v1;
}
lean_dec_ref(v___x_1734_);
if (v___y_1739_ == 0)
{
lean_object* v_snd_1740_; lean_object* v_items_1741_; lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v_snd_1740_ = lean_ctor_get(v___y_1738_, 1);
lean_inc(v_snd_1740_);
lean_dec(v___y_1738_);
v_items_1741_ = lean_ctor_get(v_snd_1740_, 5);
lean_inc_ref(v_items_1741_);
lean_dec(v_snd_1740_);
v___x_1742_ = l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_mkSimpleTable(v_items_1741_);
lean_dec_ref(v_items_1741_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___x_1742_, v_tag_1743_};
return _res;
}
else
{
uint8_t v_tag_1744_; 
v_tag_1744_ = 1;
struct lean_results_1 _res = {v___y_1738_, v_tag_1744_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_elabToml___boxed(lean_object* v_x_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_){
_start:
{
lean_object* v_res_1749_; 
{
struct lean_results_1 _res = l_Lake_Toml_elabToml(v_x_1745_, v_a_1746_, v_a_1747_);
v_res_1749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1749_, 0, _res.v0);
}
lean_dec(v_a_1747_);
lean_dec_ref(v_a_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0(lean_object* v_00_u03b1_1750_, lean_object* v_ref_1751_, lean_object* v_msg_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_){
_start:
{
return l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___redArg(v_ref_1751_, v_msg_1752_, v___y_1753_, v___y_1754_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0___boxed(lean_object* v_00_u03b1_1758_, lean_object* v_ref_1759_, lean_object* v_msg_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0(v_00_u03b1_1758_, v_ref_1759_, v_msg_1760_, v___y_1761_, v___y_1762_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v_ref_1759_);
return v_res_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0(lean_object* v_00_u03b1_1765_, lean_object* v_msg_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___redArg(v_msg_1766_, v___y_1767_, v___y_1768_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1772_, lean_object* v_msg_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lake_Toml_elabToml_spec__0_spec__0(v_00_u03b1_1772_, v_msg_1773_, v___y_1774_, v___y_1775_);
v_res_1777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1777_, 0, _res.v0);
}
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
return v_res_1777_;
}
}
lean_object* runtime_initialize_Lake_Toml_Elab_Value(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Toml_Elab_Expression(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Toml_Elab_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Toml_instInhabitedKeyTy_default = _init_l_Lake_Toml_instInhabitedKeyTy_default();
l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedKeyTy = _init_l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedKeyTy();
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lake_Toml_Grammar(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Toml_Elab_Expression(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Toml_Elab_Value(uint8_t builtin);
lean_object* initialize_Lake_Toml_Grammar(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Toml_Elab_Expression(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Toml_Elab_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Elab_Expression(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Toml_Elab_Expression(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Toml_Elab_Expression(builtin);
}
#ifdef __cplusplus
}
#endif
