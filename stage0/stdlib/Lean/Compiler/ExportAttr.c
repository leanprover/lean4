// Lean compiler output
// Module: Lean.Compiler.ExportAttr
// Imports: public import Lean.Attributes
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Attribute_Builtin_getId(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_registerParametricAttribute___redArg(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_ParametricAttribute_getParam_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__0 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__1 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__2 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3;
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Invalid `export` function name: `"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "` is not a valid C++ identifier"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "The `[export]` attribute must be attached to the declaration of `"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "Cannot apply `[export]` during asynchronous elaboration of `"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "exportAttr"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(105, 101, 238, 215, 35, 66, 156, 98)}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "export"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(191, 25, 157, 3, 50, 244, 45, 226)}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "name to be used by code generators"};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__10_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_exportAttr;
static const lean_string_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 825, .m_capacity = 825, .m_length = 824, .m_data = "Exports a function under the provided unmangled symbol name. This can be used to refer to Lean\nfunctions from other programming languages like C.\nAttach `@[export]` to the declaration so the compiler knows the calling convention.\n\nExample:\n```\n@[export lean_color_from_map]\ndef colorValue (properties : @& Std.HashMap String String) : UInt32 :=\n  match properties[\"color\"]\? with\n  | some \"red\" => 0xff0000\n  | some \"green\" => 0x00ff00\n  | some \"blue\" => 0x0000ff\n  | _ => -1\n```\nC code:\n```c\n#include <lean/lean.h>\n\nuint32_t lean_color_from_map(b_lean_obj_arg properties);\n\nvoid fill_rectangle_from_map(b_lean_obj_arg properties) {\n    uint32_t color = lean_color_from_map(properties);\n    // ...\n}\n```\n\nThe opposite of this is `@[extern]`, which allows Lean functions to refer to functions from other\nprogramming languages."};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(24) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(71) << 1) | 1)),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(55) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(55) << 1) | 1)),((lean_object*)(((size_t)(29) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(29) << 1) | 1))}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExportNameFor_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExportNameFor_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_isExport___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "main"};
static const lean_object* l_Lean_isExport___closed__0 = (const lean_object*)&l_Lean_isExport___closed__0_value;
static const lean_ctor_object l_Lean_isExport___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_isExport___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 14, 67, 68, 149, 142, 182, 10)}};
static const lean_object* l_Lean_isExport___closed__1 = (const lean_object*)&l_Lean_isExport___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_isExport(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isExport___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__1(lean_object* v_msg_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = l_String_instInhabitedSlice;
v___x_3_ = lean_panic_fn_borrowed(v___x_2_, v_msg_1_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0(lean_object* v_s_4_, lean_object* v_pos_5_){
_start:
{
lean_object* v_str_6_; lean_object* v_startInclusive_7_; lean_object* v_endExclusive_8_; lean_object* v___x_9_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_decide_18_; 
v_str_6_ = lean_ctor_get(v_s_4_, 0);
v_startInclusive_7_ = lean_ctor_get(v_s_4_, 1);
v_endExclusive_8_ = lean_ctor_get(v_s_4_, 2);
v___x_9_ = lean_nat_add(v_startInclusive_7_, v_pos_5_);
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_sub(v_endExclusive_8_, v___x_9_);
v_decide_18_ = lean_nat_dec_eq(v___x_16_, v___x_17_);
lean_dec(v___x_17_);
if (v_decide_18_ == 0)
{
uint32_t v___x_19_; uint32_t v___x_33_; uint8_t v___x_34_; 
v___x_19_ = lean_string_utf8_get_fast(v_str_6_, v___x_9_);
v___x_33_ = 65;
v___x_34_ = lean_uint32_dec_le(v___x_33_, v___x_19_);
if (v___x_34_ == 0)
{
goto v___jp_28_;
}
else
{
uint32_t v___x_35_; uint8_t v___x_36_; 
v___x_35_ = 90;
v___x_36_ = lean_uint32_dec_le(v___x_19_, v___x_35_);
if (v___x_36_ == 0)
{
goto v___jp_28_;
}
else
{
goto v___jp_10_;
}
}
v___jp_20_:
{
uint32_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 95;
v___x_22_ = lean_uint32_dec_eq(v___x_19_, v___x_21_);
if (v___x_22_ == 0)
{
lean_dec(v___x_9_);
return v_pos_5_;
}
else
{
goto v___jp_10_;
}
}
v___jp_23_:
{
uint32_t v___x_24_; uint8_t v___x_25_; 
v___x_24_ = 48;
v___x_25_ = lean_uint32_dec_le(v___x_24_, v___x_19_);
if (v___x_25_ == 0)
{
goto v___jp_20_;
}
else
{
uint32_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 57;
v___x_27_ = lean_uint32_dec_le(v___x_19_, v___x_26_);
if (v___x_27_ == 0)
{
goto v___jp_20_;
}
else
{
goto v___jp_10_;
}
}
}
v___jp_28_:
{
uint32_t v___x_29_; uint8_t v___x_30_; 
v___x_29_ = 97;
v___x_30_ = lean_uint32_dec_le(v___x_29_, v___x_19_);
if (v___x_30_ == 0)
{
goto v___jp_23_;
}
else
{
uint32_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 122;
v___x_32_ = lean_uint32_dec_le(v___x_19_, v___x_31_);
if (v___x_32_ == 0)
{
goto v___jp_23_;
}
else
{
goto v___jp_10_;
}
}
}
}
else
{
lean_dec(v___x_9_);
return v_pos_5_;
}
v___jp_10_:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; uint8_t v___x_14_; 
v___x_11_ = lean_string_utf8_next_fast(v_str_6_, v___x_9_);
v___x_12_ = lean_nat_sub(v___x_11_, v___x_9_);
lean_dec(v___x_9_);
v___x_13_ = lean_nat_add(v_pos_5_, v___x_12_);
lean_dec(v___x_12_);
v___x_14_ = lean_nat_dec_lt(v_pos_5_, v___x_13_);
if (v___x_14_ == 0)
{
lean_dec(v___x_13_);
return v_pos_5_;
}
else
{
lean_dec(v_pos_5_);
v_pos_5_ = v___x_13_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0___boxed(lean_object* v_s_37_, lean_object* v_pos_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0(v_s_37_, v_pos_38_);
lean_dec_ref(v_s_37_);
return v_res_39_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
v___x_43_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__2));
v___x_44_ = lean_unsigned_to_nat(14u);
v___x_45_ = lean_unsigned_to_nat(22u);
v___x_46_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__1));
v___x_47_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__0));
v___x_48_ = l_mkPanicMessageWithDecl(v___x_47_, v___x_46_, v___x_45_, v___x_44_, v___x_43_);
return v___x_48_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId(lean_object* v_id_49_){
_start:
{
lean_object* v___y_51_; lean_object* v_startInclusive_52_; lean_object* v_endExclusive_53_; uint32_t v___y_74_; uint32_t v___y_80_; lean_object* v___x_85_; lean_object* v___x_86_; uint8_t v_decide_87_; 
v___x_85_ = lean_unsigned_to_nat(0u);
v___x_86_ = lean_string_utf8_byte_size(v_id_49_);
v_decide_87_ = lean_nat_dec_eq(v___x_85_, v___x_86_);
if (v_decide_87_ == 0)
{
uint32_t v___x_88_; 
v___x_88_ = lean_string_utf8_get_fast(v_id_49_, v___x_85_);
v___y_80_ = v___x_88_;
goto v___jp_79_;
}
else
{
uint32_t v___x_89_; 
v___x_89_ = 65;
v___y_80_ = v___x_89_;
goto v___jp_79_;
}
v___jp_50_:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; uint8_t v_decide_57_; 
v___x_54_ = lean_unsigned_to_nat(0u);
v___x_55_ = l_String_Slice_Pos_skipWhile___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__0(v___y_51_, v___x_54_);
lean_dec_ref(v___y_51_);
v___x_56_ = lean_nat_sub(v_endExclusive_53_, v_startInclusive_52_);
lean_dec(v_startInclusive_52_);
lean_dec(v_endExclusive_53_);
v_decide_57_ = lean_nat_dec_eq(v___x_55_, v___x_56_);
lean_dec(v___x_56_);
lean_dec(v___x_55_);
return v_decide_57_;
}
v___jp_58_:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v_startInclusive_61_; lean_object* v_endExclusive_62_; 
v___x_59_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3, &l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3_once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___closed__3);
v___x_60_ = l_panic___at___00__private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId_spec__1(v___x_59_);
v_startInclusive_61_ = lean_ctor_get(v___x_60_, 1);
lean_inc(v_startInclusive_61_);
v_endExclusive_62_ = lean_ctor_get(v___x_60_, 2);
lean_inc(v_endExclusive_62_);
v___y_51_ = v___x_60_;
v_startInclusive_52_ = v_startInclusive_61_;
v_endExclusive_53_ = v_endExclusive_62_;
goto v___jp_50_;
}
v___jp_63_:
{
lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; uint8_t v___x_69_; 
v___x_64_ = lean_unsigned_to_nat(0u);
v___x_65_ = lean_string_utf8_byte_size(v_id_49_);
lean_inc_ref(v_id_49_);
v___x_66_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_66_, 0, v_id_49_);
lean_ctor_set(v___x_66_, 1, v___x_64_);
lean_ctor_set(v___x_66_, 2, v___x_65_);
v___x_67_ = lean_unsigned_to_nat(1u);
v___x_68_ = l_Substring_Raw_nextn(v___x_66_, v___x_67_, v___x_64_);
lean_dec_ref_known(v___x_66_, 3);
v___x_69_ = lean_string_is_valid_pos(v_id_49_, v___x_68_);
if (v___x_69_ == 0)
{
lean_dec(v___x_68_);
lean_dec_ref(v_id_49_);
goto v___jp_58_;
}
else
{
uint8_t v___x_70_; 
v___x_70_ = lean_string_is_valid_pos(v_id_49_, v___x_65_);
if (v___x_70_ == 0)
{
lean_dec(v___x_68_);
lean_dec_ref(v_id_49_);
goto v___jp_58_;
}
else
{
uint8_t v___x_71_; 
v___x_71_ = lean_nat_dec_le(v___x_68_, v___x_65_);
if (v___x_71_ == 0)
{
lean_dec(v___x_68_);
lean_dec_ref(v_id_49_);
goto v___jp_58_;
}
else
{
lean_object* v___x_72_; 
lean_inc(v___x_68_);
v___x_72_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_72_, 0, v_id_49_);
lean_ctor_set(v___x_72_, 1, v___x_68_);
lean_ctor_set(v___x_72_, 2, v___x_65_);
v___y_51_ = v___x_72_;
v_startInclusive_52_ = v___x_68_;
v_endExclusive_53_ = v___x_65_;
goto v___jp_50_;
}
}
}
}
v___jp_73_:
{
uint32_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = 97;
v___x_76_ = lean_uint32_dec_le(v___x_75_, v___y_74_);
if (v___x_76_ == 0)
{
lean_dec_ref(v_id_49_);
return v___x_76_;
}
else
{
uint32_t v___x_77_; uint8_t v___x_78_; 
v___x_77_ = 122;
v___x_78_ = lean_uint32_dec_le(v___y_74_, v___x_77_);
if (v___x_78_ == 0)
{
lean_dec_ref(v_id_49_);
return v___x_78_;
}
else
{
goto v___jp_63_;
}
}
}
v___jp_79_:
{
uint32_t v___x_81_; uint8_t v___x_82_; 
v___x_81_ = 65;
v___x_82_ = lean_uint32_dec_le(v___x_81_, v___y_80_);
if (v___x_82_ == 0)
{
v___y_74_ = v___y_80_;
goto v___jp_73_;
}
else
{
uint32_t v___x_83_; uint8_t v___x_84_; 
v___x_83_ = 90;
v___x_84_ = lean_uint32_dec_le(v___y_80_, v___x_83_);
if (v___x_84_ == 0)
{
v___y_74_ = v___y_80_;
goto v___jp_73_;
}
else
{
goto v___jp_63_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId___boxed(lean_object* v_id_90_){
_start:
{
uint8_t v_res_91_; lean_object* v_r_92_; 
v_res_91_ = l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId(v_id_90_);
v_r_92_ = lean_box(v_res_91_);
return v_r_92_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName(lean_object* v_x_93_){
_start:
{
if (lean_obj_tag(v_x_93_) == 1)
{
lean_object* v_pre_94_; 
v_pre_94_ = lean_ctor_get(v_x_93_, 0);
if (lean_obj_tag(v_pre_94_) == 0)
{
lean_object* v_str_95_; uint8_t v___x_96_; 
v_str_95_ = lean_ctor_get(v_x_93_, 1);
lean_inc_ref(v_str_95_);
lean_dec_ref_known(v_x_93_, 2);
v___x_96_ = l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId(v_str_95_);
return v___x_96_;
}
else
{
lean_object* v_str_97_; uint8_t v___x_98_; 
lean_inc(v_pre_94_);
v_str_97_ = lean_ctor_get(v_x_93_, 1);
lean_inc_ref(v_str_97_);
lean_dec_ref_known(v_x_93_, 2);
v___x_98_ = l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppId(v_str_97_);
if (v___x_98_ == 0)
{
lean_dec(v_pre_94_);
return v___x_98_;
}
else
{
v_x_93_ = v_pre_94_;
goto _start;
}
}
}
else
{
uint8_t v___x_100_; 
lean_dec(v_x_93_);
v___x_100_ = 0;
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName___boxed(lean_object* v_x_101_){
_start:
{
uint8_t v_res_102_; lean_object* v_r_103_; 
v_res_102_ = l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName(v_x_101_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object* v_env_104_, lean_object* v_n_105_, lean_object* v_x_106_){
_start:
{
uint8_t v___x_107_; uint8_t v___x_108_; 
v___x_107_ = 1;
v___x_108_ = l_Lean_Environment_contains(v_env_104_, v_n_105_, v___x_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object* v_env_109_, lean_object* v_n_110_, lean_object* v_x_111_){
_start:
{
uint8_t v_res_112_; lean_object* v_r_113_; 
v_res_112_ = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(v_env_109_, v_n_110_, v_x_111_);
lean_dec(v_x_111_);
lean_dec(v_n_110_);
lean_dec_ref(v_env_109_);
v_r_113_ = lean_box(v_res_112_);
return v_r_113_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object* v_x_114_, lean_object* v_x_115_, lean_object* v_x_116_, lean_object* v___y_117_){
_start:
{
lean_object* v___x_119_; uint8_t v_tag_120_; 
v___x_119_ = lean_box(0);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_119_, v_tag_120_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object* v_x_121_, lean_object* v_x_122_, lean_object* v_x_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(v_x_121_, v_x_122_, v_x_123_, v___y_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v_x_123_);
lean_dec(v_x_122_);
lean_dec(v_x_121_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v_env_131_; uint8_t v_tag_132_; 
v___x_130_ = lean_st_ref_get(v___y_128_);
v_env_131_ = lean_ctor_get(v___x_130_, 0);
lean_inc_ref(v_env_131_);
lean_dec(v___x_130_);
v_tag_132_ = 0;
struct lean_results_1 _res = {v_env_131_, v_tag_132_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_){
_start:
{
lean_object* v_res_136_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(v___y_133_, v___y_134_);
v_res_136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_136_, 0, _res.v0);
}
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
return v_res_136_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_137_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_138_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
return v___x_139_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_140_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_141_ = lean_unsigned_to_nat(0u);
v___x_142_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
lean_ctor_set(v___x_142_, 2, v___x_141_);
lean_ctor_set(v___x_142_, 3, v___x_141_);
lean_ctor_set(v___x_142_, 4, v___x_140_);
lean_ctor_set(v___x_142_, 5, v___x_140_);
lean_ctor_set(v___x_142_, 6, v___x_140_);
lean_ctor_set(v___x_142_, 7, v___x_140_);
lean_ctor_set(v___x_142_, 8, v___x_140_);
lean_ctor_set(v___x_142_, 9, v___x_140_);
lean_ctor_set(v___x_142_, 10, v___x_140_);
return v___x_142_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_unsigned_to_nat(32u);
v___x_144_ = lean_mk_empty_array_with_capacity(v___x_143_);
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
return v___x_145_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
size_t v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_146_ = ((size_t)5ULL);
v___x_147_ = lean_unsigned_to_nat(0u);
v___x_148_ = lean_unsigned_to_nat(32u);
v___x_149_ = lean_mk_empty_array_with_capacity(v___x_148_);
v___x_150_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_151_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_151_, 0, v___x_150_);
lean_ctor_set(v___x_151_, 1, v___x_149_);
lean_ctor_set(v___x_151_, 2, v___x_147_);
lean_ctor_set(v___x_151_, 3, v___x_147_);
lean_ctor_set_usize(v___x_151_, 4, v___x_146_);
return v___x_151_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_152_ = lean_box(1);
v___x_153_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__4);
v___x_154_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_155_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
lean_ctor_set(v___x_155_, 1, v___x_153_);
lean_ctor_set(v___x_155_, 2, v___x_152_);
return v___x_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v___x_160_; lean_object* v_toCold_161_; lean_object* v_env_162_; lean_object* v_options_163_; uint8_t v___x_164_; lean_object* v_env_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v_tag_170_; 
v___x_160_ = lean_st_ref_get(v___y_158_);
v_toCold_161_ = lean_ctor_get(v___y_157_, 0);
v_env_162_ = lean_ctor_get(v___x_160_, 0);
lean_inc_ref(v_env_162_);
lean_dec(v___x_160_);
v_options_163_ = lean_ctor_get(v_toCold_161_, 2);
v___x_164_ = 0;
v_env_165_ = l_Lean_Environment_setRecordingDeps(v_env_162_, v___x_164_);
v___x_166_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_167_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__5);
lean_inc_ref(v_options_163_);
v___x_168_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_168_, 0, v_env_165_);
lean_ctor_set(v___x_168_, 1, v___x_166_);
lean_ctor_set(v___x_168_, 2, v___x_167_);
lean_ctor_set(v___x_168_, 3, v_options_163_);
v___x_169_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v_msgData_156_);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0(v_msgData_171_, v___y_172_, v___y_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v___y_173_);
lean_dec_ref(v___y_172_);
return v_res_175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_ref_180_; lean_object* v___y_181_; uint8_t v___y_182_; lean_object* v___x_183_; uint8_t v_tag_184_; 
v_ref_180_ = lean_ctor_get(v___y_177_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0(v_msg_176_, v___y_177_, v___y_178_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
lean_inc(v_ref_180_);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v_ref_180_);
lean_ctor_set(v___x_183_, 1, v___y_181_);
v_tag_184_ = 1;
struct lean_results_1 _res = {v___x_183_, v_tag_184_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(v_msg_185_, v___y_186_, v___y_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(lean_object* v___y_190_, uint8_t v_isExporting_191_, lean_object* v___x_192_, lean_object* v_a_x3f_193_){
_start:
{
lean_object* v___x_195_; lean_object* v_env_196_; lean_object* v_nextMacroScope_197_; lean_object* v_ngen_198_; lean_object* v_auxDeclNGen_199_; lean_object* v_traceState_200_; lean_object* v_recordedDeps_201_; lean_object* v_messages_202_; lean_object* v_infoState_203_; lean_object* v_snapshotTasks_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_215_; 
v___x_195_ = lean_st_ref_take(v___y_190_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
v_nextMacroScope_197_ = lean_ctor_get(v___x_195_, 1);
v_ngen_198_ = lean_ctor_get(v___x_195_, 2);
v_auxDeclNGen_199_ = lean_ctor_get(v___x_195_, 3);
v_traceState_200_ = lean_ctor_get(v___x_195_, 4);
v_recordedDeps_201_ = lean_ctor_get(v___x_195_, 6);
v_messages_202_ = lean_ctor_get(v___x_195_, 7);
v_infoState_203_ = lean_ctor_get(v___x_195_, 8);
v_snapshotTasks_204_ = lean_ctor_get(v___x_195_, 9);
v_isSharedCheck_215_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_215_ == 0)
{
lean_object* v_unused_216_; 
v_unused_216_ = lean_ctor_get(v___x_195_, 5);
lean_dec(v_unused_216_);
v___x_206_ = v___x_195_;
v_isShared_207_ = v_isSharedCheck_215_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_snapshotTasks_204_);
lean_inc(v_infoState_203_);
lean_inc(v_messages_202_);
lean_inc(v_recordedDeps_201_);
lean_inc(v_traceState_200_);
lean_inc(v_auxDeclNGen_199_);
lean_inc(v_ngen_198_);
lean_inc(v_nextMacroScope_197_);
lean_inc(v_env_196_);
lean_dec(v___x_195_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_215_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_208_ = lean_box(0);
v___x_209_ = l_Lean_Environment_setExporting(v_env_196_, v_isExporting_191_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 5, v___x_192_);
lean_ctor_set(v___x_206_, 0, v___x_209_);
v___x_211_ = v___x_206_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_209_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_nextMacroScope_197_);
lean_ctor_set(v_reuseFailAlloc_214_, 2, v_ngen_198_);
lean_ctor_set(v_reuseFailAlloc_214_, 3, v_auxDeclNGen_199_);
lean_ctor_set(v_reuseFailAlloc_214_, 4, v_traceState_200_);
lean_ctor_set(v_reuseFailAlloc_214_, 5, v___x_192_);
lean_ctor_set(v_reuseFailAlloc_214_, 6, v_recordedDeps_201_);
lean_ctor_set(v_reuseFailAlloc_214_, 7, v_messages_202_);
lean_ctor_set(v_reuseFailAlloc_214_, 8, v_infoState_203_);
lean_ctor_set(v_reuseFailAlloc_214_, 9, v_snapshotTasks_204_);
v___x_211_ = v_reuseFailAlloc_214_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
lean_object* v___x_212_; uint8_t v_tag_213_; 
v___x_212_ = lean_st_ref_put(v___y_190_, v___x_211_);
v_tag_213_ = 0;
struct lean_results_1 _res = {v___x_208_, v_tag_213_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0___boxed(lean_object* v___y_217_, lean_object* v_isExporting_218_, lean_object* v___x_219_, lean_object* v_a_x3f_220_, lean_object* v___y_221_){
_start:
{
uint8_t v_isExporting_boxed_222_; lean_object* v_res_223_; 
v_isExporting_boxed_222_ = lean_unbox(v_isExporting_218_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(v___y_217_, v_isExporting_boxed_222_, v___x_219_, v_a_x3f_220_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_x3f_220_);
lean_dec(v___y_217_);
return v_res_223_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_225_, 0, v___x_224_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__0);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___x_226_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg(lean_object* v_x_228_, uint8_t v_isExporting_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v___x_233_; lean_object* v_env_234_; lean_object* v___x_235_; uint8_t v_isModule_236_; 
v___x_233_ = lean_st_ref_get(v___y_231_);
v_env_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc_ref(v_env_234_);
lean_dec(v___x_233_);
v___x_235_ = l_Lean_Environment_header(v_env_234_);
v_isModule_236_ = lean_ctor_get_uint8(v___x_235_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_235_);
if (v_isModule_236_ == 0)
{
lean_object* v___x_237_; 
lean_dec_ref(v_env_234_);
lean_inc(v___y_231_);
lean_inc_ref(v___y_230_);
v___x_237_ = lean_apply_3(v_x_228_, v___y_230_, v___y_231_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_237_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_237_);
lean_dec_ref(v___x_237_);
return _res;
}
else
{
uint8_t v_isExporting_238_; 
v_isExporting_238_ = lean_ctor_get_uint8(v_env_234_, sizeof(void*)*13);
lean_dec_ref(v_env_234_);
if (v_isExporting_229_ == 0)
{
if (v_isExporting_238_ == 0)
{
lean_object* v___x_278_; 
lean_inc(v___y_231_);
lean_inc_ref(v___y_230_);
v___x_278_ = lean_apply_3(v_x_228_, v___y_230_, v___y_231_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_278_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_278_);
lean_dec_ref(v___x_278_);
return _res;
}
else
{
goto v___jp_239_;
}
}
else
{
if (v_isExporting_238_ == 0)
{
goto v___jp_239_;
}
else
{
lean_object* v___x_279_; 
lean_inc(v___y_231_);
lean_inc_ref(v___y_230_);
v___x_279_ = lean_apply_3(v_x_228_, v___y_230_, v___y_231_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_279_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_279_);
lean_dec_ref(v___x_279_);
return _res;
}
}
v___jp_239_:
{
lean_object* v___x_240_; lean_object* v_env_241_; lean_object* v_nextMacroScope_242_; lean_object* v_ngen_243_; lean_object* v_auxDeclNGen_244_; lean_object* v_traceState_245_; lean_object* v_recordedDeps_246_; lean_object* v_messages_247_; lean_object* v_infoState_248_; lean_object* v_snapshotTasks_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_276_; 
v___x_240_ = lean_st_ref_take(v___y_231_);
v_env_241_ = lean_ctor_get(v___x_240_, 0);
v_nextMacroScope_242_ = lean_ctor_get(v___x_240_, 1);
v_ngen_243_ = lean_ctor_get(v___x_240_, 2);
v_auxDeclNGen_244_ = lean_ctor_get(v___x_240_, 3);
v_traceState_245_ = lean_ctor_get(v___x_240_, 4);
v_recordedDeps_246_ = lean_ctor_get(v___x_240_, 6);
v_messages_247_ = lean_ctor_get(v___x_240_, 7);
v_infoState_248_ = lean_ctor_get(v___x_240_, 8);
v_snapshotTasks_249_ = lean_ctor_get(v___x_240_, 9);
v_isSharedCheck_276_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_276_ == 0)
{
lean_object* v_unused_277_; 
v_unused_277_ = lean_ctor_get(v___x_240_, 5);
lean_dec(v_unused_277_);
v___x_251_ = v___x_240_;
v_isShared_252_ = v_isSharedCheck_276_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_snapshotTasks_249_);
lean_inc(v_infoState_248_);
lean_inc(v_messages_247_);
lean_inc(v_recordedDeps_246_);
lean_inc(v_traceState_245_);
lean_inc(v_auxDeclNGen_244_);
lean_inc(v_ngen_243_);
lean_inc(v_nextMacroScope_242_);
lean_inc(v_env_241_);
lean_dec(v___x_240_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_276_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_256_; 
v___x_253_ = l_Lean_Environment_setExporting(v_env_241_, v_isExporting_229_);
v___x_254_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___closed__1);
if (v_isShared_252_ == 0)
{
lean_ctor_set(v___x_251_, 5, v___x_254_);
lean_ctor_set(v___x_251_, 0, v___x_253_);
v___x_256_ = v___x_251_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_275_, 1, v_nextMacroScope_242_);
lean_ctor_set(v_reuseFailAlloc_275_, 2, v_ngen_243_);
lean_ctor_set(v_reuseFailAlloc_275_, 3, v_auxDeclNGen_244_);
lean_ctor_set(v_reuseFailAlloc_275_, 4, v_traceState_245_);
lean_ctor_set(v_reuseFailAlloc_275_, 5, v___x_254_);
lean_ctor_set(v_reuseFailAlloc_275_, 6, v_recordedDeps_246_);
lean_ctor_set(v_reuseFailAlloc_275_, 7, v_messages_247_);
lean_ctor_set(v_reuseFailAlloc_275_, 8, v_infoState_248_);
lean_ctor_set(v_reuseFailAlloc_275_, 9, v_snapshotTasks_249_);
v___x_256_ = v_reuseFailAlloc_275_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
lean_object* v___x_257_; lean_object* v_r_258_; 
v___x_257_ = lean_st_ref_put(v___y_231_, v___x_256_);
lean_inc(v___y_231_);
lean_inc_ref(v___y_230_);
v_r_258_ = lean_apply_3(v_x_228_, v___y_230_, v___y_231_, lean_box(0));
if (lean_ptr_tag(v_r_258_) == 0)
{
lean_object* v_a_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_269_; 
v_a_259_ = lean_ctor_get(v_r_258_, 0);
v_isSharedCheck_269_ = !lean_is_exclusive(v_r_258_);
if (v_isSharedCheck_269_ == 0)
{
v___x_261_ = v_r_258_;
v_isShared_262_ = v_isSharedCheck_269_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_a_259_);
lean_dec(v_r_258_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_269_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_264_; 
lean_inc(v_a_259_);
if (v_isShared_262_ == 0)
{
lean_ctor_set_tag(v___x_261_, 1);
v___x_264_ = v___x_261_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_a_259_);
v___x_264_ = v_reuseFailAlloc_268_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
lean_object* v___y_265_; uint8_t v___y_266_; uint8_t v_tag_267_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(v___y_231_, v_isExporting_238_, v___x_254_, v___x_264_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
lean_dec_ref(v___x_264_);
lean_dec(v___y_265_);
v_tag_267_ = 0;
struct lean_results_1 _res = {v_a_259_, v_tag_267_};
return _res;
}
}
}
else
{
lean_object* v_a_270_; lean_object* v___x_271_; lean_object* v___y_272_; uint8_t v___y_273_; uint8_t v_tag_274_; 
v_a_270_ = lean_ctor_get(v_r_258_, 0);
lean_inc(v_a_270_);
lean_dec_ref_known(v_r_258_, 1);
v___x_271_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___lam__0(v___y_231_, v_isExporting_238_, v___x_254_, v___x_271_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
lean_dec(v___y_272_);
v_tag_274_ = 1;
struct lean_results_1 _res = {v_a_270_, v_tag_274_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg___boxed(lean_object* v_x_280_, lean_object* v_isExporting_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
uint8_t v_isExporting_boxed_285_; lean_object* v_res_286_; 
v_isExporting_boxed_285_ = lean_unbox(v_isExporting_281_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg(v_x_280_, v_isExporting_boxed_285_, v___y_282_, v___y_283_);
v_res_286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_286_, 0, _res.v0);
}
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg(lean_object* v_x_287_, uint8_t v_when_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
if (v_when_288_ == 0)
{
lean_object* v___x_292_; 
lean_inc(v___y_290_);
lean_inc_ref(v___y_289_);
v___x_292_ = lean_apply_3(v_x_287_, v___y_289_, v___y_290_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_292_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_292_);
lean_dec_ref(v___x_292_);
return _res;
}
else
{
uint8_t v___x_293_; 
v___x_293_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg(v_x_287_, v___x_293_, v___y_289_, v___y_290_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_x_296_, lean_object* v_when_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
uint8_t v_when_boxed_301_; lean_object* v_res_302_; 
v_when_boxed_301_ = lean_unbox(v_when_297_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg(v_x_296_, v_when_boxed_301_, v___y_298_, v___y_299_);
v_res_302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_302_, 0, _res.v0);
}
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
return v_res_302_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_304_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_305_ = l_Lean_stringToMessageData(v___x_304_);
return v___x_305_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_308_ = l_Lean_stringToMessageData(v___x_307_);
return v___x_308_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_310_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__4_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_311_ = l_Lean_stringToMessageData(v___x_310_);
return v___x_311_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_314_ = l_Lean_stringToMessageData(v___x_313_);
return v___x_314_;
}
}
static lean_object* _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__8_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_317_ = l_Lean_stringToMessageData(v___x_316_);
return v___x_317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(lean_object* v___f_318_, lean_object* v_declName_319_, lean_object* v_stx_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v___y_325_; lean_object* v___y_326_; uint8_t v___x_338_; lean_object* v___y_339_; uint8_t v___y_340_; 
v___x_338_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg(v___f_318_, v___x_338_, v___y_321_, v___y_322_);
v___y_339_ = _res.v0;
v___y_340_ = _res.v1;
}
if (v___y_340_ == 0)
{
lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___x_354_; 
lean_inc(v___y_339_);
v___x_354_ = l_Lean_Environment_asyncPrefix_x3f(v___y_339_);
if (lean_obj_tag(v___x_354_) == 1)
{
lean_object* v_val_355_; lean_object* v___x_356_; uint8_t v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___y_362_; uint8_t v___y_363_; uint8_t v_tag_364_; 
lean_dec(v___y_339_);
lean_dec(v_stx_320_);
lean_dec(v_declName_319_);
v_val_355_ = lean_ctor_get(v___x_354_, 0);
lean_inc(v_val_355_);
lean_dec_ref_known(v___x_354_, 1);
v___x_356_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__9_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_357_ = 0;
v___x_358_ = l_Lean_MessageData_ofConstName(v_val_355_, v___x_357_);
v___x_359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_356_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
v___x_360_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_359_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(v___x_361_, v___y_321_, v___y_322_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_362_, v_tag_364_};
return _res;
}
else
{
lean_dec(v___x_354_);
v___y_342_ = v___y_321_;
v___y_343_ = v___y_322_;
goto v___jp_341_;
}
v___jp_341_:
{
uint8_t v___x_344_; 
v___x_344_ = l_Lean_Environment_contains(v___y_339_, v_declName_319_, v___x_338_);
lean_dec(v___y_339_);
if (v___x_344_ == 0)
{
lean_dec(v_declName_319_);
v___y_325_ = v___y_342_;
v___y_326_ = v___y_343_;
goto v___jp_324_;
}
else
{
lean_object* v___x_345_; uint8_t v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___y_351_; uint8_t v___y_352_; uint8_t v_tag_353_; 
lean_dec(v_stx_320_);
v___x_345_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__5_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_346_ = 0;
v___x_347_ = l_Lean_MessageData_ofConstName(v_declName_319_, v___x_346_);
v___x_348_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_345_);
lean_ctor_set(v___x_348_, 1, v___x_347_);
v___x_349_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__7_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_350_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_350_, 0, v___x_348_);
lean_ctor_set(v___x_350_, 1, v___x_349_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(v___x_350_, v___y_342_, v___y_343_);
v___y_351_ = _res.v0;
v___y_352_ = _res.v1;
}
v_tag_353_ = 1;
struct lean_results_1 _res = {v___y_351_, v_tag_353_};
return _res;
}
}
}
else
{
uint8_t v_tag_365_; 
lean_dec(v_stx_320_);
lean_dec(v_declName_319_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_339_, v_tag_365_};
return _res;
}
v___jp_324_:
{
lean_object* v___y_327_; uint8_t v___y_328_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_getId(v_stx_320_, v___y_325_, v___y_326_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
uint8_t v___x_329_; 
lean_inc(v___y_327_);
v___x_329_ = l___private_Lean_Compiler_ExportAttr_0__Lean_isValidCppName(v___y_327_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___y_335_; uint8_t v___y_336_; uint8_t v_tag_337_; 
v___x_330_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_331_ = l_Lean_MessageData_ofName(v___y_327_);
v___x_332_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_332_, 0, v___x_330_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
v___x_333_ = lean_obj_once(&l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_, &l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_);
v___x_334_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(v___x_334_, v___y_325_, v___y_326_);
v___y_335_ = _res.v0;
v___y_336_ = _res.v1;
}
v_tag_337_ = 1;
struct lean_results_1 _res = {v___y_335_, v_tag_337_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_327_, v___y_328_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object* v___f_366_, lean_object* v_declName_367_, lean_object* v_stx_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(v___f_366_, v_declName_367_, v_stx_368_, v___y_369_, v___y_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__11_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
return l_Lean_registerParametricAttribute___redArg(v___x_399_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_object* v_a_402_){
_start:
{
lean_object* v_res_403_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_();
v_res_403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_403_, 0, _res.v0);
}
return v_res_403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_404_, lean_object* v_msg_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___redArg(v_msg_405_, v___y_406_, v___y_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_411_, lean_object* v_msg_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v_res_416_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__0(v_00_u03b1_411_, v_msg_412_, v___y_413_, v___y_414_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
return v_res_416_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2(lean_object* v_00_u03b1_417_, lean_object* v_x_418_, uint8_t v_isExporting_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___redArg(v_x_418_, v_isExporting_419_, v___y_420_, v___y_421_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2___boxed(lean_object* v_00_u03b1_425_, lean_object* v_x_426_, lean_object* v_isExporting_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_){
_start:
{
uint8_t v_isExporting_boxed_431_; lean_object* v_res_432_; 
v_isExporting_boxed_431_ = lean_unbox(v_isExporting_427_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1_spec__2(v_00_u03b1_425_, v_x_426_, v_isExporting_boxed_431_, v___y_428_, v___y_429_);
v_res_432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_432_, 0, _res.v0);
}
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b1_433_, lean_object* v_x_434_, uint8_t v_when_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
return l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___redArg(v_x_434_, v_when_435_, v___y_436_, v___y_437_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b1_441_, lean_object* v_x_442_, lean_object* v_when_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
uint8_t v_when_boxed_447_; lean_object* v_res_448_; 
v_when_boxed_447_ = lean_unbox(v_when_443_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2__spec__1(v_00_u03b1_441_, v_x_442_, v_when_boxed_447_, v___y_444_, v___y_445_);
v_res_448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_448_, 0, _res.v0);
}
lean_dec(v___y_445_);
lean_dec_ref(v___y_444_);
return v_res_448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1(){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_452_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_451_, v___x_452_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___boxed(lean_object* v_a_455_){
_start:
{
lean_object* v_res_456_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1();
v_res_456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_456_, 0, _res.v0);
}
return v_res_456_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3(){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_483_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_initFn___closed__6_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2_));
v___x_484_ = ((lean_object*)(l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_483_, v___x_484_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___boxed(lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3();
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExportNameFor_x3f(lean_object* v_env_489_, lean_object* v_n_490_){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_491_ = lean_box(0);
v___x_492_ = l_Lean_exportAttr;
v___x_493_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_489_, v_n_490_);
v___x_494_ = l_Lean_ParametricAttribute_getParam_x3f___redArg(v___x_491_, v___x_492_, v_env_489_, v_n_490_, v___x_493_);
lean_dec(v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Lean_getExportNameFor_x3f___boxed(lean_object* v_env_495_, lean_object* v_n_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_Lean_getExportNameFor_x3f(v_env_495_, v_n_496_);
lean_dec_ref(v_env_495_);
return v_res_497_;
}
}
LEAN_EXPORT uint8_t l_Lean_isExport(lean_object* v_env_501_, lean_object* v_n_502_){
_start:
{
lean_object* v___x_503_; 
lean_inc(v_n_502_);
v___x_503_ = l_Lean_getExportNameFor_x3f(v_env_501_, v_n_502_);
if (!lean_is_scalar(v___x_503_))
{
uint8_t v___x_506_; 
lean_dec_ref_known(v___x_503_, 1);
lean_dec(v_n_502_);
v___x_506_ = 1;
return v___x_506_;
}
else
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = ((lean_object*)(l_Lean_isExport___closed__1));
v___x_505_ = lean_name_eq(v_n_502_, v___x_504_);
lean_dec(v_n_502_);
return v___x_505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isExport___boxed(lean_object* v_env_507_, lean_object* v_n_508_){
_start:
{
uint8_t v_res_509_; lean_object* v_r_510_; 
v_res_509_ = l_Lean_isExport(v_env_507_, v_n_508_);
lean_dec_ref(v_env_507_);
v_r_510_ = lean_box(v_res_509_);
return v_r_510_;
}
}
lean_object* runtime_initialize_Lean_Attributes(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_ExportAttr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_ExportAttr_0__Lean_initFn_00___x40_Lean_Compiler_ExportAttr_4291842185____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_exportAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_exportAttr);
lean_dec_ref(res);
res = l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_ExportAttr_0__Lean_exportAttr___regBuiltin_Lean_exportAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_ExportAttr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Attributes(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_ExportAttr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Attributes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_ExportAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_ExportAttr(builtin);
}
#ifdef __cplusplus
}
#endif
