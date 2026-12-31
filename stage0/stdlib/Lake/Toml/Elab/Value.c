// Lean compiler output
// Module: Lake.Toml.Elab.Value
// Imports: public import Lake.Toml.Data.Value public import Lake.Toml.Grammar meta import all Lake.Toml.Grammar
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
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_substring_tostring(lean_object*);
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_utf8_at_end(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* l_Substring_Raw_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_isLit_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
uint8_t l_Lake_Toml_RBDict_contains___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_push___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lake_Toml_RBDict_findEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lake_Toml_DateTime_ofString_x3f(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Int_negOfNat(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
double l_Float_ofScientific(lean_object*, uint8_t, lean_object*);
double lean_float_negate(double);
double lean_float_div(double, double);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
extern lean_object* l_Lean_Core_instMonadRefCoreM;
extern lean_object* l_Lean_Core_instAddMessageContextCoreM;
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Toml_RBDict_empty___redArg();
lean_object* lean_string_append(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1;
static const lean_closure_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__2_value;
static const lean_closure_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__3_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ill-formed "};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__4_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__5 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__5_value;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Toml"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "boolean"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__2_value),LEAN_SCALAR_PTR_LITERAL(76, 74, 28, 167, 158, 175, 30, 0)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "invalid boolean"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__4_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__6 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__6_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__6_value),LEAN_SCALAR_PTR_LITERAL(94, 186, 129, 3, 94, 77, 39, 82)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__8 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__8_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__8_value),LEAN_SCALAR_PTR_LITERAL(45, 94, 147, 128, 103, 18, 162, 55)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeSign(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecInt(lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "decInt"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(146, 5, 249, 175, 125, 238, 54, 100)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "ill-formed decimal integer syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1;
static const lean_array_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inf"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nan"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__1_value;
LEAN_EXPORT double l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___boxed(lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "float"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__0_value),LEAN_SCALAR_PTR_LITERAL(104, 154, 151, 104, 68, 255, 246, 246)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "ill-formed float syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "binNum"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 60, 170, 39, 77, 137, 193, 6)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed binary number syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "octNum"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 70, 221, 168, 145, 119, 144, 197)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed octal number syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit(uint32_t);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit___boxed(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hexNum"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 174, 95, 211, 123, 63, 171, 252)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "ill-formed hexadecimal number syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "invalid date-time"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__0_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "dateTime"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__2_value),LEAN_SCALAR_PTR_LITERAL(100, 234, 1, 129, 172, 254, 231, 202)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "ill-formed date-time syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__4_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__4_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__5 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__5_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__5_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__6 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "literalString"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 168, 165, 209, 230, 255, 154, 83)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "ill-formed literalString syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "invalid unicode escape `"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__0_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__0_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "basicString"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__1_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__1_value),LEAN_SCALAR_PTR_LITERAL(164, 34, 208, 112, 75, 114, 213, 233)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed basic string syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__4_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__4_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__5 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_dropInitialNewline(lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "mlLiteralString"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__0_value),LEAN_SCALAR_PTR_LITERAL(249, 215, 18, 247, 52, 33, 2, 54)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "ill-formed multi-line literal string syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "mlBasicString"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__0_value),LEAN_SCALAR_PTR_LITERAL(205, 27, 188, 79, 217, 46, 221, 25)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "ill-formed multi-line basic string syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "string"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__0_value),LEAN_SCALAR_PTR_LITERAL(79, 134, 223, 178, 21, 25, 142, 203)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ill-formed string syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "unquotedKey"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 43, 232, 206, 44, 188, 39, 241)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed unquoted key syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__2_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__2_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__3 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__3_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__3_value)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__4 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_elabSimpleKey___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpleKey"};
static const lean_object* l_Lake_Toml_elabSimpleKey___closed__0 = (const lean_object*)&l_Lake_Toml_elabSimpleKey___closed__0_value;
static const lean_ctor_object l_Lake_Toml_elabSimpleKey___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l_Lake_Toml_elabSimpleKey___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabSimpleKey___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l_Lake_Toml_elabSimpleKey___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_Toml_elabSimpleKey___closed__1_value_aux_1),((lean_object*)&l_Lake_Toml_elabSimpleKey___closed__0_value),LEAN_SCALAR_PTR_LITERAL(187, 51, 117, 190, 121, 223, 170, 220)}};
static const lean_object* l_Lake_Toml_elabSimpleKey___closed__1 = (const lean_object*)&l_Lake_Toml_elabSimpleKey___closed__1_value;
static const lean_string_object l_Lake_Toml_elabSimpleKey___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "ill-formed simple key syntax"};
static const lean_object* l_Lake_Toml_elabSimpleKey___closed__2 = (const lean_object*)&l_Lake_Toml_elabSimpleKey___closed__2_value;
static lean_once_cell_t l_Lake_Toml_elabSimpleKey___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_elabSimpleKey___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabSimpleKey(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Toml_elabSimpleKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "array"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 212, 239, 77, 14, 34, 57, 134)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "ill-formed array syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "cannot redefine key `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "keyval"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(105, 46, 78, 232, 161, 211, 209, 25)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "ill-formed key-value pair syntax"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "key"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__4_value),LEAN_SCALAR_PTR_LITERAL(44, 24, 166, 18, 184, 133, 165, 53)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "ill-formed key syntax"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "inlineTable"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__0 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__0_value;
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 69, 182, 10, 108, 181, 149, 180)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value_aux_0),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__1_value),LEAN_SCALAR_PTR_LITERAL(162, 254, 21, 174, 177, 224, 84, 229)}};
static const lean_ctor_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value_aux_1),((lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__0_value),LEAN_SCALAR_PTR_LITERAL(160, 125, 46, 131, 161, 142, 50, 23)}};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1_value;
static const lean_string_object l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "ill-formed inline table syntax"};
static const lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__2 = (const lean_object*)&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__2_value;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3;
static lean_once_cell_t l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Toml_elabVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "ill-formed value syntax"};
static const lean_object* l_Lake_Toml_elabVal___closed__0 = (const lean_object*)&l_Lake_Toml_elabVal___closed__0_value;
static lean_once_cell_t l_Lake_Toml_elabVal___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Toml_elabVal___closed__1;
LEAN_EXPORT lean_object* l_Lake_Toml_elabVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabVal(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_instMonadEIO___redArg();
return v___x_1_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__0);
v___x_3_ = l_StateRefT_x27_instMonad___redArg(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit(lean_object* v_k_8_, lean_object* v_x_9_, lean_object* v_name_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; lean_object* v_toApplicative_15_; lean_object* v_toFunctor_16_; lean_object* v_toSeq_17_; lean_object* v_toSeqLeft_18_; lean_object* v_toSeqRight_19_; lean_object* v___f_20_; lean_object* v___f_21_; lean_object* v___f_22_; lean_object* v___f_23_; lean_object* v___x_24_; lean_object* v___f_25_; lean_object* v___f_26_; lean_object* v___f_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_14_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1);
v_toApplicative_15_ = lean_ctor_get(v___x_14_, 0);
v_toFunctor_16_ = lean_ctor_get(v_toApplicative_15_, 0);
v_toSeq_17_ = lean_ctor_get(v_toApplicative_15_, 2);
v_toSeqLeft_18_ = lean_ctor_get(v_toApplicative_15_, 3);
v_toSeqRight_19_ = lean_ctor_get(v_toApplicative_15_, 4);
v___f_20_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__2));
v___f_21_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__3));
lean_inc_ref_n(v_toFunctor_16_, 2);
v___f_22_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_22_, 0, v_toFunctor_16_);
v___f_23_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_23_, 0, v_toFunctor_16_);
v___x_24_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_24_, 0, v___f_22_);
lean_ctor_set(v___x_24_, 1, v___f_23_);
lean_inc(v_toSeqRight_19_);
v___f_25_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_25_, 0, v_toSeqRight_19_);
lean_inc(v_toSeqLeft_18_);
v___f_26_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_26_, 0, v_toSeqLeft_18_);
lean_inc(v_toSeq_17_);
v___f_27_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_27_, 0, v_toSeq_17_);
v___x_28_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_28_, 0, v___x_24_);
lean_ctor_set(v___x_28_, 1, v___f_20_);
lean_ctor_set(v___x_28_, 2, v___f_27_);
lean_ctor_set(v___x_28_, 3, v___f_26_);
lean_ctor_set(v___x_28_, 4, v___f_25_);
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
lean_ctor_set(v___x_29_, 1, v___f_21_);
v___x_30_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___x_31_ = l_Lean_Core_instMonadRefCoreM;
v___x_32_ = l_Lean_Core_instAddMessageContextCoreM;
lean_inc_ref(v___x_29_);
v___x_33_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___x_32_, v___x_29_);
v___x_34_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_34_, 0, v___x_30_);
lean_ctor_set(v___x_34_, 1, v___x_31_);
lean_ctor_set(v___x_34_, 2, v___x_33_);
v___x_35_ = l_Lean_Syntax_isLit_x3f(v_k_8_, v_x_9_);
if (lean_obj_tag(v___x_35_) == 1)
{
lean_object* v_val_36_; uint8_t v_tag_37_; 
lean_dec_ref_known(v___x_34_, 3);
lean_dec_ref_known(v___x_29_, 2);
lean_dec(v_x_9_);
v_val_36_ = lean_ctor_get(v___x_35_, 0);
lean_inc(v_val_36_);
lean_dec_ref_known(v___x_35_, 1);
v_tag_37_ = 0;
struct lean_results_1 _res = {v_val_36_, v_tag_37_};
return _res;
}
else
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_137__overap_44_; lean_object* v___x_45_; 
lean_dec(v___x_35_);
v___x_38_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__4));
v___x_39_ = lean_string_append(v___x_38_, v_name_10_);
v___x_40_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__5));
v___x_41_ = lean_string_append(v___x_39_, v___x_40_);
v___x_42_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
v___x_43_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
v___x_137__overap_44_ = l_Lean_throwErrorAt___redArg(v___x_29_, v___x_34_, v_x_9_, v___x_43_);
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
v___x_45_ = lean_apply_3(v___x_137__overap_44_, v_a_11_, v_a_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_45_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_45_);
lean_dec_ref(v___x_45_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___boxed(lean_object* v_k_46_, lean_object* v_x_47_, lean_object* v_name_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit(v_k_46_, v_x_47_, v_name_48_, v_a_49_, v_a_50_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec_ref(v_name_48_);
lean_dec(v_k_46_);
return v_res_52_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_53_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__0);
v___x_55_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1);
v___x_57_ = lean_unsigned_to_nat(0u);
v___x_58_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
lean_ctor_set(v___x_58_, 2, v___x_57_);
lean_ctor_set(v___x_58_, 3, v___x_57_);
lean_ctor_set(v___x_58_, 4, v___x_56_);
lean_ctor_set(v___x_58_, 5, v___x_56_);
lean_ctor_set(v___x_58_, 6, v___x_56_);
lean_ctor_set(v___x_58_, 7, v___x_56_);
lean_ctor_set(v___x_58_, 8, v___x_56_);
lean_ctor_set(v___x_58_, 9, v___x_56_);
lean_ctor_set(v___x_58_, 10, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = lean_unsigned_to_nat(32u);
v___x_60_ = lean_mk_empty_array_with_capacity(v___x_59_);
v___x_61_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
return v___x_61_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_62_ = ((size_t)5ULL);
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = lean_unsigned_to_nat(32u);
v___x_65_ = lean_mk_empty_array_with_capacity(v___x_64_);
v___x_66_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__3);
v___x_67_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v___x_65_);
lean_ctor_set(v___x_67_, 2, v___x_63_);
lean_ctor_set(v___x_67_, 3, v___x_63_);
lean_ctor_set_usize(v___x_67_, 4, v___x_62_);
return v___x_67_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_68_ = lean_box(1);
v___x_69_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__4);
v___x_70_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__1);
v___x_71_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_71_, 0, v___x_70_);
lean_ctor_set(v___x_71_, 1, v___x_69_);
lean_ctor_set(v___x_71_, 2, v___x_68_);
return v___x_71_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1(lean_object* v_msgData_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___x_76_; lean_object* v_toCold_77_; lean_object* v_env_78_; lean_object* v_options_79_; uint8_t v___x_80_; lean_object* v_env_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v_tag_86_; 
v___x_76_ = lean_st_ref_get(v___y_74_);
v_toCold_77_ = lean_ctor_get(v___y_73_, 0);
v_env_78_ = lean_ctor_get(v___x_76_, 0);
lean_inc_ref(v_env_78_);
lean_dec(v___x_76_);
v_options_79_ = lean_ctor_get(v_toCold_77_, 2);
v___x_80_ = 0;
v_env_81_ = l_Lean_Environment_setRecordingDeps(v_env_78_, v___x_80_);
v___x_82_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__2);
v___x_83_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_79_);
v___x_84_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_84_, 0, v_env_81_);
lean_ctor_set(v___x_84_, 1, v___x_82_);
lean_ctor_set(v___x_84_, 2, v___x_83_);
lean_ctor_set(v___x_84_, 3, v_options_79_);
v___x_85_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v_msgData_72_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
lean_object* v_res_91_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1(v_msgData_87_, v___y_88_, v___y_89_);
v_res_91_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_91_, 0, _res.v0);
}
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(lean_object* v_msg_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
lean_object* v_ref_96_; lean_object* v___y_97_; uint8_t v___y_98_; lean_object* v___x_99_; uint8_t v_tag_100_; 
v_ref_96_ = lean_ctor_get(v___y_93_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1(v_msg_92_, v___y_93_, v___y_94_);
v___y_97_ = _res.v0;
v___y_98_ = _res.v1;
}
lean_inc(v_ref_96_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v_ref_96_);
lean_ctor_set(v___x_99_, 1, v___y_97_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___x_99_, v_tag_100_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg___boxed(lean_object* v_msg_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(v_msg_101_, v___y_102_, v___y_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(lean_object* v_ref_106_, lean_object* v_msg_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_toCold_111_; lean_object* v_currRecDepth_112_; lean_object* v_ref_113_; uint16_t v_optionFlags_114_; uint8_t v_suppressElabErrors_115_; uint8_t v_checkDeprecated_116_; uint8_t v_isRecordingDeps_117_; lean_object* v_ref_118_; lean_object* v___x_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v_toCold_111_ = lean_ctor_get(v___y_108_, 0);
v_currRecDepth_112_ = lean_ctor_get(v___y_108_, 1);
v_ref_113_ = lean_ctor_get(v___y_108_, 2);
v_optionFlags_114_ = lean_ctor_get_uint16(v___y_108_, sizeof(void*)*3);
v_suppressElabErrors_115_ = lean_ctor_get_uint8(v___y_108_, sizeof(void*)*3 + 2);
v_checkDeprecated_116_ = lean_ctor_get_uint8(v___y_108_, sizeof(void*)*3 + 3);
v_isRecordingDeps_117_ = lean_ctor_get_uint8(v___y_108_, sizeof(void*)*3 + 4);
v_ref_118_ = l_Lean_replaceRef(v_ref_106_, v_ref_113_);
lean_inc(v_currRecDepth_112_);
lean_inc_ref(v_toCold_111_);
v___x_119_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_119_, 0, v_toCold_111_);
lean_ctor_set(v___x_119_, 1, v_currRecDepth_112_);
lean_ctor_set(v___x_119_, 2, v_ref_118_);
lean_ctor_set_uint16(v___x_119_, sizeof(void*)*3, v_optionFlags_114_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*3 + 2, v_suppressElabErrors_115_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*3 + 3, v_checkDeprecated_116_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*3 + 4, v_isRecordingDeps_117_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(v_msg_107_, v___x_119_, v___y_109_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
lean_dec_ref_known(v___x_119_, 3);
struct lean_results_1 _res = {v___y_120_, v___y_121_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg___boxed(lean_object* v_ref_122_, lean_object* v_msg_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_ref_122_, v_msg_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v_ref_122_);
return v_res_127_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__4));
v___x_137_ = l_Lean_stringToMessageData(v___x_136_);
return v___x_137_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean(lean_object* v_x_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_152_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3));
lean_inc(v_x_148_);
v___x_153_ = l_Lean_Syntax_isOfKind(v_x_148_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___y_155_; uint8_t v___y_156_; 
v___x_154_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_148_, v___x_154_, v_a_149_, v_a_150_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
lean_dec(v_x_148_);
struct lean_results_1 _res = {v___y_155_, v___y_156_};
return _res;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_157_ = lean_unsigned_to_nat(0u);
v___x_158_ = l_Lean_Syntax_getArg(v_x_148_, v___x_157_);
v___x_159_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__7));
lean_inc(v___x_158_);
v___x_160_ = l_Lean_Syntax_isOfKind(v___x_158_, v___x_159_);
if (v___x_160_ == 0)
{
lean_object* v___x_161_; uint8_t v___x_162_; 
v___x_161_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__9));
v___x_162_ = l_Lean_Syntax_isOfKind(v___x_158_, v___x_161_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___y_164_; uint8_t v___y_165_; 
v___x_163_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__5);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_148_, v___x_163_, v_a_149_, v_a_150_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
lean_dec(v_x_148_);
struct lean_results_1 _res = {v___y_164_, v___y_165_};
return _res;
}
else
{
uint8_t v_tag_166_; lean_object* v___x_167_; 
lean_dec(v_x_148_);
v_tag_166_ = 0;
v___x_167_ = lean_box(v___x_160_);
struct lean_results_1 _res = {v___x_167_, v_tag_166_};
return _res;
}
}
else
{
uint8_t v_tag_168_; lean_object* v___x_169_; 
lean_dec(v___x_158_);
lean_dec(v_x_148_);
v_tag_168_ = 0;
v___x_169_ = lean_box(v___x_160_);
struct lean_results_1 _res = {v___x_169_, v_tag_168_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___boxed(lean_object* v_x_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean(v_x_170_, v_a_171_, v_a_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0(lean_object* v_00_u03b1_175_, lean_object* v_ref_176_, lean_object* v_msg_177_, lean_object* v___y_178_, lean_object* v___y_179_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_ref_176_, v_msg_177_, v___y_178_, v___y_179_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___boxed(lean_object* v_00_u03b1_183_, lean_object* v_ref_184_, lean_object* v_msg_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0(v_00_u03b1_183_, v_ref_184_, v_msg_185_, v___y_186_, v___y_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v_ref_184_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0(lean_object* v_00_u03b1_190_, lean_object* v_msg_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(v_msg_191_, v___y_192_, v___y_193_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___boxed(lean_object* v_00_u03b1_197_, lean_object* v_msg_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v_res_202_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0(v_00_u03b1_197_, v_msg_198_, v___y_199_, v___y_200_);
v_res_202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_202_, 0, _res.v0);
}
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg(lean_object* v___x_203_, lean_object* v_s_204_, lean_object* v_a_205_, lean_object* v_b_206_){
_start:
{
uint8_t v_decide_207_; 
v_decide_207_ = lean_nat_dec_eq(v_a_205_, v___x_203_);
if (v_decide_207_ == 0)
{
uint32_t v___x_208_; lean_object* v___x_209_; uint32_t v___x_210_; uint8_t v___x_211_; 
v___x_208_ = lean_string_utf8_get_fast(v_s_204_, v_a_205_);
v___x_209_ = lean_string_utf8_next_fast(v_s_204_, v_a_205_);
lean_dec(v_a_205_);
v___x_210_ = 95;
v___x_211_ = lean_uint32_dec_eq(v___x_208_, v___x_210_);
if (v___x_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___x_213_; uint32_t v___x_214_; uint32_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_212_ = lean_unsigned_to_nat(10u);
v___x_213_ = lean_nat_mul(v_b_206_, v___x_212_);
lean_dec(v_b_206_);
v___x_214_ = 48;
v___x_215_ = lean_uint32_sub(v___x_208_, v___x_214_);
v___x_216_ = lean_uint32_to_nat(v___x_215_);
v___x_217_ = lean_nat_add(v___x_213_, v___x_216_);
lean_dec(v___x_216_);
lean_dec(v___x_213_);
v_a_205_ = v___x_209_;
v_b_206_ = v___x_217_;
goto _start;
}
else
{
v_a_205_ = v___x_209_;
goto _start;
}
}
else
{
lean_dec(v_a_205_);
return v_b_206_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg___boxed(lean_object* v___x_220_, lean_object* v_s_221_, lean_object* v_a_222_, lean_object* v_b_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg(v___x_220_, v_s_221_, v_a_222_, v_b_223_);
lean_dec_ref(v_s_221_);
lean_dec(v___x_220_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum(lean_object* v_s_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lean_string_utf8_byte_size(v_s_225_);
v___x_228_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg(v___x_227_, v_s_225_, v___x_226_, v___x_226_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum___boxed(lean_object* v_s_229_){
_start:
{
lean_object* v_res_230_; 
v_res_230_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum(v_s_229_);
lean_dec_ref(v_s_229_);
return v_res_230_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0(lean_object* v___x_231_, lean_object* v___x_232_, lean_object* v_s_233_, lean_object* v_inst_234_, lean_object* v_R_235_, lean_object* v_a_236_, lean_object* v_b_237_, lean_object* v_c_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___redArg(v___x_232_, v_s_233_, v_a_236_, v_b_237_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0___boxed(lean_object* v___x_240_, lean_object* v___x_241_, lean_object* v_s_242_, lean_object* v_inst_243_, lean_object* v_R_244_, lean_object* v_a_245_, lean_object* v_b_246_, lean_object* v_c_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum_spec__0(v___x_240_, v___x_241_, v_s_242_, v_inst_243_, v_R_244_, v_a_245_, v_b_246_, v_c_247_);
lean_dec_ref(v_s_242_);
lean_dec(v___x_241_);
lean_dec_ref(v___x_240_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeSign(lean_object* v_s_249_){
_start:
{
uint32_t v___y_251_; lean_object* v___x_274_; lean_object* v___x_275_; uint8_t v_decide_276_; 
v___x_274_ = lean_unsigned_to_nat(0u);
v___x_275_ = lean_string_utf8_byte_size(v_s_249_);
v_decide_276_ = lean_nat_dec_eq(v___x_274_, v___x_275_);
if (v_decide_276_ == 0)
{
uint32_t v___x_277_; 
v___x_277_ = lean_string_utf8_get_fast(v_s_249_, v___x_274_);
v___y_251_ = v___x_277_;
goto v___jp_250_;
}
else
{
uint32_t v___x_278_; 
v___x_278_ = 65;
v___y_251_ = v___x_278_;
goto v___jp_250_;
}
v___jp_250_:
{
uint32_t v___x_252_; uint8_t v___x_253_; 
v___x_252_ = 45;
v___x_253_ = lean_uint32_dec_eq(v___y_251_, v___x_252_);
if (v___x_253_ == 0)
{
uint32_t v___x_254_; uint8_t v___x_255_; 
v___x_254_ = 43;
v___x_255_ = lean_uint32_dec_eq(v___y_251_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_256_ = lean_box(v___x_255_);
v___x_257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_257_, 0, v___x_256_);
lean_ctor_set(v___x_257_, 1, v_s_249_);
return v___x_257_;
}
else
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_258_ = lean_unsigned_to_nat(1u);
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = lean_string_utf8_byte_size(v_s_249_);
lean_inc_ref(v_s_249_);
v___x_261_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_261_, 0, v_s_249_);
lean_ctor_set(v___x_261_, 1, v___x_259_);
lean_ctor_set(v___x_261_, 2, v___x_260_);
v___x_262_ = l_String_Slice_Pos_nextn(v___x_261_, v___x_259_, v___x_258_);
lean_dec_ref_known(v___x_261_, 3);
v___x_263_ = lean_string_utf8_extract_fast(v_s_249_, v___x_262_, v___x_260_);
lean_dec(v___x_262_);
lean_dec_ref(v_s_249_);
v___x_264_ = lean_box(v___x_253_);
v___x_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_265_, 0, v___x_264_);
lean_ctor_set(v___x_265_, 1, v___x_263_);
return v___x_265_;
}
}
else
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_266_ = lean_unsigned_to_nat(1u);
v___x_267_ = lean_unsigned_to_nat(0u);
v___x_268_ = lean_string_utf8_byte_size(v_s_249_);
lean_inc_ref(v_s_249_);
v___x_269_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_269_, 0, v_s_249_);
lean_ctor_set(v___x_269_, 1, v___x_267_);
lean_ctor_set(v___x_269_, 2, v___x_268_);
v___x_270_ = l_String_Slice_Pos_nextn(v___x_269_, v___x_267_, v___x_266_);
lean_dec_ref_known(v___x_269_, 3);
v___x_271_ = lean_string_utf8_extract_fast(v_s_249_, v___x_270_, v___x_268_);
lean_dec(v___x_270_);
lean_dec_ref(v_s_249_);
v___x_272_ = lean_box(v___x_253_);
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
lean_ctor_set(v___x_273_, 1, v___x_271_);
return v___x_273_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecInt(lean_object* v_s_279_){
_start:
{
lean_object* v_snd_281_; uint32_t v___y_285_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v_decide_306_; 
v___x_304_ = lean_unsigned_to_nat(0u);
v___x_305_ = lean_string_utf8_byte_size(v_s_279_);
v_decide_306_ = lean_nat_dec_eq(v___x_304_, v___x_305_);
if (v_decide_306_ == 0)
{
uint32_t v___x_307_; 
v___x_307_ = lean_string_utf8_get_fast(v_s_279_, v___x_304_);
v___y_285_ = v___x_307_;
goto v___jp_284_;
}
else
{
uint32_t v___x_308_; 
v___x_308_ = 65;
v___y_285_ = v___x_308_;
goto v___jp_284_;
}
v___jp_280_:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum(v_snd_281_);
lean_dec_ref(v_snd_281_);
v___x_283_ = lean_nat_to_int(v___x_282_);
return v___x_283_;
}
v___jp_284_:
{
uint32_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = 45;
v___x_287_ = lean_uint32_dec_eq(v___y_285_, v___x_286_);
if (v___x_287_ == 0)
{
uint32_t v___x_288_; uint8_t v___x_289_; 
v___x_288_ = 43;
v___x_289_ = lean_uint32_dec_eq(v___y_285_, v___x_288_);
if (v___x_289_ == 0)
{
v_snd_281_ = v_s_279_;
goto v___jp_280_;
}
else
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_string_utf8_byte_size(v_s_279_);
lean_inc_ref(v_s_279_);
v___x_293_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_293_, 0, v_s_279_);
lean_ctor_set(v___x_293_, 1, v___x_291_);
lean_ctor_set(v___x_293_, 2, v___x_292_);
v___x_294_ = l_String_Slice_Pos_nextn(v___x_293_, v___x_291_, v___x_290_);
lean_dec_ref_known(v___x_293_, 3);
v___x_295_ = lean_string_utf8_extract_fast(v_s_279_, v___x_294_, v___x_292_);
lean_dec(v___x_294_);
lean_dec_ref(v_s_279_);
v_snd_281_ = v___x_295_;
goto v___jp_280_;
}
}
else
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_296_ = lean_unsigned_to_nat(1u);
v___x_297_ = lean_unsigned_to_nat(0u);
v___x_298_ = lean_string_utf8_byte_size(v_s_279_);
lean_inc_ref(v_s_279_);
v___x_299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_299_, 0, v_s_279_);
lean_ctor_set(v___x_299_, 1, v___x_297_);
lean_ctor_set(v___x_299_, 2, v___x_298_);
v___x_300_ = l_String_Slice_Pos_nextn(v___x_299_, v___x_297_, v___x_296_);
lean_dec_ref_known(v___x_299_, 3);
v___x_301_ = lean_string_utf8_extract_fast(v_s_279_, v___x_300_, v___x_298_);
lean_dec(v___x_300_);
lean_dec_ref(v_s_279_);
v___x_302_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecNum(v___x_301_);
lean_dec_ref(v___x_301_);
v___x_303_ = l_Int_negOfNat(v___x_302_);
lean_dec(v___x_302_);
return v___x_303_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt(lean_object* v_x_319_, lean_object* v_a_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_a_324_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1));
v___x_328_ = l_Lean_Syntax_isLit_x3f(v___x_327_, v_x_319_);
if (lean_obj_tag(v___x_328_) == 1)
{
lean_object* v_val_329_; 
v_val_329_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_val_329_);
lean_dec_ref_known(v___x_328_, 1);
v_a_324_ = v_val_329_;
goto v___jp_323_;
}
else
{
lean_object* v___x_330_; lean_object* v___y_331_; uint8_t v___y_332_; uint8_t v_tag_333_; 
lean_dec(v___x_328_);
v___x_330_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_319_, v___x_330_, v_a_320_, v_a_321_);
v___y_331_ = _res.v0;
v___y_332_ = _res.v1;
}
v_tag_333_ = 1;
struct lean_results_1 _res = {v___y_331_, v_tag_333_};
return _res;
}
v___jp_323_:
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
v___x_325_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecInt(v_a_324_);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___boxed(lean_object* v_x_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
lean_object* v_res_338_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt(v_x_334_, v_a_335_, v_a_336_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
lean_dec(v_x_334_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg(lean_object* v___x_339_, lean_object* v_s_340_, lean_object* v_a_341_, lean_object* v_b_342_){
_start:
{
uint8_t v_decide_343_; 
v_decide_343_ = lean_nat_dec_eq(v_a_341_, v___x_339_);
if (v_decide_343_ == 0)
{
lean_object* v_fst_344_; lean_object* v_snd_345_; uint32_t v___x_346_; lean_object* v___x_347_; uint32_t v___x_348_; uint8_t v___x_349_; 
v_fst_344_ = lean_ctor_get(v_b_342_, 0);
v_snd_345_ = lean_ctor_get(v_b_342_, 1);
v___x_346_ = lean_string_utf8_get_fast(v_s_340_, v_a_341_);
v___x_347_ = lean_string_utf8_next_fast(v_s_340_, v_a_341_);
lean_dec(v_a_341_);
v___x_348_ = 95;
v___x_349_ = lean_uint32_dec_eq(v___x_346_, v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_372_; 
lean_inc(v_snd_345_);
lean_inc(v_fst_344_);
v_isSharedCheck_372_ = !lean_is_exclusive(v_b_342_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; lean_object* v_unused_374_; 
v_unused_373_ = lean_ctor_get(v_b_342_, 1);
lean_dec(v_unused_373_);
v_unused_374_ = lean_ctor_get(v_b_342_, 0);
lean_dec(v_unused_374_);
v___x_351_ = v_b_342_;
v_isShared_352_ = v_isSharedCheck_372_;
goto v_resetjp_350_;
}
else
{
lean_dec(v_b_342_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_372_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
uint32_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = 46;
v___x_354_ = lean_uint32_dec_eq(v___x_346_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_356_; uint32_t v___x_357_; uint32_t v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_355_ = lean_unsigned_to_nat(10u);
v___x_356_ = lean_nat_mul(v_fst_344_, v___x_355_);
lean_dec(v_fst_344_);
v___x_357_ = 48;
v___x_358_ = lean_uint32_sub(v___x_346_, v___x_357_);
v___x_359_ = lean_uint32_to_nat(v___x_358_);
v___x_360_ = lean_nat_add(v___x_356_, v___x_359_);
lean_dec(v___x_359_);
lean_dec(v___x_356_);
v___x_361_ = lean_unsigned_to_nat(1u);
v___x_362_ = lean_nat_add(v_snd_345_, v___x_361_);
lean_dec(v_snd_345_);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 1, v___x_362_);
lean_ctor_set(v___x_351_, 0, v___x_360_);
v___x_364_ = v___x_351_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_360_);
lean_ctor_set(v_reuseFailAlloc_366_, 1, v___x_362_);
v___x_364_ = v_reuseFailAlloc_366_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
v_a_341_ = v___x_347_;
v_b_342_ = v___x_364_;
goto _start;
}
}
else
{
lean_object* v___x_367_; lean_object* v___x_369_; 
lean_dec(v_snd_345_);
v___x_367_ = lean_unsigned_to_nat(0u);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 1, v___x_367_);
v___x_369_ = v___x_351_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_fst_344_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v___x_367_);
v___x_369_ = v_reuseFailAlloc_371_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
v_a_341_ = v___x_347_;
v_b_342_ = v___x_369_;
goto _start;
}
}
}
}
else
{
v_a_341_ = v___x_347_;
goto _start;
}
}
else
{
lean_dec(v_a_341_);
return v_b_342_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg___boxed(lean_object* v___x_376_, lean_object* v_s_377_, lean_object* v_a_378_, lean_object* v_b_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg(v___x_376_, v_s_377_, v_a_378_, v_b_379_);
lean_dec_ref(v_s_377_);
lean_dec(v___x_376_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa(lean_object* v_s_381_){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v_fst_386_; lean_object* v_snd_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_string_utf8_byte_size(v_s_381_);
v___x_384_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_382_);
lean_ctor_set(v___x_384_, 1, v___x_383_);
v___x_385_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg(v___x_383_, v_s_381_, v___x_382_, v___x_384_);
v_fst_386_ = lean_ctor_get(v___x_385_, 0);
v_snd_387_ = lean_ctor_get(v___x_385_, 1);
v___x_388_ = lean_string_length(v_s_381_);
v___x_389_ = lean_nat_dec_le(v___x_388_, v_snd_387_);
if (v___x_389_ == 0)
{
return v___x_385_;
}
else
{
lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_396_; 
lean_inc(v_fst_386_);
v_isSharedCheck_396_ = !lean_is_exclusive(v___x_385_);
if (v_isSharedCheck_396_ == 0)
{
lean_object* v_unused_397_; lean_object* v_unused_398_; 
v_unused_397_ = lean_ctor_get(v___x_385_, 1);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v___x_385_, 0);
lean_dec(v_unused_398_);
v___x_391_ = v___x_385_;
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
else
{
lean_dec(v___x_385_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_396_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_394_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v___x_382_);
v___x_394_ = v___x_391_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v_fst_386_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v___x_382_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa___boxed(lean_object* v_s_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa(v_s_399_);
lean_dec_ref(v_s_399_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0(lean_object* v___x_401_, lean_object* v___x_402_, lean_object* v_s_403_, lean_object* v_inst_404_, lean_object* v_R_405_, lean_object* v_a_406_, lean_object* v_b_407_, lean_object* v_c_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___redArg(v___x_402_, v_s_403_, v_a_406_, v_b_407_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0___boxed(lean_object* v___x_410_, lean_object* v___x_411_, lean_object* v_s_412_, lean_object* v_inst_413_, lean_object* v_R_414_, lean_object* v_a_415_, lean_object* v_b_416_, lean_object* v_c_417_){
_start:
{
lean_object* v_res_418_; 
v_res_418_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa_spec__0(v___x_410_, v___x_411_, v_s_412_, v_inst_413_, v_R_414_, v_a_415_, v_b_416_, v_c_417_);
lean_dec_ref(v_s_412_);
lean_dec(v___x_411_);
lean_dec_ref(v___x_410_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg(){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___closed__0));
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg___boxed(lean_object* v___dummy_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg();
return v_res_424_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0(void){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___redArg();
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0(lean_object* v_s_426_){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0);
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___boxed(lean_object* v_s_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0(v_s_428_);
lean_dec_ref(v_s_428_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg(lean_object* v_s_430_, lean_object* v___x_431_, lean_object* v___x_432_, lean_object* v_a_433_, lean_object* v_b_434_){
_start:
{
lean_object* v_it_436_; lean_object* v_startInclusive_437_; lean_object* v_endExclusive_438_; 
if (!lean_is_scalar(v_a_433_))
{
lean_object* v_currPos_443_; lean_object* v_searcher_444_; lean_object* v___x_446_; uint8_t v_isShared_447_; uint8_t v_isSharedCheck_468_; 
v_currPos_443_ = lean_ctor_get(v_a_433_, 0);
v_searcher_444_ = lean_ctor_get(v_a_433_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v_a_433_);
if (v_isSharedCheck_468_ == 0)
{
v___x_446_ = v_a_433_;
v_isShared_447_ = v_isSharedCheck_468_;
goto v_resetjp_445_;
}
else
{
lean_inc(v_searcher_444_);
lean_inc(v_currPos_443_);
lean_dec(v_a_433_);
v___x_446_ = lean_box(0);
v_isShared_447_ = v_isSharedCheck_468_;
goto v_resetjp_445_;
}
v_resetjp_445_:
{
uint8_t v_decide_458_; 
v_decide_458_ = lean_nat_dec_eq(v_searcher_444_, v___x_432_);
if (v_decide_458_ == 0)
{
uint32_t v___x_459_; uint32_t v___x_460_; uint8_t v___x_461_; 
v___x_459_ = lean_string_utf8_get_fast(v_s_430_, v_searcher_444_);
v___x_460_ = 69;
v___x_461_ = lean_uint32_dec_eq(v___x_459_, v___x_460_);
if (v___x_461_ == 0)
{
uint32_t v___x_462_; uint8_t v___x_463_; 
v___x_462_ = 101;
v___x_463_ = lean_uint32_dec_eq(v___x_459_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; 
lean_del_object(v___x_446_);
v___x_464_ = lean_string_utf8_next_fast(v_s_430_, v_searcher_444_);
lean_dec(v_searcher_444_);
v___x_465_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_465_, 0, v_currPos_443_);
lean_ctor_set(v___x_465_, 1, v___x_464_);
v_a_433_ = v___x_465_;
goto _start;
}
else
{
goto v___jp_448_;
}
}
else
{
goto v___jp_448_;
}
}
else
{
lean_object* v___x_467_; 
lean_del_object(v___x_446_);
lean_dec(v_searcher_444_);
v___x_467_ = lean_box(1);
lean_inc(v___x_432_);
v_it_436_ = v___x_467_;
v_startInclusive_437_ = v_currPos_443_;
v_endExclusive_438_ = v___x_432_;
goto v___jp_435_;
}
v___jp_448_:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v_slice_452_; lean_object* v_nextIt_454_; 
v___x_449_ = lean_string_utf8_next_fast(v_s_430_, v_searcher_444_);
v___x_450_ = lean_nat_sub(v___x_449_, v_searcher_444_);
v___x_451_ = lean_nat_add(v_searcher_444_, v___x_450_);
lean_dec(v___x_450_);
v_slice_452_ = l_String_Slice_subslice_x21(v___x_431_, v_currPos_443_, v_searcher_444_);
lean_inc(v___x_451_);
if (v_isShared_447_ == 0)
{
lean_ctor_set(v___x_446_, 1, v___x_451_);
lean_ctor_set(v___x_446_, 0, v___x_451_);
v_nextIt_454_ = v___x_446_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_451_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v___x_451_);
v_nextIt_454_ = v_reuseFailAlloc_457_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
lean_object* v_startInclusive_455_; lean_object* v_endExclusive_456_; 
v_startInclusive_455_ = lean_ctor_get(v_slice_452_, 0);
lean_inc(v_startInclusive_455_);
v_endExclusive_456_ = lean_ctor_get(v_slice_452_, 1);
lean_inc(v_endExclusive_456_);
lean_dec_ref(v_slice_452_);
v_it_436_ = v_nextIt_454_;
v_startInclusive_437_ = v_startInclusive_455_;
v_endExclusive_438_ = v_endExclusive_456_;
goto v___jp_435_;
}
}
}
}
else
{
lean_dec(v___x_432_);
lean_dec_ref(v_s_430_);
return v_b_434_;
}
v___jp_435_:
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
lean_inc_ref(v_s_430_);
v___x_439_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_439_, 0, v_s_430_);
lean_ctor_set(v___x_439_, 1, v_startInclusive_437_);
lean_ctor_set(v___x_439_, 2, v_endExclusive_438_);
v___x_440_ = l_String_Slice_toString(v___x_439_);
lean_dec_ref_known(v___x_439_, 3);
v___x_441_ = lean_array_push(v_b_434_, v___x_440_);
v_a_433_ = v_it_436_;
v_b_434_ = v___x_441_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg___boxed(lean_object* v_s_469_, lean_object* v___x_470_, lean_object* v___x_471_, lean_object* v_a_472_, lean_object* v_b_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg(v_s_469_, v___x_470_, v___x_471_, v_a_472_, v_b_473_);
lean_dec_ref(v___x_470_);
return v_res_474_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = lean_nat_to_int(v___x_475_);
return v___x_476_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1(void){
_start:
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_477_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0);
v___x_478_ = lean_unsigned_to_nat(0u);
v___x_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___x_477_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp(lean_object* v_s_482_){
_start:
{
lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_485_ = lean_unsigned_to_nat(0u);
v___x_486_ = lean_string_utf8_byte_size(v_s_482_);
lean_inc_ref(v_s_482_);
v___x_487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_487_, 0, v_s_482_);
lean_ctor_set(v___x_487_, 1, v___x_485_);
lean_ctor_set(v___x_487_, 2, v___x_486_);
v___x_488_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__0___closed__0);
v___x_489_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__2));
v___x_490_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg(v_s_482_, v___x_487_, v___x_486_, v___x_488_, v___x_489_);
lean_dec_ref_known(v___x_487_, 3);
v___x_491_ = lean_array_to_list(v___x_490_);
if (lean_obj_tag(v___x_491_) == 1)
{
lean_object* v_tail_492_; 
v_tail_492_ = lean_ctor_get(v___x_491_, 1);
if (!lean_is_scalar(v_tail_492_))
{
lean_object* v_tail_505_; 
lean_inc_ref(v_tail_492_);
v_tail_505_ = lean_ctor_get(v_tail_492_, 1);
if (lean_obj_tag(v_tail_505_) == 0)
{
lean_object* v_head_506_; lean_object* v_head_507_; lean_object* v___x_508_; lean_object* v_fst_509_; lean_object* v_snd_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_520_; 
v_head_506_ = lean_ctor_get(v___x_491_, 0);
lean_inc(v_head_506_);
lean_dec_ref_known(v___x_491_, 2);
v_head_507_ = lean_ctor_get(v_tail_492_, 0);
lean_inc(v_head_507_);
lean_dec_ref_known(v_tail_492_, 2);
v___x_508_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa(v_head_506_);
lean_dec(v_head_506_);
v_fst_509_ = lean_ctor_get(v___x_508_, 0);
v_snd_510_ = lean_ctor_get(v___x_508_, 1);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_508_);
if (v_isSharedCheck_520_ == 0)
{
v___x_512_ = v___x_508_;
v_isShared_513_ = v_isSharedCheck_520_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_snd_510_);
lean_inc(v_fst_509_);
lean_dec(v___x_508_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_520_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v_exp_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v_exp_514_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeDecInt(v_head_507_);
v___x_515_ = l_Int_negOfNat(v_snd_510_);
lean_dec(v_snd_510_);
v___x_516_ = lean_int_add(v___x_515_, v_exp_514_);
lean_dec(v_exp_514_);
lean_dec(v___x_515_);
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 1, v___x_516_);
v___x_518_ = v___x_512_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_fst_509_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
}
else
{
lean_dec_ref_known(v_tail_492_, 2);
lean_dec_ref_known(v___x_491_, 2);
goto v___jp_483_;
}
}
else
{
lean_object* v_head_493_; lean_object* v___x_494_; lean_object* v_fst_495_; lean_object* v_snd_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_504_; 
v_head_493_ = lean_ctor_get(v___x_491_, 0);
lean_inc(v_head_493_);
lean_dec_ref_known(v___x_491_, 2);
v___x_494_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeMantissa(v_head_493_);
lean_dec(v_head_493_);
v_fst_495_ = lean_ctor_get(v___x_494_, 0);
v_snd_496_ = lean_ctor_get(v___x_494_, 1);
v_isSharedCheck_504_ = !lean_is_exclusive(v___x_494_);
if (v_isSharedCheck_504_ == 0)
{
v___x_498_ = v___x_494_;
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_snd_496_);
lean_inc(v_fst_495_);
lean_dec(v___x_494_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_500_ = l_Int_negOfNat(v_snd_496_);
lean_dec(v_snd_496_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 1, v___x_500_);
v___x_502_ = v___x_498_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_fst_495_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
else
{
lean_dec(v___x_491_);
goto v___jp_483_;
}
v___jp_483_:
{
lean_object* v___x_484_; 
v___x_484_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__1);
return v___x_484_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1(lean_object* v_s_521_, lean_object* v___x_522_, lean_object* v___x_523_, lean_object* v_inst_524_, lean_object* v_R_525_, lean_object* v_a_526_, lean_object* v_b_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___redArg(v_s_521_, v___x_522_, v___x_523_, v_a_526_, v_b_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1___boxed(lean_object* v_s_529_, lean_object* v___x_530_, lean_object* v___x_531_, lean_object* v_inst_532_, lean_object* v_R_533_, lean_object* v_a_534_, lean_object* v_b_535_){
_start:
{
lean_object* v_res_536_; 
v_res_536_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp_spec__1(v_s_529_, v___x_530_, v___x_531_, v_inst_532_, v_R_533_, v_a_534_, v_b_535_);
lean_dec_ref(v___x_530_);
return v_res_536_;
}
}
LEAN_EXPORT double l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat(lean_object* v_s_539_){
_start:
{
lean_object* v___x_540_; lean_object* v_fst_541_; lean_object* v_snd_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_540_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeSign(v_s_539_);
v_fst_541_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_fst_541_);
v_snd_542_ = lean_ctor_get(v___x_540_, 1);
lean_inc(v_snd_542_);
lean_dec_ref(v___x_540_);
v___x_543_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__0));
v___x_544_ = lean_string_dec_eq(v_snd_542_, v___x_543_);
if (v___x_544_ == 0)
{
lean_object* v___x_545_; uint8_t v___x_546_; 
v___x_545_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___closed__1));
v___x_546_ = lean_string_dec_eq(v_snd_542_, v___x_545_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; lean_object* v_fst_548_; lean_object* v_snd_549_; lean_object* v___x_550_; uint8_t v___x_551_; lean_object* v___x_552_; double v_flt_553_; uint8_t v___x_554_; 
v___x_547_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp(v_snd_542_);
v_fst_548_ = lean_ctor_get(v___x_547_, 0);
lean_inc(v_fst_548_);
v_snd_549_ = lean_ctor_get(v___x_547_, 1);
lean_inc(v_snd_549_);
lean_dec_ref(v___x_547_);
v___x_550_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFrExp___closed__0);
v___x_551_ = lean_int_dec_lt(v_snd_549_, v___x_550_);
v___x_552_ = lean_nat_abs(v_snd_549_);
lean_dec(v_snd_549_);
v_flt_553_ = l_Float_ofScientific(v_fst_548_, v___x_551_, v___x_552_);
v___x_554_ = lean_unbox(v_fst_541_);
lean_dec(v_fst_541_);
if (v___x_554_ == 0)
{
return v_flt_553_;
}
else
{
double v___x_555_; 
v___x_555_ = lean_float_negate(v_flt_553_);
return v___x_555_;
}
}
else
{
uint8_t v___x_556_; 
lean_dec(v_snd_542_);
v___x_556_ = lean_unbox(v_fst_541_);
lean_dec(v_fst_541_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; lean_object* v___x_558_; double v___x_559_; double v___x_560_; double v___x_561_; 
v___x_557_ = lean_unsigned_to_nat(0u);
v___x_558_ = lean_unsigned_to_nat(1u);
v___x_559_ = l_Float_ofScientific(v___x_557_, v___x_546_, v___x_558_);
v___x_560_ = lean_float_of_bits(0ULL);
v___x_561_ = lean_float_div(v___x_559_, v___x_560_);
return v___x_561_;
}
else
{
lean_object* v___x_562_; lean_object* v___x_563_; double v___x_564_; double v___x_565_; double v___x_566_; double v___x_567_; 
v___x_562_ = lean_unsigned_to_nat(0u);
v___x_563_ = lean_unsigned_to_nat(1u);
v___x_564_ = l_Float_ofScientific(v___x_562_, v___x_546_, v___x_563_);
v___x_565_ = lean_float_of_bits(0ULL);
v___x_566_ = lean_float_div(v___x_564_, v___x_565_);
v___x_567_ = lean_float_negate(v___x_566_);
return v___x_567_;
}
}
}
else
{
uint8_t v___x_568_; 
lean_dec(v_snd_542_);
v___x_568_ = lean_unbox(v_fst_541_);
lean_dec(v_fst_541_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; double v___x_571_; double v___x_572_; double v___x_573_; 
v___x_569_ = lean_unsigned_to_nat(10u);
v___x_570_ = lean_unsigned_to_nat(1u);
v___x_571_ = l_Float_ofScientific(v___x_569_, v___x_544_, v___x_570_);
v___x_572_ = lean_float_of_bits(0ULL);
v___x_573_ = lean_float_div(v___x_571_, v___x_572_);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; double v___x_576_; double v___x_577_; double v___x_578_; double v___x_579_; 
v___x_574_ = lean_unsigned_to_nat(10u);
v___x_575_ = lean_unsigned_to_nat(1u);
v___x_576_ = l_Float_ofScientific(v___x_574_, v___x_544_, v___x_575_);
v___x_577_ = lean_float_negate(v___x_576_);
v___x_578_ = lean_float_of_bits(0ULL);
v___x_579_ = lean_float_div(v___x_577_, v___x_578_);
return v___x_579_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat___boxed(lean_object* v_s_580_){
_start:
{
double v_res_581_; lean_object* v_r_582_; 
v_res_581_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat(v_s_580_);
v_r_582_ = lean_box_float(v_res_581_);
return v_r_582_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat(lean_object* v_x_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_a_598_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_602_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1));
v___x_603_ = l_Lean_Syntax_isLit_x3f(v___x_602_, v_x_593_);
if (lean_obj_tag(v___x_603_) == 1)
{
lean_object* v_val_604_; 
v_val_604_ = lean_ctor_get(v___x_603_, 0);
lean_inc(v_val_604_);
lean_dec_ref_known(v___x_603_, 1);
v_a_598_ = v_val_604_;
goto v___jp_597_;
}
else
{
lean_object* v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; uint8_t v_tag_608_; 
lean_dec(v___x_603_);
v___x_605_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_593_, v___x_605_, v_a_594_, v_a_595_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_608_};
return _res;
}
v___jp_597_:
{
double v___x_599_; uint8_t v_tag_600_; lean_object* v___x_601_; 
v___x_599_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeFloat(v_a_598_);
v_tag_600_ = 0;
v___x_601_ = lean_box_float(v___x_599_);
struct lean_results_1 _res = {v___x_601_, v_tag_600_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___boxed(lean_object* v_x_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat(v_x_609_, v_a_610_, v_a_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_x_609_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg(lean_object* v___x_614_, lean_object* v___x_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_b_618_){
_start:
{
lean_object* v___x_619_; uint8_t v_decide_620_; 
v___x_619_ = lean_nat_sub(v___x_614_, v___x_615_);
v_decide_620_ = lean_nat_dec_eq(v_a_617_, v___x_619_);
lean_dec(v___x_619_);
if (v_decide_620_ == 0)
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; uint32_t v___x_624_; uint32_t v___x_625_; uint8_t v___x_626_; 
v___x_621_ = lean_nat_add(v___x_615_, v_a_617_);
lean_dec(v_a_617_);
v___x_622_ = lean_string_utf8_next_fast(v_a_616_, v___x_621_);
v___x_623_ = lean_nat_sub(v___x_622_, v___x_615_);
v___x_624_ = lean_string_utf8_get_fast(v_a_616_, v___x_621_);
lean_dec(v___x_621_);
v___x_625_ = 95;
v___x_626_ = lean_uint32_dec_eq(v___x_624_, v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; lean_object* v___x_628_; uint32_t v___x_629_; uint32_t v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_627_ = lean_unsigned_to_nat(2u);
v___x_628_ = lean_nat_mul(v_b_618_, v___x_627_);
lean_dec(v_b_618_);
v___x_629_ = 48;
v___x_630_ = lean_uint32_sub(v___x_624_, v___x_629_);
v___x_631_ = lean_uint32_to_nat(v___x_630_);
v___x_632_ = lean_nat_add(v___x_628_, v___x_631_);
lean_dec(v___x_631_);
lean_dec(v___x_628_);
v_a_617_ = v___x_623_;
v_b_618_ = v___x_632_;
goto _start;
}
else
{
v_a_617_ = v___x_623_;
goto _start;
}
}
else
{
lean_dec(v_a_617_);
return v_b_618_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg___boxed(lean_object* v___x_635_, lean_object* v___x_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_b_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg(v___x_635_, v___x_636_, v_a_637_, v_a_638_, v_b_639_);
lean_dec_ref(v_a_637_);
lean_dec(v___x_636_);
lean_dec(v___x_635_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum(lean_object* v_x_651_, lean_object* v_a_652_, lean_object* v_a_653_){
_start:
{
lean_object* v_a_656_; lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_664_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1));
v___x_665_ = l_Lean_Syntax_isLit_x3f(v___x_664_, v_x_651_);
if (lean_obj_tag(v___x_665_) == 1)
{
lean_object* v_val_666_; 
v_val_666_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_val_666_);
lean_dec_ref_known(v___x_665_, 1);
v_a_656_ = v_val_666_;
goto v___jp_655_;
}
else
{
lean_object* v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; uint8_t v_tag_670_; 
lean_dec(v___x_665_);
v___x_667_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_651_, v___x_667_, v_a_652_, v_a_653_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
v_tag_670_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_670_};
return _res;
}
v___jp_655_:
{
lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v_tag_663_; 
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_unsigned_to_nat(2u);
v___x_659_ = lean_string_utf8_byte_size(v_a_656_);
lean_inc_ref(v_a_656_);
v___x_660_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_660_, 0, v_a_656_);
lean_ctor_set(v___x_660_, 1, v___x_657_);
lean_ctor_set(v___x_660_, 2, v___x_659_);
v___x_661_ = l_String_Slice_Pos_nextn(v___x_660_, v___x_657_, v___x_658_);
lean_dec_ref_known(v___x_660_, 3);
v___x_662_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg(v___x_659_, v___x_661_, v_a_656_, v___x_657_, v___x_657_);
lean_dec_ref(v_a_656_);
lean_dec(v___x_661_);
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___boxed(lean_object* v_x_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum(v_x_671_, v_a_672_, v_a_673_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v_a_673_);
lean_dec_ref(v_a_672_);
lean_dec(v_x_671_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0(lean_object* v___x_676_, lean_object* v___x_677_, lean_object* v___x_678_, lean_object* v_a_679_, lean_object* v_inst_680_, lean_object* v_R_681_, lean_object* v_a_682_, lean_object* v_b_683_, lean_object* v_c_684_){
_start:
{
lean_object* v___x_685_; 
v___x_685_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___redArg(v___x_676_, v___x_677_, v_a_679_, v_a_682_, v_b_683_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0___boxed(lean_object* v___x_686_, lean_object* v___x_687_, lean_object* v___x_688_, lean_object* v_a_689_, lean_object* v_inst_690_, lean_object* v_R_691_, lean_object* v_a_692_, lean_object* v_b_693_, lean_object* v_c_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum_spec__0(v___x_686_, v___x_687_, v___x_688_, v_a_689_, v_inst_690_, v_R_691_, v_a_692_, v_b_693_, v_c_694_);
lean_dec_ref(v_a_689_);
lean_dec_ref(v___x_688_);
lean_dec(v___x_687_);
lean_dec(v___x_686_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg(lean_object* v___x_696_, lean_object* v___x_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_b_700_){
_start:
{
lean_object* v___x_701_; uint8_t v_decide_702_; 
v___x_701_ = lean_nat_sub(v___x_696_, v___x_697_);
v_decide_702_ = lean_nat_dec_eq(v_a_699_, v___x_701_);
lean_dec(v___x_701_);
if (v_decide_702_ == 0)
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; uint32_t v___x_706_; uint32_t v___x_707_; uint8_t v___x_708_; 
v___x_703_ = lean_nat_add(v___x_697_, v_a_699_);
lean_dec(v_a_699_);
v___x_704_ = lean_string_utf8_next_fast(v_a_698_, v___x_703_);
v___x_705_ = lean_nat_sub(v___x_704_, v___x_697_);
v___x_706_ = lean_string_utf8_get_fast(v_a_698_, v___x_703_);
lean_dec(v___x_703_);
v___x_707_ = 95;
v___x_708_ = lean_uint32_dec_eq(v___x_706_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; uint32_t v___x_711_; uint32_t v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_709_ = lean_unsigned_to_nat(8u);
v___x_710_ = lean_nat_mul(v_b_700_, v___x_709_);
lean_dec(v_b_700_);
v___x_711_ = 48;
v___x_712_ = lean_uint32_sub(v___x_706_, v___x_711_);
v___x_713_ = lean_uint32_to_nat(v___x_712_);
v___x_714_ = lean_nat_add(v___x_710_, v___x_713_);
lean_dec(v___x_713_);
lean_dec(v___x_710_);
v_a_699_ = v___x_705_;
v_b_700_ = v___x_714_;
goto _start;
}
else
{
v_a_699_ = v___x_705_;
goto _start;
}
}
else
{
lean_dec(v_a_699_);
return v_b_700_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg___boxed(lean_object* v___x_717_, lean_object* v___x_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_b_721_){
_start:
{
lean_object* v_res_722_; 
v_res_722_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg(v___x_717_, v___x_718_, v_a_719_, v_a_720_, v_b_721_);
lean_dec_ref(v_a_719_);
lean_dec(v___x_718_);
lean_dec(v___x_717_);
return v_res_722_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum(lean_object* v_x_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_a_738_; lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1));
v___x_747_ = l_Lean_Syntax_isLit_x3f(v___x_746_, v_x_733_);
if (lean_obj_tag(v___x_747_) == 1)
{
lean_object* v_val_748_; 
v_val_748_ = lean_ctor_get(v___x_747_, 0);
lean_inc(v_val_748_);
lean_dec_ref_known(v___x_747_, 1);
v_a_738_ = v_val_748_;
goto v___jp_737_;
}
else
{
lean_object* v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; uint8_t v_tag_752_; 
lean_dec(v___x_747_);
v___x_749_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_733_, v___x_749_, v_a_734_, v_a_735_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_752_};
return _res;
}
v___jp_737_:
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v_tag_745_; 
v___x_739_ = lean_unsigned_to_nat(0u);
v___x_740_ = lean_unsigned_to_nat(2u);
v___x_741_ = lean_string_utf8_byte_size(v_a_738_);
lean_inc_ref(v_a_738_);
v___x_742_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_742_, 0, v_a_738_);
lean_ctor_set(v___x_742_, 1, v___x_739_);
lean_ctor_set(v___x_742_, 2, v___x_741_);
v___x_743_ = l_String_Slice_Pos_nextn(v___x_742_, v___x_739_, v___x_740_);
lean_dec_ref_known(v___x_742_, 3);
v___x_744_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg(v___x_741_, v___x_743_, v_a_738_, v___x_739_, v___x_739_);
lean_dec_ref(v_a_738_);
lean_dec(v___x_743_);
v_tag_745_ = 0;
struct lean_results_1 _res = {v___x_744_, v_tag_745_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___boxed(lean_object* v_x_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum(v_x_753_, v_a_754_, v_a_755_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_x_753_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0(lean_object* v___x_758_, lean_object* v___x_759_, lean_object* v___x_760_, lean_object* v_a_761_, lean_object* v_inst_762_, lean_object* v_R_763_, lean_object* v_a_764_, lean_object* v_b_765_, lean_object* v_c_766_){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___redArg(v___x_758_, v___x_759_, v_a_761_, v_a_764_, v_b_765_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0___boxed(lean_object* v___x_768_, lean_object* v___x_769_, lean_object* v___x_770_, lean_object* v_a_771_, lean_object* v_inst_772_, lean_object* v_R_773_, lean_object* v_a_774_, lean_object* v_b_775_, lean_object* v_c_776_){
_start:
{
lean_object* v_res_777_; 
v_res_777_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum_spec__0(v___x_768_, v___x_769_, v___x_770_, v_a_771_, v_inst_772_, v_R_773_, v_a_774_, v_b_775_, v_c_776_);
lean_dec_ref(v_a_771_);
lean_dec_ref(v___x_770_);
lean_dec(v___x_769_);
lean_dec(v___x_768_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit(uint32_t v_c_778_){
_start:
{
uint32_t v___x_779_; uint8_t v___x_780_; 
v___x_779_ = 57;
v___x_780_ = lean_uint32_dec_le(v_c_778_, v___x_779_);
if (v___x_780_ == 0)
{
uint32_t v___x_781_; uint8_t v___x_782_; 
v___x_781_ = 70;
v___x_782_ = lean_uint32_dec_le(v_c_778_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; uint32_t v___x_784_; uint32_t v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_783_ = lean_unsigned_to_nat(10u);
v___x_784_ = 97;
v___x_785_ = lean_uint32_sub(v_c_778_, v___x_784_);
v___x_786_ = lean_uint32_to_nat(v___x_785_);
v___x_787_ = lean_nat_add(v___x_783_, v___x_786_);
lean_dec(v___x_786_);
return v___x_787_;
}
else
{
lean_object* v___x_788_; uint32_t v___x_789_; uint32_t v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v___x_788_ = lean_unsigned_to_nat(10u);
v___x_789_ = 65;
v___x_790_ = lean_uint32_sub(v_c_778_, v___x_789_);
v___x_791_ = lean_uint32_to_nat(v___x_790_);
v___x_792_ = lean_nat_add(v___x_788_, v___x_791_);
lean_dec(v___x_791_);
return v___x_792_;
}
}
else
{
uint32_t v___x_793_; uint32_t v___x_794_; lean_object* v___x_795_; 
v___x_793_ = 48;
v___x_794_ = lean_uint32_sub(v_c_778_, v___x_793_);
v___x_795_ = lean_uint32_to_nat(v___x_794_);
return v___x_795_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit___boxed(lean_object* v_c_796_){
_start:
{
uint32_t v_c_boxed_797_; lean_object* v_res_798_; 
v_c_boxed_797_ = lean_unbox_uint32(v_c_796_);
lean_dec(v_c_796_);
v_res_798_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit(v_c_boxed_797_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg(lean_object* v___x_799_, lean_object* v___x_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_b_803_){
_start:
{
lean_object* v___x_804_; uint8_t v_decide_805_; 
v___x_804_ = lean_nat_sub(v___x_799_, v___x_800_);
v_decide_805_ = lean_nat_dec_eq(v_a_802_, v___x_804_);
lean_dec(v___x_804_);
if (v_decide_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; uint32_t v___x_809_; uint32_t v___x_810_; uint8_t v___x_811_; 
v___x_806_ = lean_nat_add(v___x_800_, v_a_802_);
lean_dec(v_a_802_);
v___x_807_ = lean_string_utf8_next_fast(v_a_801_, v___x_806_);
v___x_808_ = lean_nat_sub(v___x_807_, v___x_800_);
v___x_809_ = lean_string_utf8_get_fast(v_a_801_, v___x_806_);
lean_dec(v___x_806_);
v___x_810_ = 95;
v___x_811_ = lean_uint32_dec_eq(v___x_809_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_812_ = lean_unsigned_to_nat(16u);
v___x_813_ = lean_nat_mul(v_b_803_, v___x_812_);
lean_dec(v_b_803_);
v___x_814_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit(v___x_809_);
v___x_815_ = lean_nat_add(v___x_813_, v___x_814_);
lean_dec(v___x_814_);
lean_dec(v___x_813_);
v_a_802_ = v___x_808_;
v_b_803_ = v___x_815_;
goto _start;
}
else
{
v_a_802_ = v___x_808_;
goto _start;
}
}
else
{
lean_dec(v_a_802_);
return v_b_803_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg___boxed(lean_object* v___x_818_, lean_object* v___x_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_b_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg(v___x_818_, v___x_819_, v_a_820_, v_a_821_, v_b_822_);
lean_dec_ref(v_a_820_);
lean_dec(v___x_819_);
lean_dec(v___x_818_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum(lean_object* v_x_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_a_839_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_847_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1));
v___x_848_ = l_Lean_Syntax_isLit_x3f(v___x_847_, v_x_834_);
if (lean_obj_tag(v___x_848_) == 1)
{
lean_object* v_val_849_; 
v_val_849_ = lean_ctor_get(v___x_848_, 0);
lean_inc(v_val_849_);
lean_dec_ref_known(v___x_848_, 1);
v_a_839_ = v_val_849_;
goto v___jp_838_;
}
else
{
lean_object* v___x_850_; lean_object* v___y_851_; uint8_t v___y_852_; uint8_t v_tag_853_; 
lean_dec(v___x_848_);
v___x_850_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_834_, v___x_850_, v_a_835_, v_a_836_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
v_tag_853_ = 1;
struct lean_results_1 _res = {v___y_851_, v_tag_853_};
return _res;
}
v___jp_838_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v_tag_846_; 
v___x_840_ = lean_unsigned_to_nat(0u);
v___x_841_ = lean_unsigned_to_nat(2u);
v___x_842_ = lean_string_utf8_byte_size(v_a_839_);
lean_inc_ref(v_a_839_);
v___x_843_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_843_, 0, v_a_839_);
lean_ctor_set(v___x_843_, 1, v___x_840_);
lean_ctor_set(v___x_843_, 2, v___x_842_);
v___x_844_ = l_String_Slice_Pos_nextn(v___x_843_, v___x_840_, v___x_841_);
lean_dec_ref_known(v___x_843_, 3);
v___x_845_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg(v___x_842_, v___x_844_, v_a_839_, v___x_840_, v___x_840_);
lean_dec_ref(v_a_839_);
lean_dec(v___x_844_);
v_tag_846_ = 0;
struct lean_results_1 _res = {v___x_845_, v_tag_846_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___boxed(lean_object* v_x_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_){
_start:
{
lean_object* v_res_858_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum(v_x_854_, v_a_855_, v_a_856_);
v_res_858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_858_, 0, _res.v0);
}
lean_dec(v_a_856_);
lean_dec_ref(v_a_855_);
lean_dec(v_x_854_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0(lean_object* v___x_859_, lean_object* v___x_860_, lean_object* v___x_861_, lean_object* v_a_862_, lean_object* v_inst_863_, lean_object* v_R_864_, lean_object* v_a_865_, lean_object* v_b_866_, lean_object* v_c_867_){
_start:
{
lean_object* v___x_868_; 
v___x_868_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___redArg(v___x_859_, v___x_860_, v_a_862_, v_a_865_, v_b_866_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0___boxed(lean_object* v___x_869_, lean_object* v___x_870_, lean_object* v___x_871_, lean_object* v_a_872_, lean_object* v_inst_873_, lean_object* v_R_874_, lean_object* v_a_875_, lean_object* v_b_876_, lean_object* v_c_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum_spec__0(v___x_869_, v___x_870_, v___x_871_, v_a_872_, v_inst_873_, v_R_874_, v_a_875_, v_b_876_, v_c_877_);
lean_dec_ref(v_a_872_);
lean_dec_ref(v___x_871_);
lean_dec(v___x_870_);
lean_dec(v___x_869_);
return v_res_878_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__0));
v___x_881_ = l_Lean_stringToMessageData(v___x_880_);
return v___x_881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime(lean_object* v_x_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_a_897_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3));
v___x_905_ = l_Lean_Syntax_isLit_x3f(v___x_904_, v_x_892_);
if (lean_obj_tag(v___x_905_) == 1)
{
lean_object* v_val_906_; 
v_val_906_ = lean_ctor_get(v___x_905_, 0);
lean_inc(v_val_906_);
lean_dec_ref_known(v___x_905_, 1);
v_a_897_ = v_val_906_;
goto v___jp_896_;
}
else
{
lean_object* v___x_907_; lean_object* v___y_908_; uint8_t v___y_909_; uint8_t v_tag_910_; 
lean_dec(v___x_905_);
v___x_907_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__6));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_892_, v___x_907_, v_a_893_, v_a_894_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
v_tag_910_ = 1;
struct lean_results_1 _res = {v___y_908_, v_tag_910_};
return _res;
}
v___jp_896_:
{
lean_object* v___x_898_; 
v___x_898_ = l_Lake_Toml_DateTime_ofString_x3f(v_a_897_);
if (lean_obj_tag(v___x_898_) == 1)
{
lean_object* v_val_899_; uint8_t v_tag_900_; 
v_val_899_ = lean_ctor_get(v___x_898_, 0);
lean_inc(v_val_899_);
lean_dec_ref_known(v___x_898_, 1);
v_tag_900_ = 0;
struct lean_results_1 _res = {v_val_899_, v_tag_900_};
return _res;
}
else
{
lean_object* v___x_901_; 
lean_dec(v___x_898_);
v___x_901_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__1);
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_892_, v___x_901_, v_a_893_, v_a_894_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___boxed(lean_object* v_x_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime(v_x_911_, v_a_912_, v_a_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec(v_x_911_);
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString(lean_object* v_x_926_, lean_object* v_a_927_, lean_object* v_a_928_){
_start:
{
lean_object* v_a_931_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_943_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1));
v___x_944_ = l_Lean_Syntax_isLit_x3f(v___x_943_, v_x_926_);
if (lean_obj_tag(v___x_944_) == 1)
{
lean_object* v_val_945_; 
v_val_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_val_945_);
lean_dec_ref_known(v___x_944_, 1);
v_a_931_ = v_val_945_;
goto v___jp_930_;
}
else
{
lean_object* v___x_946_; 
lean_dec(v___x_944_);
v___x_946_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__4));
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_926_, v___x_946_, v_a_927_, v_a_928_);
}
v___jp_930_:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; uint8_t v_tag_942_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_unsigned_to_nat(0u);
v___x_934_ = lean_string_utf8_byte_size(v_a_931_);
lean_inc_ref_n(v_a_931_, 2);
v___x_935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_935_, 0, v_a_931_);
lean_ctor_set(v___x_935_, 1, v___x_933_);
lean_ctor_set(v___x_935_, 2, v___x_934_);
v___x_936_ = l_String_Slice_Pos_nextn(v___x_935_, v___x_933_, v___x_932_);
lean_dec_ref_known(v___x_935_, 3);
lean_inc(v___x_936_);
v___x_937_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_937_, 0, v_a_931_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
lean_ctor_set(v___x_937_, 2, v___x_934_);
v___x_938_ = lean_nat_sub(v___x_934_, v___x_936_);
v___x_939_ = l_String_Slice_Pos_prevn(v___x_937_, v___x_938_, v___x_932_);
lean_dec_ref_known(v___x_937_, 3);
v___x_940_ = lean_nat_add(v___x_936_, v___x_939_);
lean_dec(v___x_939_);
v___x_941_ = lean_string_utf8_extract_fast(v_a_931_, v___x_936_, v___x_940_);
lean_dec(v___x_940_);
lean_dec(v___x_936_);
lean_dec_ref(v_a_931_);
v_tag_942_ = 0;
struct lean_results_1 _res = {v___x_941_, v_tag_942_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___boxed(lean_object* v_x_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_){
_start:
{
lean_object* v_res_953_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString(v_x_949_, v_a_950_, v_a_951_);
v_res_953_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_953_, 0, _res.v0);
}
lean_dec(v_a_951_);
lean_dec_ref(v_a_950_);
lean_dec(v_x_949_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__1(lean_object* v_msg_954_){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = l_String_instInhabitedSlice;
v___x_956_ = lean_panic_fn_borrowed(v___x_955_, v_msg_954_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg(lean_object* v___y_957_, lean_object* v_a_958_, lean_object* v_b_959_){
_start:
{
lean_object* v_str_960_; lean_object* v_startInclusive_961_; lean_object* v_endExclusive_962_; lean_object* v___x_963_; uint8_t v_decide_964_; 
v_str_960_ = lean_ctor_get(v___y_957_, 0);
v_startInclusive_961_ = lean_ctor_get(v___y_957_, 1);
v_endExclusive_962_ = lean_ctor_get(v___y_957_, 2);
v___x_963_ = lean_nat_sub(v_endExclusive_962_, v_startInclusive_961_);
v_decide_964_ = lean_nat_dec_eq(v_a_958_, v___x_963_);
lean_dec(v___x_963_);
if (v_decide_964_ == 0)
{
lean_object* v___x_965_; uint32_t v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
v___x_965_ = lean_nat_add(v_startInclusive_961_, v_a_958_);
lean_dec(v_a_958_);
v___x_966_ = lean_string_utf8_get_fast(v_str_960_, v___x_965_);
v___x_967_ = lean_string_utf8_next_fast(v_str_960_, v___x_965_);
lean_dec(v___x_965_);
v___x_968_ = lean_nat_sub(v___x_967_, v_startInclusive_961_);
v___x_969_ = lean_unsigned_to_nat(16u);
v___x_970_ = lean_nat_mul(v_b_959_, v___x_969_);
lean_dec(v_b_959_);
v___x_971_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigit(v___x_966_);
v___x_972_ = lean_nat_add(v___x_970_, v___x_971_);
lean_dec(v___x_971_);
lean_dec(v___x_970_);
v_a_958_ = v___x_968_;
v_b_959_ = v___x_972_;
goto _start;
}
else
{
lean_dec(v_a_958_);
return v_b_959_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg___boxed(lean_object* v___y_974_, lean_object* v_a_975_, lean_object* v_b_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg(v___y_974_, v_a_975_, v_b_976_);
lean_dec_ref(v___y_974_);
return v_res_977_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3(void){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_981_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__2));
v___x_982_ = lean_unsigned_to_nat(14u);
v___x_983_ = lean_unsigned_to_nat(22u);
v___x_984_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__1));
v___x_985_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__0));
v___x_986_ = l_mkPanicMessageWithDecl(v___x_985_, v___x_984_, v___x_983_, v___x_982_, v___x_981_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits(lean_object* v_s_987_){
_start:
{
lean_object* v_str_988_; lean_object* v_startPos_989_; lean_object* v_stopPos_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_1007_; 
v_str_988_ = lean_ctor_get(v_s_987_, 0);
v_startPos_989_ = lean_ctor_get(v_s_987_, 1);
v_stopPos_990_ = lean_ctor_get(v_s_987_, 2);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_s_987_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_992_ = v_s_987_;
v_isShared_993_ = v_isSharedCheck_1007_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_stopPos_990_);
lean_inc(v_startPos_989_);
lean_inc(v_str_988_);
lean_dec(v_s_987_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_1007_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_994_; lean_object* v___y_996_; uint8_t v___x_1001_; 
v___x_994_ = lean_unsigned_to_nat(0u);
v___x_1001_ = lean_string_is_valid_pos(v_str_988_, v_startPos_989_);
if (v___x_1001_ == 0)
{
lean_del_object(v___x_992_);
lean_dec(v_stopPos_990_);
lean_dec(v_startPos_989_);
lean_dec_ref(v_str_988_);
goto v___jp_998_;
}
else
{
uint8_t v___x_1002_; 
v___x_1002_ = lean_string_is_valid_pos(v_str_988_, v_stopPos_990_);
if (v___x_1002_ == 0)
{
lean_del_object(v___x_992_);
lean_dec(v_stopPos_990_);
lean_dec(v_startPos_989_);
lean_dec_ref(v_str_988_);
goto v___jp_998_;
}
else
{
uint8_t v___x_1003_; 
v___x_1003_ = lean_nat_dec_le(v_startPos_989_, v_stopPos_990_);
if (v___x_1003_ == 0)
{
lean_del_object(v___x_992_);
lean_dec(v_stopPos_990_);
lean_dec(v_startPos_989_);
lean_dec_ref(v_str_988_);
goto v___jp_998_;
}
else
{
lean_object* v___x_1005_; 
if (v_isShared_993_ == 0)
{
v___x_1005_ = v___x_992_;
goto v_reusejp_1004_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_str_988_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_startPos_989_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_stopPos_990_);
v___x_1005_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1004_;
}
v_reusejp_1004_:
{
v___y_996_ = v___x_1005_;
goto v___jp_995_;
}
}
}
}
v___jp_995_:
{
lean_object* v___x_997_; 
v___x_997_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg(v___y_996_, v___x_994_, v___x_994_);
lean_dec_ref(v___y_996_);
return v___x_997_;
}
v___jp_998_:
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits___closed__3);
v___x_1000_ = l_panic___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__1(v___x_999_);
v___y_996_ = v___x_1000_;
goto v___jp_995_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0(lean_object* v___y_1008_, lean_object* v_inst_1009_, lean_object* v_R_1010_, lean_object* v_a_1011_, lean_object* v_b_1012_, lean_object* v_c_1013_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___redArg(v___y_1008_, v_a_1011_, v_b_1012_);
return v___x_1014_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0___boxed(lean_object* v___y_1015_, lean_object* v_inst_1016_, lean_object* v_R_1017_, lean_object* v_a_1018_, lean_object* v_b_1019_, lean_object* v_c_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits_spec__0(v___y_1015_, v_inst_1016_, v_R_1017_, v_a_1018_, v_b_1019_, v_c_1020_);
lean_dec_ref(v___y_1015_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0(lean_object* v_s_1022_, lean_object* v_stopPos_1023_, lean_object* v_i_1024_){
_start:
{
uint8_t v___x_1028_; 
v___x_1028_ = lean_nat_dec_lt(v_i_1024_, v_stopPos_1023_);
if (v___x_1028_ == 0)
{
return v_i_1024_;
}
else
{
uint32_t v___x_1029_; uint32_t v___x_1030_; uint8_t v___x_1031_; 
v___x_1029_ = lean_string_utf8_get(v_s_1022_, v_i_1024_);
v___x_1030_ = 32;
v___x_1031_ = lean_uint32_dec_eq(v___x_1029_, v___x_1030_);
if (v___x_1031_ == 0)
{
uint32_t v___x_1032_; uint8_t v___x_1033_; 
v___x_1032_ = 9;
v___x_1033_ = lean_uint32_dec_eq(v___x_1029_, v___x_1032_);
if (v___x_1033_ == 0)
{
uint32_t v___x_1034_; uint8_t v___x_1035_; 
v___x_1034_ = 13;
v___x_1035_ = lean_uint32_dec_eq(v___x_1029_, v___x_1034_);
if (v___x_1035_ == 0)
{
uint32_t v___x_1036_; uint8_t v___x_1037_; 
v___x_1036_ = 10;
v___x_1037_ = lean_uint32_dec_eq(v___x_1029_, v___x_1036_);
if (v___x_1037_ == 0)
{
return v_i_1024_;
}
else
{
goto v___jp_1025_;
}
}
else
{
goto v___jp_1025_;
}
}
else
{
goto v___jp_1025_;
}
}
else
{
goto v___jp_1025_;
}
}
v___jp_1025_:
{
lean_object* v___x_1026_; 
v___x_1026_ = lean_string_utf8_next(v_s_1022_, v_i_1024_);
lean_dec(v_i_1024_);
v_i_1024_ = v___x_1026_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0___boxed(lean_object* v_s_1038_, lean_object* v_stopPos_1039_, lean_object* v_i_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0(v_s_1038_, v_stopPos_1039_, v_i_1040_);
lean_dec(v_stopPos_1039_);
lean_dec_ref(v_s_1038_);
return v_res_1041_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__0));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
return v___x_1044_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__2));
v___x_1047_ = l_Lean_stringToMessageData(v___x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore(lean_object* v_lit_1048_, lean_object* v_i_1049_, lean_object* v_out_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
lean_object* v___y_1055_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1068_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v_escape_1078_; lean_object* v___y_1079_; lean_object* v___y_1080_; uint8_t v___x_1088_; 
v___x_1088_ = lean_string_utf8_at_end(v_lit_1048_, v_i_1049_);
if (v___x_1088_ == 0)
{
uint32_t v_curr_1089_; lean_object* v_i_1090_; uint32_t v___x_1091_; uint8_t v___x_1092_; 
v_curr_1089_ = lean_string_utf8_get_fast(v_lit_1048_, v_i_1049_);
v_i_1090_ = lean_string_utf8_next_fast(v_lit_1048_, v_i_1049_);
lean_dec(v_i_1049_);
v___x_1091_ = 92;
v___x_1092_ = lean_uint32_dec_eq(v_curr_1089_, v___x_1091_);
if (v___x_1092_ == 0)
{
lean_object* v___x_1093_; 
v___x_1093_ = lean_string_push(v_out_1050_, v_curr_1089_);
v_i_1049_ = v_i_1090_;
v_out_1050_ = v___x_1093_;
goto _start;
}
else
{
uint8_t v___x_1096_; 
v___x_1096_ = lean_string_utf8_at_end(v_lit_1048_, v_i_1090_);
if (v___x_1096_ == 0)
{
uint32_t v_curr_1097_; lean_object* v_next_1098_; uint32_t v___x_1099_; uint8_t v___x_1100_; 
v_curr_1097_ = lean_string_utf8_get_fast(v_lit_1048_, v_i_1090_);
v_next_1098_ = lean_string_utf8_next_fast(v_lit_1048_, v_i_1090_);
v___x_1099_ = 98;
v___x_1100_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1099_);
if (v___x_1100_ == 0)
{
uint32_t v___x_1101_; uint8_t v___x_1102_; 
v___x_1101_ = 116;
v___x_1102_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1101_);
if (v___x_1102_ == 0)
{
uint32_t v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = 110;
v___x_1104_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1103_);
if (v___x_1104_ == 0)
{
uint32_t v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = 102;
v___x_1106_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1105_);
if (v___x_1106_ == 0)
{
uint32_t v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = 114;
v___x_1108_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1107_);
if (v___x_1108_ == 0)
{
uint32_t v___x_1109_; uint8_t v___x_1110_; 
v___x_1109_ = 34;
v___x_1110_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1109_);
if (v___x_1110_ == 0)
{
uint8_t v___x_1111_; 
v___x_1111_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1091_);
if (v___x_1111_ == 0)
{
uint32_t v___x_1112_; uint8_t v___x_1113_; 
v___x_1112_ = 117;
v___x_1113_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1112_);
if (v___x_1113_ == 0)
{
uint32_t v___x_1114_; uint8_t v___x_1115_; 
v___x_1114_ = 85;
v___x_1115_ = lean_uint32_dec_eq(v_curr_1097_, v___x_1114_);
if (v___x_1115_ == 0)
{
lean_object* v___x_1116_; lean_object* v_b_1117_; 
v___x_1116_ = lean_string_utf8_byte_size(v_lit_1048_);
v_b_1117_ = l_Substring_Raw_takeWhileAux___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore_spec__0(v_lit_1048_, v___x_1116_, v_i_1090_);
v_i_1049_ = v_b_1117_;
goto _start;
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1120_ = lean_string_utf8_byte_size(v_lit_1048_);
lean_inc_ref_n(v_lit_1048_, 2);
v___x_1121_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1121_, 0, v_lit_1048_);
lean_ctor_set(v___x_1121_, 1, v_next_1098_);
lean_ctor_set(v___x_1121_, 2, v___x_1120_);
v___x_1122_ = lean_unsigned_to_nat(8u);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = l_Substring_Raw_nextn(v___x_1121_, v___x_1122_, v___x_1123_);
lean_dec_ref_known(v___x_1121_, 3);
v___x_1125_ = lean_nat_add(v_next_1098_, v___x_1124_);
lean_dec(v___x_1124_);
v___x_1126_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1126_, 0, v_lit_1048_);
lean_ctor_set(v___x_1126_, 1, v_next_1098_);
lean_ctor_set(v___x_1126_, 2, v___x_1125_);
v_escape_1078_ = v___x_1126_;
v___y_1079_ = v_a_1051_;
v___y_1080_ = v_a_1052_;
goto v___jp_1077_;
}
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1127_ = lean_string_utf8_byte_size(v_lit_1048_);
lean_inc_ref_n(v_lit_1048_, 2);
v___x_1128_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1128_, 0, v_lit_1048_);
lean_ctor_set(v___x_1128_, 1, v_next_1098_);
lean_ctor_set(v___x_1128_, 2, v___x_1127_);
v___x_1129_ = lean_unsigned_to_nat(4u);
v___x_1130_ = lean_unsigned_to_nat(0u);
v___x_1131_ = l_Substring_Raw_nextn(v___x_1128_, v___x_1129_, v___x_1130_);
lean_dec_ref_known(v___x_1128_, 3);
v___x_1132_ = lean_nat_add(v_next_1098_, v___x_1131_);
lean_dec(v___x_1131_);
v___x_1133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1133_, 0, v_lit_1048_);
lean_ctor_set(v___x_1133_, 1, v_next_1098_);
lean_ctor_set(v___x_1133_, 2, v___x_1132_);
v_escape_1078_ = v___x_1133_;
v___y_1079_ = v_a_1051_;
v___y_1080_ = v_a_1052_;
goto v___jp_1077_;
}
}
else
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_string_push(v_out_1050_, v___x_1091_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1134_;
goto _start;
}
}
else
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_string_push(v_out_1050_, v___x_1109_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1137_;
goto _start;
}
}
else
{
uint32_t v___x_1140_; lean_object* v___x_1141_; 
v___x_1140_ = 13;
v___x_1141_ = lean_string_push(v_out_1050_, v___x_1140_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1141_;
goto _start;
}
}
else
{
uint32_t v___x_1144_; lean_object* v___x_1145_; 
v___x_1144_ = 12;
v___x_1145_ = lean_string_push(v_out_1050_, v___x_1144_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1145_;
goto _start;
}
}
else
{
uint32_t v___x_1148_; lean_object* v___x_1149_; 
v___x_1148_ = 10;
v___x_1149_ = lean_string_push(v_out_1050_, v___x_1148_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1149_;
goto _start;
}
}
else
{
uint32_t v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = 9;
v___x_1153_ = lean_string_push(v_out_1050_, v___x_1152_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1153_;
goto _start;
}
}
else
{
uint32_t v___x_1156_; lean_object* v___x_1157_; 
v___x_1156_ = 8;
v___x_1157_ = lean_string_push(v_out_1050_, v___x_1156_);
v_i_1049_ = v_next_1098_;
v_out_1050_ = v___x_1157_;
goto _start;
}
}
else
{
uint8_t v_tag_1160_; 
lean_dec_ref(v_lit_1048_);
v_tag_1160_ = 0;
struct lean_results_1 _res = {v_out_1050_, v_tag_1160_};
return _res;
}
}
}
else
{
uint8_t v_tag_1161_; 
lean_dec(v_i_1049_);
lean_dec_ref(v_lit_1048_);
v_tag_1161_ = 0;
struct lean_results_1 _res = {v_out_1050_, v_tag_1161_};
return _res;
}
v___jp_1054_:
{
lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1058_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__1);
v___x_1059_ = lean_substring_tostring(v___y_1055_);
v___x_1060_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1060_, 0, v___x_1059_);
v___x_1061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
v___x_1062_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1062_, 0, v___x_1058_);
lean_ctor_set(v___x_1062_, 1, v___x_1061_);
v___x_1063_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3);
v___x_1064_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1064_, 0, v___x_1062_);
lean_ctor_set(v___x_1064_, 1, v___x_1063_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0___redArg(v___x_1064_, v___y_1056_, v___y_1057_);
}
v___jp_1067_:
{
lean_object* v_stopPos_1072_; uint32_t v_ch_1073_; lean_object* v___x_1074_; 
v_stopPos_1072_ = lean_ctor_get(v___y_1068_, 2);
lean_inc(v_stopPos_1072_);
lean_dec_ref(v___y_1068_);
v_ch_1073_ = lean_uint32_of_nat(v___y_1071_);
lean_dec(v___y_1071_);
v___x_1074_ = lean_string_push(v_out_1050_, v_ch_1073_);
v_i_1049_ = v_stopPos_1072_;
v_out_1050_ = v___x_1074_;
v_a_1051_ = v___y_1069_;
v_a_1052_ = v___y_1070_;
goto _start;
}
v___jp_1077_:
{
lean_object* v_val_1081_; lean_object* v___x_1082_; uint8_t v___x_1083_; 
lean_inc_ref(v_escape_1078_);
v_val_1081_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_decodeHexDigits(v_escape_1078_);
v___x_1082_ = lean_unsigned_to_nat(55296u);
v___x_1083_ = lean_nat_dec_lt(v_val_1081_, v___x_1082_);
if (v___x_1083_ == 0)
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = lean_unsigned_to_nat(57343u);
v___x_1085_ = lean_nat_dec_lt(v___x_1084_, v_val_1081_);
if (v___x_1085_ == 0)
{
lean_dec(v_val_1081_);
lean_dec_ref(v_out_1050_);
lean_dec_ref(v_lit_1048_);
v___y_1055_ = v_escape_1078_;
v___y_1056_ = v___y_1079_;
v___y_1057_ = v___y_1080_;
goto v___jp_1054_;
}
else
{
lean_object* v___x_1086_; uint8_t v___x_1087_; 
v___x_1086_ = lean_unsigned_to_nat(1114112u);
v___x_1087_ = lean_nat_dec_lt(v_val_1081_, v___x_1086_);
if (v___x_1087_ == 0)
{
lean_dec(v_val_1081_);
lean_dec_ref(v_out_1050_);
lean_dec_ref(v_lit_1048_);
v___y_1055_ = v_escape_1078_;
v___y_1056_ = v___y_1079_;
v___y_1057_ = v___y_1080_;
goto v___jp_1054_;
}
else
{
v___y_1068_ = v_escape_1078_;
v___y_1069_ = v___y_1079_;
v___y_1070_ = v___y_1080_;
v___y_1071_ = v_val_1081_;
goto v___jp_1067_;
}
}
}
else
{
v___y_1068_ = v_escape_1078_;
v___y_1069_ = v___y_1079_;
v___y_1070_ = v___y_1080_;
v___y_1071_ = v_val_1081_;
goto v___jp_1067_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___boxed(lean_object* v_lit_1162_, lean_object* v_i_1163_, lean_object* v_out_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v_res_1168_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore(v_lit_1162_, v_i_1163_, v_out_1164_, v_a_1165_, v_a_1166_);
v_res_1168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1168_, 0, _res.v0);
}
lean_dec(v_a_1166_);
lean_dec_ref(v_a_1165_);
return v_res_1168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString(lean_object* v_x_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_){
_start:
{
lean_object* v_a_1185_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2));
v___x_1209_ = l_Lean_Syntax_isLit_x3f(v___x_1208_, v_x_1180_);
if (lean_obj_tag(v___x_1209_) == 1)
{
lean_object* v_val_1210_; 
v_val_1210_ = lean_ctor_get(v___x_1209_, 0);
lean_inc(v_val_1210_);
lean_dec_ref_known(v___x_1209_, 1);
v_a_1185_ = v_val_1210_;
goto v___jp_1184_;
}
else
{
lean_object* v___x_1211_; 
lean_dec(v___x_1209_);
v___x_1211_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__5));
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1180_, v___x_1211_, v_a_1181_, v_a_1182_);
}
v___jp_1184_:
{
lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v_toCold_1189_; lean_object* v_currRecDepth_1190_; lean_object* v_ref_1191_; uint16_t v_optionFlags_1192_; uint8_t v_suppressElabErrors_1193_; uint8_t v_checkDeprecated_1194_; uint8_t v_isRecordingDeps_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v_ref_1204_; lean_object* v___x_1205_; lean_object* v___y_1206_; uint8_t v___y_1207_; 
v___x_1186_ = lean_unsigned_to_nat(0u);
v___x_1187_ = lean_string_utf8_byte_size(v_a_1185_);
lean_inc_ref_n(v_a_1185_, 2);
v___x_1188_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1188_, 0, v_a_1185_);
lean_ctor_set(v___x_1188_, 1, v___x_1186_);
lean_ctor_set(v___x_1188_, 2, v___x_1187_);
v_toCold_1189_ = lean_ctor_get(v_a_1181_, 0);
v_currRecDepth_1190_ = lean_ctor_get(v_a_1181_, 1);
v_ref_1191_ = lean_ctor_get(v_a_1181_, 2);
v_optionFlags_1192_ = lean_ctor_get_uint16(v_a_1181_, sizeof(void*)*3);
v_suppressElabErrors_1193_ = lean_ctor_get_uint8(v_a_1181_, sizeof(void*)*3 + 2);
v_checkDeprecated_1194_ = lean_ctor_get_uint8(v_a_1181_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1195_ = lean_ctor_get_uint8(v_a_1181_, sizeof(void*)*3 + 4);
v___x_1196_ = lean_unsigned_to_nat(1u);
v___x_1197_ = l_String_Slice_Pos_nextn(v___x_1188_, v___x_1186_, v___x_1196_);
lean_dec_ref_known(v___x_1188_, 3);
lean_inc(v___x_1197_);
v___x_1198_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1198_, 0, v_a_1185_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
lean_ctor_set(v___x_1198_, 2, v___x_1187_);
v___x_1199_ = lean_nat_sub(v___x_1187_, v___x_1197_);
v___x_1200_ = l_String_Slice_Pos_prevn(v___x_1198_, v___x_1199_, v___x_1196_);
lean_dec_ref_known(v___x_1198_, 3);
v___x_1201_ = lean_nat_add(v___x_1197_, v___x_1200_);
lean_dec(v___x_1200_);
v___x_1202_ = lean_string_utf8_extract_fast(v_a_1185_, v___x_1197_, v___x_1201_);
lean_dec(v___x_1201_);
lean_dec(v___x_1197_);
lean_dec_ref(v_a_1185_);
v___x_1203_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__0));
v_ref_1204_ = l_Lean_replaceRef(v_x_1180_, v_ref_1191_);
lean_inc(v_currRecDepth_1190_);
lean_inc_ref(v_toCold_1189_);
v___x_1205_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1205_, 0, v_toCold_1189_);
lean_ctor_set(v___x_1205_, 1, v_currRecDepth_1190_);
lean_ctor_set(v___x_1205_, 2, v_ref_1204_);
lean_ctor_set_uint16(v___x_1205_, sizeof(void*)*3, v_optionFlags_1192_);
lean_ctor_set_uint8(v___x_1205_, sizeof(void*)*3 + 2, v_suppressElabErrors_1193_);
lean_ctor_set_uint8(v___x_1205_, sizeof(void*)*3 + 3, v_checkDeprecated_1194_);
lean_ctor_set_uint8(v___x_1205_, sizeof(void*)*3 + 4, v_isRecordingDeps_1195_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore(v___x_1202_, v___x_1186_, v___x_1203_, v___x_1205_, v_a_1182_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
lean_dec_ref_known(v___x_1205_, 3);
struct lean_results_1 _res = {v___y_1206_, v___y_1207_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___boxed(lean_object* v_x_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_){
_start:
{
lean_object* v_res_1218_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString(v_x_1214_, v_a_1215_, v_a_1216_);
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
lean_dec(v_a_1216_);
lean_dec_ref(v_a_1215_);
lean_dec(v_x_1214_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_dropInitialNewline(lean_object* v_s_1219_){
_start:
{
uint32_t v___y_1221_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v_decide_1240_; 
v___x_1238_ = lean_unsigned_to_nat(0u);
v___x_1239_ = lean_string_utf8_byte_size(v_s_1219_);
v_decide_1240_ = lean_nat_dec_eq(v___x_1238_, v___x_1239_);
if (v_decide_1240_ == 0)
{
uint32_t v___x_1241_; 
v___x_1241_ = lean_string_utf8_get_fast(v_s_1219_, v___x_1238_);
v___y_1221_ = v___x_1241_;
goto v___jp_1220_;
}
else
{
uint32_t v___x_1242_; 
v___x_1242_ = 65;
v___y_1221_ = v___x_1242_;
goto v___jp_1220_;
}
v___jp_1220_:
{
uint32_t v___x_1222_; uint8_t v___x_1223_; 
v___x_1222_ = 13;
v___x_1223_ = lean_uint32_dec_eq(v___y_1221_, v___x_1222_);
if (v___x_1223_ == 0)
{
uint32_t v___x_1224_; uint8_t v___x_1225_; 
v___x_1224_ = 10;
v___x_1225_ = lean_uint32_dec_eq(v___y_1221_, v___x_1224_);
if (v___x_1225_ == 0)
{
return v_s_1219_;
}
else
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; 
v___x_1226_ = lean_unsigned_to_nat(1u);
v___x_1227_ = lean_unsigned_to_nat(0u);
v___x_1228_ = lean_string_utf8_byte_size(v_s_1219_);
lean_inc_ref(v_s_1219_);
v___x_1229_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1229_, 0, v_s_1219_);
lean_ctor_set(v___x_1229_, 1, v___x_1227_);
lean_ctor_set(v___x_1229_, 2, v___x_1228_);
v___x_1230_ = l_String_Slice_Pos_nextn(v___x_1229_, v___x_1227_, v___x_1226_);
lean_dec_ref_known(v___x_1229_, 3);
v___x_1231_ = lean_string_utf8_extract_fast(v_s_1219_, v___x_1230_, v___x_1228_);
lean_dec(v___x_1230_);
lean_dec_ref(v_s_1219_);
return v___x_1231_;
}
}
else
{
lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1232_ = lean_unsigned_to_nat(2u);
v___x_1233_ = lean_unsigned_to_nat(0u);
v___x_1234_ = lean_string_utf8_byte_size(v_s_1219_);
lean_inc_ref(v_s_1219_);
v___x_1235_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1235_, 0, v_s_1219_);
lean_ctor_set(v___x_1235_, 1, v___x_1233_);
lean_ctor_set(v___x_1235_, 2, v___x_1234_);
v___x_1236_ = l_String_Slice_Pos_nextn(v___x_1235_, v___x_1233_, v___x_1232_);
lean_dec_ref_known(v___x_1235_, 3);
v___x_1237_ = lean_string_utf8_extract_fast(v_s_1219_, v___x_1236_, v___x_1234_);
lean_dec(v___x_1236_);
lean_dec_ref(v_s_1219_);
return v___x_1237_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString(lean_object* v_x_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_){
_start:
{
lean_object* v_a_1258_; lean_object* v___x_1271_; lean_object* v___x_1272_; 
v___x_1271_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1));
v___x_1272_ = l_Lean_Syntax_isLit_x3f(v___x_1271_, v_x_1253_);
if (lean_obj_tag(v___x_1272_) == 1)
{
lean_object* v_val_1273_; 
v_val_1273_ = lean_ctor_get(v___x_1272_, 0);
lean_inc(v_val_1273_);
lean_dec_ref_known(v___x_1272_, 1);
v_a_1258_ = v_val_1273_;
goto v___jp_1257_;
}
else
{
lean_object* v___x_1274_; 
lean_dec(v___x_1272_);
v___x_1274_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__4));
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1253_, v___x_1274_, v_a_1254_, v_a_1255_);
}
v___jp_1257_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v_tag_1270_; 
v___x_1259_ = lean_unsigned_to_nat(3u);
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = lean_string_utf8_byte_size(v_a_1258_);
lean_inc_ref_n(v_a_1258_, 2);
v___x_1262_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1262_, 0, v_a_1258_);
lean_ctor_set(v___x_1262_, 1, v___x_1260_);
lean_ctor_set(v___x_1262_, 2, v___x_1261_);
v___x_1263_ = l_String_Slice_Pos_nextn(v___x_1262_, v___x_1260_, v___x_1259_);
lean_dec_ref_known(v___x_1262_, 3);
lean_inc(v___x_1263_);
v___x_1264_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1264_, 0, v_a_1258_);
lean_ctor_set(v___x_1264_, 1, v___x_1263_);
lean_ctor_set(v___x_1264_, 2, v___x_1261_);
v___x_1265_ = lean_nat_sub(v___x_1261_, v___x_1263_);
v___x_1266_ = l_String_Slice_Pos_prevn(v___x_1264_, v___x_1265_, v___x_1259_);
lean_dec_ref_known(v___x_1264_, 3);
v___x_1267_ = lean_nat_add(v___x_1263_, v___x_1266_);
lean_dec(v___x_1266_);
v___x_1268_ = lean_string_utf8_extract_fast(v_a_1258_, v___x_1263_, v___x_1267_);
lean_dec(v___x_1267_);
lean_dec(v___x_1263_);
lean_dec_ref(v_a_1258_);
v___x_1269_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_dropInitialNewline(v___x_1268_);
v_tag_1270_ = 0;
struct lean_results_1 _res = {v___x_1269_, v_tag_1270_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___boxed(lean_object* v_x_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_){
_start:
{
lean_object* v_res_1281_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString(v_x_1277_, v_a_1278_, v_a_1279_);
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
lean_dec(v_x_1277_);
return v_res_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString(lean_object* v_x_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v_a_1297_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v___x_1321_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1));
v___x_1322_ = l_Lean_Syntax_isLit_x3f(v___x_1321_, v_x_1292_);
if (lean_obj_tag(v___x_1322_) == 1)
{
lean_object* v_val_1323_; 
v_val_1323_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_val_1323_);
lean_dec_ref_known(v___x_1322_, 1);
v_a_1297_ = v_val_1323_;
goto v___jp_1296_;
}
else
{
lean_object* v___x_1324_; 
lean_dec(v___x_1322_);
v___x_1324_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__4));
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1292_, v___x_1324_, v_a_1293_, v_a_1294_);
}
v___jp_1296_:
{
lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v_toCold_1301_; lean_object* v_currRecDepth_1302_; lean_object* v_ref_1303_; uint16_t v_optionFlags_1304_; uint8_t v_suppressElabErrors_1305_; uint8_t v_checkDeprecated_1306_; uint8_t v_isRecordingDeps_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v_ref_1317_; lean_object* v___x_1318_; lean_object* v___y_1319_; uint8_t v___y_1320_; 
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_string_utf8_byte_size(v_a_1297_);
lean_inc_ref_n(v_a_1297_, 2);
v___x_1300_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1300_, 0, v_a_1297_);
lean_ctor_set(v___x_1300_, 1, v___x_1298_);
lean_ctor_set(v___x_1300_, 2, v___x_1299_);
v_toCold_1301_ = lean_ctor_get(v_a_1293_, 0);
v_currRecDepth_1302_ = lean_ctor_get(v_a_1293_, 1);
v_ref_1303_ = lean_ctor_get(v_a_1293_, 2);
v_optionFlags_1304_ = lean_ctor_get_uint16(v_a_1293_, sizeof(void*)*3);
v_suppressElabErrors_1305_ = lean_ctor_get_uint8(v_a_1293_, sizeof(void*)*3 + 2);
v_checkDeprecated_1306_ = lean_ctor_get_uint8(v_a_1293_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1307_ = lean_ctor_get_uint8(v_a_1293_, sizeof(void*)*3 + 4);
v___x_1308_ = lean_unsigned_to_nat(3u);
v___x_1309_ = l_String_Slice_Pos_nextn(v___x_1300_, v___x_1298_, v___x_1308_);
lean_dec_ref_known(v___x_1300_, 3);
lean_inc(v___x_1309_);
v___x_1310_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1310_, 0, v_a_1297_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
lean_ctor_set(v___x_1310_, 2, v___x_1299_);
v___x_1311_ = lean_nat_sub(v___x_1299_, v___x_1309_);
v___x_1312_ = l_String_Slice_Pos_prevn(v___x_1310_, v___x_1311_, v___x_1308_);
lean_dec_ref_known(v___x_1310_, 3);
v___x_1313_ = lean_nat_add(v___x_1309_, v___x_1312_);
lean_dec(v___x_1312_);
v___x_1314_ = lean_string_utf8_extract_fast(v_a_1297_, v___x_1309_, v___x_1313_);
lean_dec(v___x_1313_);
lean_dec(v___x_1309_);
lean_dec_ref(v_a_1297_);
v___x_1315_ = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_dropInitialNewline(v___x_1314_);
v___x_1316_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__0));
v_ref_1317_ = l_Lean_replaceRef(v_x_1292_, v_ref_1303_);
lean_inc(v_currRecDepth_1302_);
lean_inc_ref(v_toCold_1301_);
v___x_1318_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1318_, 0, v_toCold_1301_);
lean_ctor_set(v___x_1318_, 1, v_currRecDepth_1302_);
lean_ctor_set(v___x_1318_, 2, v_ref_1317_);
lean_ctor_set_uint16(v___x_1318_, sizeof(void*)*3, v_optionFlags_1304_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*3 + 2, v_suppressElabErrors_1305_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*3 + 3, v_checkDeprecated_1306_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*3 + 4, v_isRecordingDeps_1307_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore(v___x_1315_, v___x_1298_, v___x_1316_, v___x_1318_, v_a_1294_);
v___y_1319_ = _res.v0;
v___y_1320_ = _res.v1;
}
lean_dec_ref_known(v___x_1318_, 3);
struct lean_results_1 _res = {v___y_1319_, v___y_1320_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___boxed(lean_object* v_x_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString(v_x_1327_, v_a_1328_, v_a_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v_a_1329_);
lean_dec_ref(v_a_1328_);
lean_dec(v_x_1327_);
return v_res_1331_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3(void){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; 
v___x_1338_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__2));
v___x_1339_ = l_Lean_stringToMessageData(v___x_1338_);
return v___x_1339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString(lean_object* v_x_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_){
_start:
{
lean_object* v___x_1344_; uint8_t v___x_1345_; 
v___x_1344_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1));
lean_inc(v_x_1340_);
v___x_1345_ = l_Lean_Syntax_isOfKind(v_x_1340_, v___x_1344_);
if (v___x_1345_ == 0)
{
lean_object* v___x_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
v___x_1346_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1340_, v___x_1346_, v_a_1341_, v_a_1342_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
lean_dec(v_x_1340_);
struct lean_results_1 _res = {v___y_1347_, v___y_1348_};
return _res;
}
else
{
lean_object* v___x_1349_; lean_object* v_x_1350_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v___x_1349_ = lean_unsigned_to_nat(0u);
v_x_1350_ = l_Lean_Syntax_getArg(v_x_1340_, v___x_1349_);
v___x_1351_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1));
lean_inc(v_x_1350_);
v___x_1352_ = l_Lean_Syntax_isOfKind(v_x_1350_, v___x_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; uint8_t v___x_1354_; 
v___x_1353_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2));
lean_inc(v_x_1350_);
v___x_1354_ = l_Lean_Syntax_isOfKind(v_x_1350_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1355_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString___closed__1));
lean_inc(v_x_1350_);
v___x_1356_ = l_Lean_Syntax_isOfKind(v_x_1350_, v___x_1355_);
if (v___x_1356_ == 0)
{
lean_object* v___x_1357_; uint8_t v___x_1358_; 
v___x_1357_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString___closed__1));
lean_inc(v_x_1350_);
v___x_1358_ = l_Lean_Syntax_isOfKind(v_x_1350_, v___x_1357_);
if (v___x_1358_ == 0)
{
lean_object* v___x_1359_; lean_object* v___y_1360_; uint8_t v___y_1361_; 
lean_dec(v_x_1350_);
v___x_1359_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1340_, v___x_1359_, v_a_1341_, v_a_1342_);
v___y_1360_ = _res.v0;
v___y_1361_ = _res.v1;
}
lean_dec(v_x_1340_);
struct lean_results_1 _res = {v___y_1360_, v___y_1361_};
return _res;
}
else
{
lean_object* v___y_1362_; uint8_t v___y_1363_; 
lean_dec(v_x_1340_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlBasicString(v_x_1350_, v_a_1341_, v_a_1342_);
v___y_1362_ = _res.v0;
v___y_1363_ = _res.v1;
}
lean_dec(v_x_1350_);
struct lean_results_1 _res = {v___y_1362_, v___y_1363_};
return _res;
}
}
else
{
lean_object* v___y_1364_; uint8_t v___y_1365_; 
lean_dec(v_x_1340_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabMlLiteralString(v_x_1350_, v_a_1341_, v_a_1342_);
v___y_1364_ = _res.v0;
v___y_1365_ = _res.v1;
}
lean_dec(v_x_1350_);
struct lean_results_1 _res = {v___y_1364_, v___y_1365_};
return _res;
}
}
else
{
lean_object* v___y_1366_; uint8_t v___y_1367_; 
lean_dec(v_x_1340_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString(v_x_1350_, v_a_1341_, v_a_1342_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
lean_dec(v_x_1350_);
struct lean_results_1 _res = {v___y_1366_, v___y_1367_};
return _res;
}
}
else
{
lean_object* v___y_1368_; uint8_t v___y_1369_; 
lean_dec(v_x_1340_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString(v_x_1350_, v_a_1341_, v_a_1342_);
v___y_1368_ = _res.v0;
v___y_1369_ = _res.v1;
}
lean_dec(v_x_1350_);
struct lean_results_1 _res = {v___y_1368_, v___y_1369_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___boxed(lean_object* v_x_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString(v_x_1370_, v_a_1371_, v_a_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v_a_1372_);
lean_dec_ref(v_a_1371_);
return v_res_1374_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey(lean_object* v_x_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_){
_start:
{
lean_object* v___x_1389_; lean_object* v_toApplicative_1390_; lean_object* v_toFunctor_1391_; lean_object* v_toSeq_1392_; lean_object* v_toSeqLeft_1393_; lean_object* v_toSeqRight_1394_; lean_object* v___x_1395_; lean_object* v___f_1396_; lean_object* v___f_1397_; lean_object* v___f_1398_; lean_object* v___f_1399_; lean_object* v___x_1400_; lean_object* v___f_1401_; lean_object* v___f_1402_; lean_object* v___f_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1389_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__1);
v_toApplicative_1390_ = lean_ctor_get(v___x_1389_, 0);
v_toFunctor_1391_ = lean_ctor_get(v_toApplicative_1390_, 0);
v_toSeq_1392_ = lean_ctor_get(v_toApplicative_1390_, 2);
v_toSeqLeft_1393_ = lean_ctor_get(v_toApplicative_1390_, 3);
v_toSeqRight_1394_ = lean_ctor_get(v_toApplicative_1390_, 4);
v___x_1395_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1));
v___f_1396_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__2));
v___f_1397_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLit___closed__3));
lean_inc_ref_n(v_toFunctor_1391_, 2);
v___f_1398_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1398_, 0, v_toFunctor_1391_);
v___f_1399_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1399_, 0, v_toFunctor_1391_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___f_1398_);
lean_ctor_set(v___x_1400_, 1, v___f_1399_);
lean_inc(v_toSeqRight_1394_);
v___f_1401_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1401_, 0, v_toSeqRight_1394_);
lean_inc(v_toSeqLeft_1393_);
v___f_1402_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1402_, 0, v_toSeqLeft_1393_);
lean_inc(v_toSeq_1392_);
v___f_1403_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1403_, 0, v_toSeq_1392_);
v___x_1404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1404_, 0, v___x_1400_);
lean_ctor_set(v___x_1404_, 1, v___f_1396_);
lean_ctor_set(v___x_1404_, 2, v___f_1403_);
lean_ctor_set(v___x_1404_, 3, v___f_1402_);
lean_ctor_set(v___x_1404_, 4, v___f_1401_);
v___x_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1404_);
lean_ctor_set(v___x_1405_, 1, v___f_1397_);
v___x_1406_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___x_1407_ = l_Lean_Core_instMonadRefCoreM;
v___x_1408_ = l_Lean_Core_instAddMessageContextCoreM;
lean_inc_ref(v___x_1405_);
v___x_1409_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___x_1408_, v___x_1405_);
v___x_1410_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1410_, 0, v___x_1406_);
lean_ctor_set(v___x_1410_, 1, v___x_1407_);
lean_ctor_set(v___x_1410_, 2, v___x_1409_);
v___x_1411_ = l_Lean_Syntax_isLit_x3f(v___x_1395_, v_x_1385_);
if (lean_obj_tag(v___x_1411_) == 1)
{
lean_object* v_val_1412_; uint8_t v_tag_1413_; 
lean_dec_ref_known(v___x_1410_, 3);
lean_dec_ref_known(v___x_1405_, 2);
lean_dec(v_x_1385_);
v_val_1412_ = lean_ctor_get(v___x_1411_, 0);
lean_inc(v_val_1412_);
lean_dec_ref_known(v___x_1411_, 1);
v_tag_1413_ = 0;
struct lean_results_1 _res = {v_val_1412_, v_tag_1413_};
return _res;
}
else
{
lean_object* v___x_1414_; lean_object* v___x_40__overap_1415_; lean_object* v___x_1416_; 
lean_dec(v___x_1411_);
v___x_1414_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__4));
v___x_40__overap_1415_ = l_Lean_throwErrorAt___redArg(v___x_1405_, v___x_1410_, v_x_1385_, v___x_1414_);
lean_inc(v_a_1387_);
lean_inc_ref(v_a_1386_);
v___x_1416_ = lean_apply_3(v___x_40__overap_1415_, v_a_1386_, v_a_1387_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1416_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1416_);
lean_dec_ref(v___x_1416_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___boxed(lean_object* v_x_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey(v_x_1417_, v_a_1418_, v_a_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v_a_1419_);
lean_dec_ref(v_a_1418_);
return v_res_1421_;
}
}
static lean_object* _init_l_Lake_Toml_elabSimpleKey___closed__3(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_Lake_Toml_elabSimpleKey___closed__2));
v___x_1429_ = l_Lean_stringToMessageData(v___x_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabSimpleKey(lean_object* v_x_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_){
_start:
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1434_ = ((lean_object*)(l_Lake_Toml_elabSimpleKey___closed__1));
lean_inc(v_x_1430_);
v___x_1435_ = l_Lean_Syntax_isOfKind(v_x_1430_, v___x_1434_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; lean_object* v___y_1437_; uint8_t v___y_1438_; 
v___x_1436_ = lean_obj_once(&l_Lake_Toml_elabSimpleKey___closed__3, &l_Lake_Toml_elabSimpleKey___closed__3_once, _init_l_Lake_Toml_elabSimpleKey___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1430_, v___x_1436_, v_a_1431_, v_a_1432_);
v___y_1437_ = _res.v0;
v___y_1438_ = _res.v1;
}
lean_dec(v_x_1430_);
struct lean_results_1 _res = {v___y_1437_, v___y_1438_};
return _res;
}
else
{
lean_object* v___x_1439_; lean_object* v_x_1440_; lean_object* v___x_1441_; uint8_t v___x_1442_; 
v___x_1439_ = lean_unsigned_to_nat(0u);
v_x_1440_ = l_Lean_Syntax_getArg(v_x_1430_, v___x_1439_);
v___x_1441_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__1));
lean_inc(v_x_1440_);
v___x_1442_ = l_Lean_Syntax_isOfKind(v_x_1440_, v___x_1441_);
if (v___x_1442_ == 0)
{
lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString___closed__1));
lean_inc(v_x_1440_);
v___x_1444_ = l_Lean_Syntax_isOfKind(v_x_1440_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; uint8_t v___x_1446_; 
v___x_1445_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString___closed__2));
lean_inc(v_x_1440_);
v___x_1446_ = l_Lean_Syntax_isOfKind(v_x_1440_, v___x_1445_);
if (v___x_1446_ == 0)
{
lean_object* v___x_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
lean_dec(v_x_1440_);
v___x_1447_ = lean_obj_once(&l_Lake_Toml_elabSimpleKey___closed__3, &l_Lake_Toml_elabSimpleKey___closed__3_once, _init_l_Lake_Toml_elabSimpleKey___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1430_, v___x_1447_, v_a_1431_, v_a_1432_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
lean_dec(v_x_1430_);
struct lean_results_1 _res = {v___y_1448_, v___y_1449_};
return _res;
}
else
{
lean_object* v___y_1450_; uint8_t v___y_1451_; 
lean_dec(v_x_1430_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicString(v_x_1440_, v_a_1431_, v_a_1432_);
v___y_1450_ = _res.v0;
v___y_1451_ = _res.v1;
}
lean_dec(v_x_1440_);
struct lean_results_1 _res = {v___y_1450_, v___y_1451_};
return _res;
}
}
else
{
lean_object* v___y_1452_; uint8_t v___y_1453_; 
lean_dec(v_x_1430_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabLiteralString(v_x_1440_, v_a_1431_, v_a_1432_);
v___y_1452_ = _res.v0;
v___y_1453_ = _res.v1;
}
lean_dec(v_x_1440_);
struct lean_results_1 _res = {v___y_1452_, v___y_1453_};
return _res;
}
}
else
{
lean_object* v___x_1454_; 
lean_dec(v_x_1430_);
v___x_1454_ = l_Lean_Syntax_isLit_x3f(v___x_1441_, v_x_1440_);
if (lean_obj_tag(v___x_1454_) == 1)
{
lean_object* v_val_1455_; uint8_t v_tag_1456_; 
lean_dec(v_x_1440_);
v_val_1455_ = lean_ctor_get(v___x_1454_, 0);
lean_inc(v_val_1455_);
lean_dec_ref_known(v___x_1454_, 1);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v_val_1455_, v_tag_1456_};
return _res;
}
else
{
lean_object* v___x_1457_; lean_object* v___y_1458_; uint8_t v___y_1459_; 
lean_dec(v___x_1454_);
v___x_1457_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabUnquotedKey___closed__4));
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1440_, v___x_1457_, v_a_1431_, v_a_1432_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
lean_dec(v_x_1440_);
struct lean_results_1 _res = {v___y_1458_, v___y_1459_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_elabSimpleKey___boxed(lean_object* v_x_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v_x_1460_, v_a_1461_, v_a_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v_a_1462_);
lean_dec_ref(v_a_1461_);
return v_res_1464_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg(lean_object* v_elabVal_1465_, size_t v_sz_1466_, size_t v_i_1467_, lean_object* v_bs_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
uint8_t v___x_1472_; 
v___x_1472_ = lean_usize_dec_lt(v_i_1467_, v_sz_1466_);
if (v___x_1472_ == 0)
{
uint8_t v_tag_1473_; 
lean_dec_ref(v_elabVal_1465_);
v_tag_1473_ = 0;
struct lean_results_1 _res = {v_bs_1468_, v_tag_1473_};
return _res;
}
else
{
lean_object* v_v_1474_; lean_object* v___x_1475_; lean_object* v_bs_x27_1476_; lean_object* v___x_1477_; 
v_v_1474_ = lean_array_uget(v_bs_1468_, v_i_1467_);
v___x_1475_ = lean_unsigned_to_nat(0u);
v_bs_x27_1476_ = lean_array_uset(v_bs_1468_, v_i_1467_, v___x_1475_);
lean_inc_ref(v_elabVal_1465_);
lean_inc(v___y_1470_);
lean_inc_ref(v___y_1469_);
v___x_1477_ = lean_apply_4(v_elabVal_1465_, v_v_1474_, v___y_1469_, v___y_1470_, lean_box(0));
if (lean_ptr_tag(v___x_1477_) == 0)
{
lean_object* v_a_1478_; size_t v___x_1479_; size_t v___x_1480_; lean_object* v___x_1481_; 
v_a_1478_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_a_1478_);
lean_dec_ref_known(v___x_1477_, 1);
v___x_1479_ = ((size_t)1ULL);
v___x_1480_ = lean_usize_add(v_i_1467_, v___x_1479_);
v___x_1481_ = lean_array_uset(v_bs_x27_1476_, v_i_1467_, v_a_1478_);
v_i_1467_ = v___x_1480_;
v_bs_1468_ = v___x_1481_;
goto _start;
}
else
{
lean_object* v_a_1484_; uint8_t v_tag_1485_; 
lean_dec_ref(v_bs_x27_1476_);
lean_dec_ref(v_elabVal_1465_);
v_a_1484_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_a_1484_);
lean_dec_ref_known(v___x_1477_, 1);
v_tag_1485_ = 1;
struct lean_results_1 _res = {v_a_1484_, v_tag_1485_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg___boxed(lean_object* v_elabVal_1486_, lean_object* v_sz_1487_, lean_object* v_i_1488_, lean_object* v_bs_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
size_t v_sz_boxed_1493_; size_t v_i_boxed_1494_; lean_object* v_res_1495_; 
v_sz_boxed_1493_ = lean_unbox_usize(v_sz_1487_);
lean_dec(v_sz_1487_);
v_i_boxed_1494_ = lean_unbox_usize(v_i_1488_);
lean_dec(v_i_1488_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg(v_elabVal_1486_, v_sz_boxed_1493_, v_i_boxed_1494_, v_bs_1489_, v___y_1490_, v___y_1491_);
v_res_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1495_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
return v_res_1495_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3(void){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__2));
v___x_1503_ = l_Lean_stringToMessageData(v___x_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg(lean_object* v_x_1504_, lean_object* v_elabVal_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_){
_start:
{
lean_object* v___x_1509_; uint8_t v___x_1510_; 
v___x_1509_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1));
lean_inc(v_x_1504_);
v___x_1510_ = l_Lean_Syntax_isOfKind(v_x_1504_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; lean_object* v___y_1512_; uint8_t v___y_1513_; 
lean_dec_ref(v_elabVal_1505_);
v___x_1511_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1504_, v___x_1511_, v_a_1506_, v_a_1507_);
v___y_1512_ = _res.v0;
v___y_1513_ = _res.v1;
}
lean_dec(v_x_1504_);
struct lean_results_1 _res = {v___y_1512_, v___y_1513_};
return _res;
}
else
{
lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v_xs_1516_; lean_object* v___x_1517_; size_t v_sz_1518_; size_t v___x_1519_; 
v___x_1514_ = lean_unsigned_to_nat(1u);
v___x_1515_ = l_Lean_Syntax_getArg(v_x_1504_, v___x_1514_);
lean_dec(v_x_1504_);
v_xs_1516_ = l_Lean_Syntax_getArgs(v___x_1515_);
lean_dec(v___x_1515_);
v___x_1517_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_xs_1516_);
lean_dec_ref(v_xs_1516_);
v_sz_1518_ = lean_array_size(v___x_1517_);
v___x_1519_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg(v_elabVal_1505_, v_sz_1518_, v___x_1519_, v___x_1517_, v_a_1506_, v_a_1507_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___boxed(lean_object* v_x_1522_, lean_object* v_elabVal_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_){
_start:
{
lean_object* v_res_1527_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg(v_x_1522_, v_elabVal_1523_, v_a_1524_, v_a_1525_);
v_res_1527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1527_, 0, _res.v0);
}
lean_dec(v_a_1525_);
lean_dec_ref(v_a_1524_);
return v_res_1527_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray(lean_object* v_00_u03b1_1528_, lean_object* v_x_1529_, lean_object* v_elabVal_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_){
_start:
{
return l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg(v_x_1529_, v_elabVal_1530_, v_a_1531_, v_a_1532_);
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___boxed(lean_object* v_00_u03b1_1536_, lean_object* v_x_1537_, lean_object* v_elabVal_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_){
_start:
{
lean_object* v_res_1542_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray(v_00_u03b1_1536_, v_x_1537_, v_elabVal_1538_, v_a_1539_, v_a_1540_);
v_res_1542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1542_, 0, _res.v0);
}
lean_dec(v_a_1540_);
lean_dec_ref(v_a_1539_);
return v_res_1542_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0(lean_object* v_00_u03b1_1543_, lean_object* v_elabVal_1544_, size_t v_sz_1545_, size_t v_i_1546_, lean_object* v_bs_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___redArg(v_elabVal_1544_, v_sz_1545_, v_i_1546_, v_bs_1547_, v___y_1548_, v___y_1549_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0___boxed(lean_object* v_00_u03b1_1553_, lean_object* v_elabVal_1554_, lean_object* v_sz_1555_, lean_object* v_i_1556_, lean_object* v_bs_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
size_t v_sz_boxed_1561_; size_t v_i_boxed_1562_; lean_object* v_res_1563_; 
v_sz_boxed_1561_ = lean_unbox_usize(v_sz_1555_);
lean_dec(v_sz_1555_);
v_i_boxed_1562_ = lean_unbox_usize(v_i_1556_);
lean_dec(v_i_1556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray_spec__0(v_00_u03b1_1553_, v_elabVal_1554_, v_sz_boxed_1561_, v_i_boxed_1562_, v_bs_1557_, v___y_1558_, v___y_1559_);
v_res_1563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1563_, 0, _res.v0);
}
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1(size_t v_sz_1564_, size_t v_i_1565_, lean_object* v_bs_1566_){
_start:
{
uint8_t v___x_1567_; 
v___x_1567_ = lean_usize_dec_lt(v_i_1565_, v_sz_1564_);
if (v___x_1567_ == 0)
{
lean_object* v___x_1568_; 
v___x_1568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1568_, 0, v_bs_1566_);
return v___x_1568_;
}
else
{
lean_object* v_v_1569_; lean_object* v___x_1570_; lean_object* v_bs_x27_1571_; size_t v___x_1572_; size_t v___x_1573_; lean_object* v___x_1574_; 
v_v_1569_ = lean_array_uget(v_bs_1566_, v_i_1565_);
v___x_1570_ = lean_unsigned_to_nat(0u);
v_bs_x27_1571_ = lean_array_uset(v_bs_1566_, v_i_1565_, v___x_1570_);
v___x_1572_ = ((size_t)1ULL);
v___x_1573_ = lean_usize_add(v_i_1565_, v___x_1572_);
v___x_1574_ = lean_array_uset(v_bs_x27_1571_, v_i_1565_, v_v_1569_);
v_i_1565_ = v___x_1573_;
v_bs_1566_ = v___x_1574_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1___boxed(lean_object* v_sz_1576_, lean_object* v_i_1577_, lean_object* v_bs_1578_){
_start:
{
size_t v_sz_boxed_1579_; size_t v_i_boxed_1580_; lean_object* v_res_1581_; 
v_sz_boxed_1579_ = lean_unbox_usize(v_sz_1576_);
lean_dec(v_sz_1576_);
v_i_boxed_1580_ = lean_unbox_usize(v_i_1577_);
lean_dec(v_i_1577_);
v_res_1581_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1(v_sz_boxed_1579_, v_i_boxed_1580_, v_bs_1578_);
return v_res_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg(lean_object* v_msg_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_){
_start:
{
lean_object* v_ref_1586_; lean_object* v___y_1587_; uint8_t v___y_1588_; lean_object* v___x_1589_; uint8_t v_tag_1590_; 
v_ref_1586_ = lean_ctor_get(v___y_1583_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0_spec__0_spec__1(v_msg_1582_, v___y_1583_, v___y_1584_);
v___y_1587_ = _res.v0;
v___y_1588_ = _res.v1;
}
lean_inc(v_ref_1586_);
v___x_1589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1589_, 0, v_ref_1586_);
lean_ctor_set(v___x_1589_, 1, v___y_1587_);
v_tag_1590_ = 1;
struct lean_results_1 _res = {v___x_1589_, v_tag_1590_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
lean_object* v_res_1595_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg(v_msg_1591_, v___y_1592_, v___y_1593_);
v_res_1595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1595_, 0, _res.v0);
}
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
return v_res_1595_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg(lean_object* v_ref_1596_, lean_object* v_msg_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_){
_start:
{
lean_object* v_toCold_1602_; lean_object* v_currRecDepth_1603_; lean_object* v_ref_1604_; uint16_t v_optionFlags_1605_; uint8_t v_suppressElabErrors_1606_; uint8_t v_checkDeprecated_1607_; uint8_t v_isRecordingDeps_1608_; lean_object* v_ref_1609_; lean_object* v___x_1610_; lean_object* v___y_1611_; uint8_t v___y_1612_; 
v_toCold_1602_ = lean_ctor_get(v___y_1599_, 0);
v_currRecDepth_1603_ = lean_ctor_get(v___y_1599_, 1);
v_ref_1604_ = lean_ctor_get(v___y_1599_, 2);
v_optionFlags_1605_ = lean_ctor_get_uint16(v___y_1599_, sizeof(void*)*3);
v_suppressElabErrors_1606_ = lean_ctor_get_uint8(v___y_1599_, sizeof(void*)*3 + 2);
v_checkDeprecated_1607_ = lean_ctor_get_uint8(v___y_1599_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1608_ = lean_ctor_get_uint8(v___y_1599_, sizeof(void*)*3 + 4);
v_ref_1609_ = l_Lean_replaceRef(v_ref_1596_, v_ref_1604_);
lean_inc(v_currRecDepth_1603_);
lean_inc_ref(v_toCold_1602_);
v___x_1610_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1610_, 0, v_toCold_1602_);
lean_ctor_set(v___x_1610_, 1, v_currRecDepth_1603_);
lean_ctor_set(v___x_1610_, 2, v_ref_1609_);
lean_ctor_set_uint16(v___x_1610_, sizeof(void*)*3, v_optionFlags_1605_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*3 + 2, v_suppressElabErrors_1606_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*3 + 3, v_checkDeprecated_1607_);
lean_ctor_set_uint8(v___x_1610_, sizeof(void*)*3 + 4, v_isRecordingDeps_1608_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg(v_msg_1597_, v___x_1610_, v___y_1600_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
lean_dec_ref_known(v___x_1610_, 3);
struct lean_results_1 _res = {v___y_1611_, v___y_1612_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg___boxed(lean_object* v_ref_1613_, lean_object* v_msg_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v_res_1619_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg(v_ref_1613_, v_msg_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
v_res_1619_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1619_, 0, _res.v0);
}
lean_dec(v___y_1617_);
lean_dec_ref(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v_ref_1613_);
return v_res_1619_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1622_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__1));
v___x_1623_ = l_Lean_stringToMessageData(v___x_1622_);
return v___x_1623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2(lean_object* v_t_1624_, lean_object* v_as_1625_, size_t v_i_1626_, size_t v_stop_1627_, lean_object* v_b_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v_fst_1634_; lean_object* v_snd_1635_; uint8_t v___x_1640_; 
v___x_1640_ = lean_usize_dec_eq(v_i_1626_, v_stop_1627_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___y_1643_; uint8_t v___y_1644_; 
v___x_1641_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0));
v___x_1642_ = lean_array_uget_borrowed(v_as_1625_, v_i_1626_);
lean_inc(v___x_1642_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v___x_1642_, v___y_1630_, v___y_1631_);
v___y_1643_ = _res.v0;
v___y_1644_ = _res.v1;
}
if (v___y_1644_ == 0)
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1645_ = l_Lean_Name_str___override(v_b_1628_, v___y_1643_);
lean_inc_ref(v_t_1624_);
lean_inc(v___x_1645_);
v___x_1646_ = l_Lake_Toml_RBDict_findEntry_x3f___redArg(v___x_1641_, v___x_1645_, v_t_1624_);
if (!lean_is_scalar(v___x_1646_))
{
lean_object* v_val_1649_; lean_object* v_snd_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1665_; 
v_val_1649_ = lean_ctor_get(v___x_1646_, 0);
lean_inc(v_val_1649_);
lean_dec_ref_known(v___x_1646_, 1);
v_snd_1650_ = lean_ctor_get(v_val_1649_, 1);
v_isSharedCheck_1665_ = !lean_is_exclusive(v_val_1649_);
if (v_isSharedCheck_1665_ == 0)
{
lean_object* v_unused_1666_; 
v_unused_1666_ = lean_ctor_get(v_val_1649_, 0);
lean_dec(v_unused_1666_);
v___x_1652_ = v_val_1649_;
v_isShared_1653_ = v_isSharedCheck_1665_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_snd_1650_);
lean_dec(v_val_1649_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1665_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
if (!lean_is_scalar(v_snd_1650_))
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1657_; 
lean_dec_ref_known(v_snd_1650_, 1);
v___x_1654_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2);
lean_inc(v___x_1645_);
v___x_1655_ = l_Lean_MessageData_ofName(v___x_1645_);
if (v_isShared_1653_ == 0)
{
lean_ctor_set_tag(v___x_1652_, 8);
lean_ctor_set(v___x_1652_, 1, v___x_1655_);
lean_ctor_set(v___x_1652_, 0, v___x_1654_);
v___x_1657_ = v___x_1652_;
goto v_reusejp_1656_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v___x_1654_);
lean_ctor_set(v_reuseFailAlloc_1664_, 1, v___x_1655_);
v___x_1657_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1656_;
}
v_reusejp_1656_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___x_1658_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3);
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v___x_1657_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg(v___x_1642_, v___x_1659_, v___y_1629_, v___y_1630_, v___y_1631_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
lean_dec_ref(v___y_1629_);
if (v___y_1661_ == 0)
{
lean_object* v_snd_1662_; 
v_snd_1662_ = lean_ctor_get(v___y_1660_, 1);
lean_inc(v_snd_1662_);
lean_dec(v___y_1660_);
v_fst_1634_ = v___x_1645_;
v_snd_1635_ = v_snd_1662_;
goto v___jp_1633_;
}
else
{
uint8_t v_tag_1663_; 
lean_dec(v___x_1645_);
lean_dec_ref(v_t_1624_);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1663_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1652_);
v_fst_1634_ = v___x_1645_;
v_snd_1635_ = v___y_1629_;
goto v___jp_1633_;
}
}
}
else
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = lean_box(0);
lean_inc(v___x_1645_);
v___x_1648_ = l_Lake_Toml_RBDict_push___redArg(v___x_1641_, v___x_1645_, v___x_1647_, v___y_1629_);
v_fst_1634_ = v___x_1645_;
v_snd_1635_ = v___x_1648_;
goto v___jp_1633_;
}
}
else
{
uint8_t v_tag_1667_; 
lean_dec_ref(v___y_1629_);
lean_dec(v_b_1628_);
lean_dec_ref(v_t_1624_);
v_tag_1667_ = 1;
struct lean_results_1 _res = {v___y_1643_, v_tag_1667_};
return _res;
}
}
else
{
lean_object* v___x_1668_; uint8_t v_tag_1669_; 
lean_dec_ref(v_t_1624_);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v_b_1628_);
lean_ctor_set(v___x_1668_, 1, v___y_1629_);
v_tag_1669_ = 0;
struct lean_results_1 _res = {v___x_1668_, v_tag_1669_};
return _res;
}
v___jp_1633_:
{
size_t v___x_1636_; size_t v___x_1637_; 
v___x_1636_ = ((size_t)1ULL);
v___x_1637_ = lean_usize_add(v_i_1626_, v___x_1636_);
v_i_1626_ = v___x_1637_;
v_b_1628_ = v_fst_1634_;
v___y_1629_ = v_snd_1635_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___boxed(lean_object* v_t_1670_, lean_object* v_as_1671_, lean_object* v_i_1672_, lean_object* v_stop_1673_, lean_object* v_b_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
size_t v_i_boxed_1679_; size_t v_stop_boxed_1680_; lean_object* v_res_1681_; 
v_i_boxed_1679_ = lean_unbox_usize(v_i_1672_);
lean_dec(v_i_1672_);
v_stop_boxed_1680_ = lean_unbox_usize(v_stop_1673_);
lean_dec(v_stop_1673_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2(v_t_1670_, v_as_1671_, v_i_boxed_1679_, v_stop_boxed_1680_, v_b_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec_ref(v_as_1671_);
return v_res_1681_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3(uint8_t v___x_1682_, lean_object* v_as_1683_, size_t v_i_1684_, size_t v_stop_1685_, lean_object* v_b_1686_){
_start:
{
lean_object* v___y_1688_; uint8_t v___x_1692_; 
v___x_1692_ = lean_usize_dec_eq(v_i_1684_, v_stop_1685_);
if (v___x_1692_ == 0)
{
lean_object* v_fst_1693_; uint8_t v___x_1694_; 
v_fst_1693_ = lean_ctor_get(v_b_1686_, 0);
v___x_1694_ = lean_unbox(v_fst_1693_);
if (v___x_1694_ == 0)
{
lean_object* v_snd_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1703_; 
v_snd_1695_ = lean_ctor_get(v_b_1686_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_b_1686_);
if (v_isSharedCheck_1703_ == 0)
{
lean_object* v_unused_1704_; 
v_unused_1704_ = lean_ctor_get(v_b_1686_, 0);
lean_dec(v_unused_1704_);
v___x_1697_ = v_b_1686_;
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
else
{
lean_inc(v_snd_1695_);
lean_dec(v_b_1686_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1703_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1699_ = lean_box(v___x_1682_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v___x_1699_);
v___x_1701_ = v___x_1697_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1699_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_snd_1695_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
v___y_1688_ = v___x_1701_;
goto v___jp_1687_;
}
}
}
else
{
lean_object* v_snd_1705_; lean_object* v___x_1707_; uint8_t v_isShared_1708_; uint8_t v_isSharedCheck_1715_; 
v_snd_1705_ = lean_ctor_get(v_b_1686_, 1);
v_isSharedCheck_1715_ = !lean_is_exclusive(v_b_1686_);
if (v_isSharedCheck_1715_ == 0)
{
lean_object* v_unused_1716_; 
v_unused_1716_ = lean_ctor_get(v_b_1686_, 0);
lean_dec(v_unused_1716_);
v___x_1707_ = v_b_1686_;
v_isShared_1708_ = v_isSharedCheck_1715_;
goto v_resetjp_1706_;
}
else
{
lean_inc(v_snd_1705_);
lean_dec(v_b_1686_);
v___x_1707_ = lean_box(0);
v_isShared_1708_ = v_isSharedCheck_1715_;
goto v_resetjp_1706_;
}
v_resetjp_1706_:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1713_; 
v___x_1709_ = lean_array_uget_borrowed(v_as_1683_, v_i_1684_);
lean_inc(v___x_1709_);
v___x_1710_ = lean_array_push(v_snd_1705_, v___x_1709_);
v___x_1711_ = lean_box(v___x_1692_);
if (v_isShared_1708_ == 0)
{
lean_ctor_set(v___x_1707_, 1, v___x_1710_);
lean_ctor_set(v___x_1707_, 0, v___x_1711_);
v___x_1713_ = v___x_1707_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v___x_1711_);
lean_ctor_set(v_reuseFailAlloc_1714_, 1, v___x_1710_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
v___y_1688_ = v___x_1713_;
goto v___jp_1687_;
}
}
}
}
else
{
return v_b_1686_;
}
v___jp_1687_:
{
size_t v___x_1689_; size_t v___x_1690_; 
v___x_1689_ = ((size_t)1ULL);
v___x_1690_ = lean_usize_add(v_i_1684_, v___x_1689_);
v_i_1684_ = v___x_1690_;
v_b_1686_ = v___y_1688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3___boxed(lean_object* v___x_1717_, lean_object* v_as_1718_, lean_object* v_i_1719_, lean_object* v_stop_1720_, lean_object* v_b_1721_){
_start:
{
uint8_t v___x_5045__boxed_1722_; size_t v_i_boxed_1723_; size_t v_stop_boxed_1724_; lean_object* v_res_1725_; 
v___x_5045__boxed_1722_ = lean_unbox(v___x_1717_);
v_i_boxed_1723_ = lean_unbox_usize(v_i_1719_);
lean_dec(v_i_1719_);
v_stop_boxed_1724_ = lean_unbox_usize(v_stop_1720_);
lean_dec(v_stop_1720_);
v_res_1725_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3(v___x_5045__boxed_1722_, v_as_1718_, v_i_boxed_1723_, v_stop_boxed_1724_, v_b_1721_);
lean_dec_ref(v_as_1718_);
return v_res_1725_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3(void){
_start:
{
lean_object* v___x_1732_; lean_object* v___x_1733_; 
v___x_1732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__2));
v___x_1733_ = l_Lean_stringToMessageData(v___x_1732_);
return v___x_1733_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7(void){
_start:
{
lean_object* v___x_1740_; lean_object* v___x_1741_; 
v___x_1740_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__6));
v___x_1741_ = l_Lean_stringToMessageData(v___x_1740_);
return v___x_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5(lean_object* v_elabVal_1744_, lean_object* v_as_1745_, size_t v_i_1746_, size_t v_stop_1747_, lean_object* v_b_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v_a_1753_; lean_object* v___y_1759_; uint8_t v___x_1761_; 
v___x_1761_ = lean_usize_dec_eq(v_i_1746_, v_stop_1747_);
if (v___x_1761_ == 0)
{
lean_object* v___x_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1762_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__1));
v___x_1763_ = lean_array_uget_borrowed(v_as_1745_, v_i_1746_);
lean_inc(v___x_1763_);
v___x_1764_ = l_Lean_Syntax_isOfKind(v___x_1763_, v___x_1762_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; 
lean_dec_ref(v_b_1748_);
v___x_1765_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v___x_1763_, v___x_1765_, v___y_1749_, v___y_1750_);
v___x_1766_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1766_, 0, _res.v0);
}
v___y_1759_ = v___x_1766_;
goto v___jp_1758_;
}
else
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1767_ = lean_unsigned_to_nat(0u);
v___x_1768_ = l_Lean_Syntax_getArg(v___x_1763_, v___x_1767_);
v___x_1769_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__5));
lean_inc(v___x_1768_);
v___x_1770_ = l_Lean_Syntax_isOfKind(v___x_1768_, v___x_1769_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; 
lean_dec_ref(v_b_1748_);
v___x_1771_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v___x_1768_, v___x_1771_, v___y_1749_, v___y_1750_);
v___x_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1772_, 0, _res.v0);
}
lean_dec(v___x_1768_);
v___y_1759_ = v___x_1772_;
goto v___jp_1758_;
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v_v_1775_; lean_object* v___y_1777_; lean_object* v_fst_1778_; lean_object* v_snd_1779_; lean_object* v___y_1804_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; uint8_t v___x_1830_; 
v___x_1773_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0));
v___x_1774_ = lean_unsigned_to_nat(2u);
v_v_1775_ = l_Lean_Syntax_getArg(v___x_1763_, v___x_1774_);
v___x_1826_ = l_Lean_Syntax_getArg(v___x_1768_, v___x_1767_);
v___x_1827_ = l_Lean_Syntax_getArgs(v___x_1826_);
lean_dec(v___x_1826_);
v___x_1828_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__8));
v___x_1829_ = lean_array_get_size(v___x_1827_);
v___x_1830_ = lean_nat_dec_lt(v___x_1767_, v___x_1829_);
if (v___x_1830_ == 0)
{
lean_dec_ref(v___x_1827_);
v___y_1804_ = v___x_1828_;
goto v___jp_1803_;
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; size_t v___x_1833_; size_t v___x_1834_; lean_object* v___x_1835_; lean_object* v_snd_1836_; 
v___x_1831_ = lean_box(v___x_1830_);
v___x_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v___x_1828_);
v___x_1833_ = ((size_t)0ULL);
v___x_1834_ = lean_usize_of_nat(v___x_1829_);
v___x_1835_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__3(v___x_1770_, v___x_1827_, v___x_1833_, v___x_1834_, v___x_1832_);
lean_dec_ref(v___x_1827_);
v_snd_1836_ = lean_ctor_get(v___x_1835_, 1);
lean_inc(v_snd_1836_);
lean_dec_ref(v___x_1835_);
v___y_1804_ = v_snd_1836_;
goto v___jp_1803_;
}
v___jp_1776_:
{
lean_object* v___y_1780_; uint8_t v___y_1781_; 
lean_inc(v___y_1777_);
{
struct lean_results_1 _res = l_Lake_Toml_elabSimpleKey(v___y_1777_, v___y_1749_, v___y_1750_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_object* v___x_1782_; uint8_t v___x_1783_; 
v___x_1782_ = l_Lean_Name_str___override(v_fst_1778_, v___y_1780_);
lean_inc_ref(v_snd_1779_);
lean_inc(v___x_1782_);
v___x_1783_ = l_Lake_Toml_RBDict_contains___redArg(v___x_1773_, v___x_1782_, v_snd_1779_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; 
lean_dec(v___y_1777_);
lean_inc_ref(v_elabVal_1744_);
lean_inc(v___y_1750_);
lean_inc_ref(v___y_1749_);
v___x_1784_ = lean_apply_4(v_elabVal_1744_, v_v_1775_, v___y_1749_, v___y_1750_, lean_box(0));
if (lean_ptr_tag(v___x_1784_) == 0)
{
lean_object* v_a_1785_; lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1793_; 
v_a_1785_ = lean_ctor_get(v___x_1784_, 0);
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1784_);
if (v_isSharedCheck_1793_ == 0)
{
v___x_1787_ = v___x_1784_;
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
else
{
lean_inc(v_a_1785_);
lean_dec(v___x_1784_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1790_; 
if (v_isShared_1788_ == 0)
{
lean_ctor_set_tag(v___x_1787_, 1);
v___x_1790_ = v___x_1787_;
goto v_reusejp_1789_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v_a_1785_);
v___x_1790_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1789_;
}
v_reusejp_1789_:
{
lean_object* v___x_1791_; 
v___x_1791_ = l_Lake_Toml_RBDict_push___redArg(v___x_1773_, v___x_1782_, v___x_1790_, v_snd_1779_);
v_a_1753_ = v___x_1791_;
goto v___jp_1752_;
}
}
}
else
{
lean_object* v_a_1794_; uint8_t v_tag_1795_; 
lean_dec(v___x_1782_);
lean_dec_ref(v_snd_1779_);
lean_dec_ref(v_elabVal_1744_);
v_a_1794_ = lean_ctor_get(v___x_1784_, 0);
lean_inc(v_a_1794_);
lean_dec_ref_known(v___x_1784_, 1);
v_tag_1795_ = 1;
struct lean_results_1 _res = {v_a_1794_, v_tag_1795_};
return _res;
}
}
else
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
lean_dec_ref(v_snd_1779_);
lean_dec(v_v_1775_);
v___x_1796_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__2);
v___x_1797_ = l_Lean_MessageData_ofName(v___x_1782_);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
v___x_1799_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBasicStringCore___closed__3);
v___x_1800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1798_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v___y_1777_, v___x_1800_, v___y_1749_, v___y_1750_);
v___x_1801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1801_, 0, _res.v0);
}
lean_dec(v___y_1777_);
v___y_1759_ = v___x_1801_;
goto v___jp_1758_;
}
}
else
{
uint8_t v_tag_1802_; 
lean_dec_ref(v_snd_1779_);
lean_dec(v_fst_1778_);
lean_dec(v___y_1777_);
lean_dec(v_v_1775_);
lean_dec_ref(v_elabVal_1744_);
v_tag_1802_ = 1;
struct lean_results_1 _res = {v___y_1780_, v_tag_1802_};
return _res;
}
}
v___jp_1803_:
{
size_t v_sz_1805_; size_t v___x_1806_; lean_object* v___x_1807_; 
v_sz_1805_ = lean_array_size(v___y_1804_);
v___x_1806_ = ((size_t)0ULL);
v___x_1807_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__1(v_sz_1805_, v___x_1806_, v___y_1804_);
if (!lean_is_scalar(v___x_1807_))
{
lean_object* v_val_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v_tailKey_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; 
lean_dec(v___x_1768_);
v_val_1810_ = lean_ctor_get(v___x_1807_, 0);
lean_inc(v_val_1810_);
lean_dec_ref_known(v___x_1807_, 1);
v___x_1811_ = lean_box(0);
v___x_1812_ = lean_array_get_size(v_val_1810_);
v___x_1813_ = lean_unsigned_to_nat(1u);
v___x_1814_ = lean_nat_sub(v___x_1812_, v___x_1813_);
v_tailKey_1815_ = lean_array_get(v___x_1811_, v_val_1810_, v___x_1814_);
lean_dec(v___x_1814_);
v___x_1816_ = lean_box(0);
v___x_1817_ = lean_array_pop(v_val_1810_);
v___x_1818_ = lean_array_get_size(v___x_1817_);
v___x_1819_ = lean_nat_dec_lt(v___x_1767_, v___x_1818_);
if (v___x_1819_ == 0)
{
lean_dec_ref(v___x_1817_);
v___y_1777_ = v_tailKey_1815_;
v_fst_1778_ = v___x_1816_;
v_snd_1779_ = v_b_1748_;
goto v___jp_1776_;
}
else
{
size_t v___x_1820_; lean_object* v___y_1821_; uint8_t v___y_1822_; 
v___x_1820_ = lean_usize_of_nat(v___x_1818_);
lean_inc_ref(v_b_1748_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2(v_b_1748_, v___x_1817_, v___x_1806_, v___x_1820_, v___x_1816_, v_b_1748_, v___y_1749_, v___y_1750_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
lean_dec_ref(v___x_1817_);
if (v___y_1822_ == 0)
{
lean_object* v_fst_1823_; lean_object* v_snd_1824_; 
v_fst_1823_ = lean_ctor_get(v___y_1821_, 0);
lean_inc(v_fst_1823_);
v_snd_1824_ = lean_ctor_get(v___y_1821_, 1);
lean_inc(v_snd_1824_);
lean_dec(v___y_1821_);
v___y_1777_ = v_tailKey_1815_;
v_fst_1778_ = v_fst_1823_;
v_snd_1779_ = v_snd_1824_;
goto v___jp_1776_;
}
else
{
uint8_t v_tag_1825_; 
lean_dec(v_tailKey_1815_);
lean_dec(v_v_1775_);
lean_dec_ref(v_elabVal_1744_);
v_tag_1825_ = 1;
struct lean_results_1 _res = {v___y_1821_, v_tag_1825_};
return _res;
}
}
}
else
{
lean_object* v___x_1808_; lean_object* v___x_1809_; 
lean_dec(v_v_1775_);
lean_dec_ref(v_b_1748_);
v___x_1808_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___closed__7);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v___x_1768_, v___x_1808_, v___y_1749_, v___y_1750_);
v___x_1809_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1809_, 0, _res.v0);
}
lean_dec(v___x_1768_);
v___y_1759_ = v___x_1809_;
goto v___jp_1758_;
}
}
}
}
}
else
{
uint8_t v_tag_1837_; 
lean_dec_ref(v_elabVal_1744_);
v_tag_1837_ = 0;
struct lean_results_1 _res = {v_b_1748_, v_tag_1837_};
return _res;
}
v___jp_1752_:
{
size_t v___x_1754_; size_t v___x_1755_; 
v___x_1754_ = ((size_t)1ULL);
v___x_1755_ = lean_usize_add(v_i_1746_, v___x_1754_);
v_i_1746_ = v___x_1755_;
v_b_1748_ = v_a_1753_;
goto _start;
}
v___jp_1758_:
{
if (lean_ptr_tag(v___y_1759_) == 0)
{
lean_object* v_a_1760_; 
v_a_1760_ = lean_ctor_get(v___y_1759_, 0);
lean_inc(v_a_1760_);
lean_dec_ref_known(v___y_1759_, 1);
v_a_1753_ = v_a_1760_;
goto v___jp_1752_;
}
else
{
lean_dec_ref(v_elabVal_1744_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1759_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1759_);
lean_dec_ref(v___y_1759_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5___boxed(lean_object* v_elabVal_1838_, lean_object* v_as_1839_, lean_object* v_i_1840_, lean_object* v_stop_1841_, lean_object* v_b_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_){
_start:
{
size_t v_i_boxed_1846_; size_t v_stop_boxed_1847_; lean_object* v_res_1848_; 
v_i_boxed_1846_ = lean_unbox_usize(v_i_1840_);
lean_dec(v_i_1840_);
v_stop_boxed_1847_ = lean_unbox_usize(v_stop_1841_);
lean_dec(v_stop_1841_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5(v_elabVal_1838_, v_as_1839_, v_i_boxed_1846_, v_stop_boxed_1847_, v_b_1842_, v___y_1843_, v___y_1844_);
v_res_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1848_, 0, _res.v0);
}
lean_dec(v___y_1844_);
lean_dec_ref(v___y_1843_);
lean_dec_ref(v_as_1839_);
return v_res_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4(lean_object* v_as_1849_, size_t v_i_1850_, size_t v_stop_1851_, lean_object* v_b_1852_){
_start:
{
lean_object* v___y_1854_; uint8_t v___x_1858_; 
v___x_1858_ = lean_usize_dec_eq(v_i_1850_, v_stop_1851_);
if (v___x_1858_ == 0)
{
lean_object* v___x_1859_; lean_object* v_snd_1860_; 
v___x_1859_ = lean_array_uget_borrowed(v_as_1849_, v_i_1850_);
v_snd_1860_ = lean_ctor_get(v___x_1859_, 1);
if (lean_obj_tag(v_snd_1860_) == 1)
{
lean_object* v_fst_1861_; lean_object* v_val_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; 
v_fst_1861_ = lean_ctor_get(v___x_1859_, 0);
v_val_1862_ = lean_ctor_get(v_snd_1860_, 0);
v___x_1863_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__2___closed__0));
lean_inc(v_val_1862_);
lean_inc(v_fst_1861_);
v___x_1864_ = l_Lake_Toml_RBDict_push___redArg(v___x_1863_, v_fst_1861_, v_val_1862_, v_b_1852_);
v___y_1854_ = v___x_1864_;
goto v___jp_1853_;
}
else
{
v___y_1854_ = v_b_1852_;
goto v___jp_1853_;
}
}
else
{
return v_b_1852_;
}
v___jp_1853_:
{
size_t v___x_1855_; size_t v___x_1856_; 
v___x_1855_ = ((size_t)1ULL);
v___x_1856_ = lean_usize_add(v_i_1850_, v___x_1855_);
v_i_1850_ = v___x_1856_;
v_b_1852_ = v___y_1854_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4___boxed(lean_object* v_as_1865_, lean_object* v_i_1866_, lean_object* v_stop_1867_, lean_object* v_b_1868_){
_start:
{
size_t v_i_boxed_1869_; size_t v_stop_boxed_1870_; lean_object* v_res_1871_; 
v_i_boxed_1869_ = lean_unbox_usize(v_i_1866_);
lean_dec(v_i_1866_);
v_stop_boxed_1870_ = lean_unbox_usize(v_stop_1867_);
lean_dec(v_stop_1867_);
v_res_1871_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4(v_as_1865_, v_i_boxed_1869_, v_stop_boxed_1870_, v_b_1868_);
lean_dec_ref(v_as_1865_);
return v_res_1871_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1878_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__2));
v___x_1879_ = l_Lean_stringToMessageData(v___x_1878_);
return v___x_1879_;
}
}
static lean_object* _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4(void){
_start:
{
lean_object* v___x_1880_; 
v___x_1880_ = l_Lake_Toml_RBDict_empty___redArg();
return v___x_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable(lean_object* v_x_1881_, lean_object* v_elabVal_1882_, lean_object* v_a_1883_, lean_object* v_a_1884_){
_start:
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1));
lean_inc(v_x_1881_);
v___x_1887_ = l_Lean_Syntax_isOfKind(v_x_1881_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; lean_object* v___y_1889_; uint8_t v___y_1890_; 
lean_dec_ref(v_elabVal_1882_);
v___x_1888_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__3);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1881_, v___x_1888_, v_a_1883_, v_a_1884_);
v___y_1889_ = _res.v0;
v___y_1890_ = _res.v1;
}
lean_dec(v_x_1881_);
struct lean_results_1 _res = {v___y_1889_, v___y_1890_};
return _res;
}
else
{
lean_object* v___x_1891_; lean_object* v_a_1893_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v_kvs_1905_; lean_object* v_t_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; uint8_t v___x_1909_; 
v___x_1891_ = lean_unsigned_to_nat(0u);
v___x_1903_ = lean_unsigned_to_nat(1u);
v___x_1904_ = l_Lean_Syntax_getArg(v_x_1881_, v___x_1903_);
lean_dec(v_x_1881_);
v_kvs_1905_ = l_Lean_Syntax_getArgs(v___x_1904_);
lean_dec(v___x_1904_);
v_t_1906_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4);
v___x_1907_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_kvs_1905_);
lean_dec_ref(v_kvs_1905_);
v___x_1908_ = lean_array_get_size(v___x_1907_);
v___x_1909_ = lean_nat_dec_lt(v___x_1891_, v___x_1908_);
if (v___x_1909_ == 0)
{
lean_dec_ref(v___x_1907_);
lean_dec_ref(v_elabVal_1882_);
v_a_1893_ = v_t_1906_;
goto v___jp_1892_;
}
else
{
size_t v___x_1910_; size_t v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v___x_1910_ = ((size_t)0ULL);
v___x_1911_ = lean_usize_of_nat(v___x_1908_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__5(v_elabVal_1882_, v___x_1907_, v___x_1910_, v___x_1911_, v_t_1906_, v_a_1883_, v_a_1884_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
lean_dec_ref(v___x_1907_);
if (v___y_1913_ == 0)
{
v_a_1893_ = v___y_1912_;
goto v___jp_1892_;
}
else
{
uint8_t v_tag_1914_; 
v_tag_1914_ = 1;
struct lean_results_1 _res = {v___y_1912_, v_tag_1914_};
return _res;
}
}
v___jp_1892_:
{
lean_object* v_items_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; uint8_t v___x_1897_; 
v_items_1894_ = lean_ctor_get(v_a_1893_, 0);
lean_inc_ref(v_items_1894_);
lean_dec_ref(v_a_1893_);
v___x_1895_ = lean_obj_once(&l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4, &l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4_once, _init_l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__4);
v___x_1896_ = lean_array_get_size(v_items_1894_);
v___x_1897_ = lean_nat_dec_lt(v___x_1891_, v___x_1896_);
if (v___x_1897_ == 0)
{
uint8_t v_tag_1898_; 
lean_dec_ref(v_items_1894_);
v_tag_1898_ = 0;
struct lean_results_1 _res = {v___x_1895_, v_tag_1898_};
return _res;
}
else
{
size_t v___x_1899_; size_t v___x_1900_; lean_object* v___x_1901_; uint8_t v_tag_1902_; 
v___x_1899_ = ((size_t)0ULL);
v___x_1900_ = lean_usize_of_nat(v___x_1896_);
v___x_1901_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__4(v_items_1894_, v___x_1899_, v___x_1900_, v___x_1895_);
lean_dec_ref(v_items_1894_);
v_tag_1902_ = 0;
struct lean_results_1 _res = {v___x_1901_, v_tag_1902_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___boxed(lean_object* v_x_1915_, lean_object* v_elabVal_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v_res_1920_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable(v_x_1915_, v_elabVal_1916_, v_a_1917_, v_a_1918_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v_a_1918_);
lean_dec_ref(v_a_1917_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0(lean_object* v_00_u03b1_1921_, lean_object* v_ref_1922_, lean_object* v_msg_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___redArg(v_ref_1922_, v_msg_1923_, v___y_1924_, v___y_1925_, v___y_1926_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0___boxed(lean_object* v_00_u03b1_1930_, lean_object* v_ref_1931_, lean_object* v_msg_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_){
_start:
{
lean_object* v_res_1937_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0(v_00_u03b1_1930_, v_ref_1931_, v_msg_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v_res_1937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1937_, 0, _res.v0);
}
lean_dec(v___y_1935_);
lean_dec_ref(v___y_1934_);
lean_dec_ref(v___y_1933_);
lean_dec(v_ref_1931_);
return v_res_1937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0(lean_object* v_00_u03b1_1938_, lean_object* v_msg_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___redArg(v_msg_1939_, v___y_1941_, v___y_1942_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1946_, lean_object* v_msg_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_){
_start:
{
lean_object* v_res_1952_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable_spec__0_spec__0(v_00_u03b1_1946_, v_msg_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v_res_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1952_, 0, _res.v0);
}
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
lean_dec_ref(v___y_1948_);
return v_res_1952_;
}
}
static lean_object* _init_l_Lake_Toml_elabVal___closed__1(void){
_start:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1954_ = ((lean_object*)(l_Lake_Toml_elabVal___closed__0));
v___x_1955_ = l_Lean_stringToMessageData(v___x_1954_);
return v___x_1955_;
}
}
LEAN_EXPORT lean_object* l_Lake_Toml_elabVal___boxed(lean_object* v_x_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l_Lake_Toml_elabVal(v_x_1956_, v_a_1957_, v_a_1958_);
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
lean_dec(v_a_1958_);
lean_dec_ref(v_a_1957_);
return v_res_1960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Toml_elabVal(lean_object* v_x_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_){
_start:
{
lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1965_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat___closed__1));
lean_inc(v_x_1961_);
v___x_1966_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1965_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; uint8_t v___x_1968_; 
v___x_1967_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt___closed__1));
lean_inc(v_x_1961_);
v___x_1968_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1967_);
if (v___x_1968_ == 0)
{
lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum___closed__1));
lean_inc(v_x_1961_);
v___x_1970_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; uint8_t v___x_1972_; 
v___x_1971_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum___closed__1));
lean_inc(v_x_1961_);
v___x_1972_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1971_);
if (v___x_1972_ == 0)
{
lean_object* v___x_1973_; uint8_t v___x_1974_; 
v___x_1973_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum___closed__1));
lean_inc(v_x_1961_);
v___x_1974_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1973_);
if (v___x_1974_ == 0)
{
lean_object* v___x_1975_; uint8_t v___x_1976_; 
v___x_1975_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime___closed__3));
lean_inc(v_x_1961_);
v___x_1976_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1975_);
if (v___x_1976_ == 0)
{
lean_object* v___x_1977_; uint8_t v___x_1978_; 
v___x_1977_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString___closed__1));
lean_inc(v_x_1961_);
v___x_1978_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1977_);
if (v___x_1978_ == 0)
{
lean_object* v___x_1979_; uint8_t v___x_1980_; 
v___x_1979_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean___closed__3));
lean_inc(v_x_1961_);
v___x_1980_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1979_);
if (v___x_1980_ == 0)
{
lean_object* v___x_1981_; uint8_t v___x_1982_; 
v___x_1981_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg___closed__1));
lean_inc(v_x_1961_);
v___x_1982_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1981_);
if (v___x_1982_ == 0)
{
lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = ((lean_object*)(l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable___closed__1));
lean_inc(v_x_1961_);
v___x_1984_ = l_Lean_Syntax_isOfKind(v_x_1961_, v___x_1983_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; lean_object* v___y_1986_; uint8_t v___y_1987_; 
v___x_1985_ = lean_obj_once(&l_Lake_Toml_elabVal___closed__1, &l_Lake_Toml_elabVal___closed__1_once, _init_l_Lake_Toml_elabVal___closed__1);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean_spec__0___redArg(v_x_1961_, v___x_1985_, v_a_1962_, v_a_1963_);
v___y_1986_ = _res.v0;
v___y_1987_ = _res.v1;
}
lean_dec(v_x_1961_);
struct lean_results_1 _res = {v___y_1986_, v___y_1987_};
return _res;
}
else
{
lean_object* v___x_1988_; lean_object* v___y_1989_; uint8_t v___y_1990_; 
v___x_1988_ = lean_alloc_closure((void*)(l_Lake_Toml_elabVal___boxed), 4, 0);
lean_inc(v_x_1961_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabInlineTable(v_x_1961_, v___x_1988_, v_a_1962_, v_a_1963_);
v___y_1989_ = _res.v0;
v___y_1990_ = _res.v1;
}
if (v___y_1990_ == 0)
{
lean_object* v___x_1991_; uint8_t v_tag_1992_; 
v___x_1991_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1991_, 0, v_x_1961_);
lean_ctor_set(v___x_1991_, 1, v___y_1989_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1991_, v_tag_1992_};
return _res;
}
else
{
uint8_t v_tag_1993_; 
lean_dec(v_x_1961_);
v_tag_1993_ = 1;
struct lean_results_1 _res = {v___y_1989_, v_tag_1993_};
return _res;
}
}
}
else
{
lean_object* v___x_1994_; lean_object* v___y_1995_; uint8_t v___y_1996_; 
v___x_1994_ = lean_alloc_closure((void*)(l_Lake_Toml_elabVal___boxed), 4, 0);
lean_inc(v_x_1961_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabArray___redArg(v_x_1961_, v___x_1994_, v_a_1962_, v_a_1963_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
if (v___y_1996_ == 0)
{
lean_object* v___x_1997_; uint8_t v_tag_1998_; 
v___x_1997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1997_, 0, v_x_1961_);
lean_ctor_set(v___x_1997_, 1, v___y_1995_);
v_tag_1998_ = 0;
struct lean_results_1 _res = {v___x_1997_, v_tag_1998_};
return _res;
}
else
{
uint8_t v_tag_1999_; 
lean_dec(v_x_1961_);
v_tag_1999_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_1999_};
return _res;
}
}
}
else
{
lean_object* v___y_2000_; uint8_t v___y_2001_; 
lean_inc(v_x_1961_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBoolean(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2000_ = _res.v0;
v___y_2001_ = _res.v1;
}
if (v___y_2001_ == 0)
{
lean_object* v___x_2002_; uint8_t v___x_2003_; uint8_t v_tag_2004_; 
v___x_2002_ = lean_alloc_ctor(3, 1, 1);
lean_ctor_set(v___x_2002_, 0, v_x_1961_);
v___x_2003_ = lean_unbox(v___y_2000_);
lean_dec(v___y_2000_);
lean_ctor_set_uint8(v___x_2002_, sizeof(void*)*1, v___x_2003_);
v_tag_2004_ = 0;
struct lean_results_1 _res = {v___x_2002_, v_tag_2004_};
return _res;
}
else
{
uint8_t v_tag_2005_; 
lean_dec(v_x_1961_);
v_tag_2005_ = 1;
struct lean_results_1 _res = {v___y_2000_, v_tag_2005_};
return _res;
}
}
}
else
{
lean_object* v___y_2006_; uint8_t v___y_2007_; 
lean_inc(v_x_1961_);
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabString(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
lean_object* v___x_2008_; uint8_t v_tag_2009_; 
v___x_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2008_, 0, v_x_1961_);
lean_ctor_set(v___x_2008_, 1, v___y_2006_);
v_tag_2009_ = 0;
struct lean_results_1 _res = {v___x_2008_, v_tag_2009_};
return _res;
}
else
{
uint8_t v_tag_2010_; 
lean_dec(v_x_1961_);
v_tag_2010_ = 1;
struct lean_results_1 _res = {v___y_2006_, v_tag_2010_};
return _res;
}
}
}
else
{
lean_object* v___y_2011_; uint8_t v___y_2012_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDateTime(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
if (v___y_2012_ == 0)
{
lean_object* v___x_2013_; uint8_t v_tag_2014_; 
v___x_2013_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2013_, 0, v_x_1961_);
lean_ctor_set(v___x_2013_, 1, v___y_2011_);
v_tag_2014_ = 0;
struct lean_results_1 _res = {v___x_2013_, v_tag_2014_};
return _res;
}
else
{
uint8_t v_tag_2015_; 
lean_dec(v_x_1961_);
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_2011_, v_tag_2015_};
return _res;
}
}
}
else
{
lean_object* v___y_2016_; uint8_t v___y_2017_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabHexNum(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2016_ = _res.v0;
v___y_2017_ = _res.v1;
}
if (v___y_2017_ == 0)
{
lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v_tag_2020_; 
v___x_2018_ = lean_nat_to_int(v___y_2016_);
v___x_2019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2019_, 0, v_x_1961_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v_tag_2020_ = 0;
struct lean_results_1 _res = {v___x_2019_, v_tag_2020_};
return _res;
}
else
{
uint8_t v_tag_2021_; 
lean_dec(v_x_1961_);
v_tag_2021_ = 1;
struct lean_results_1 _res = {v___y_2016_, v_tag_2021_};
return _res;
}
}
}
else
{
lean_object* v___y_2022_; uint8_t v___y_2023_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabOctNum(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2022_ = _res.v0;
v___y_2023_ = _res.v1;
}
if (v___y_2023_ == 0)
{
lean_object* v___x_2024_; lean_object* v___x_2025_; uint8_t v_tag_2026_; 
v___x_2024_ = lean_nat_to_int(v___y_2022_);
v___x_2025_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2025_, 0, v_x_1961_);
lean_ctor_set(v___x_2025_, 1, v___x_2024_);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v___x_2025_, v_tag_2026_};
return _res;
}
else
{
uint8_t v_tag_2027_; 
lean_dec(v_x_1961_);
v_tag_2027_ = 1;
struct lean_results_1 _res = {v___y_2022_, v_tag_2027_};
return _res;
}
}
}
else
{
lean_object* v___y_2028_; uint8_t v___y_2029_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabBinNum(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
if (v___y_2029_ == 0)
{
lean_object* v___x_2030_; lean_object* v___x_2031_; uint8_t v_tag_2032_; 
v___x_2030_ = lean_nat_to_int(v___y_2028_);
v___x_2031_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2031_, 0, v_x_1961_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v_tag_2032_ = 0;
struct lean_results_1 _res = {v___x_2031_, v_tag_2032_};
return _res;
}
else
{
uint8_t v_tag_2033_; 
lean_dec(v_x_1961_);
v_tag_2033_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2033_};
return _res;
}
}
}
else
{
lean_object* v___y_2034_; uint8_t v___y_2035_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabDecInt(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2034_ = _res.v0;
v___y_2035_ = _res.v1;
}
if (v___y_2035_ == 0)
{
lean_object* v___x_2036_; uint8_t v_tag_2037_; 
v___x_2036_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2036_, 0, v_x_1961_);
lean_ctor_set(v___x_2036_, 1, v___y_2034_);
v_tag_2037_ = 0;
struct lean_results_1 _res = {v___x_2036_, v_tag_2037_};
return _res;
}
else
{
uint8_t v_tag_2038_; 
lean_dec(v_x_1961_);
v_tag_2038_ = 1;
struct lean_results_1 _res = {v___y_2034_, v_tag_2038_};
return _res;
}
}
}
else
{
lean_object* v___y_2039_; uint8_t v___y_2040_; 
{
struct lean_results_1 _res = l___private_Lake_Toml_Elab_Value_0__Lake_Toml_elabFloat(v_x_1961_, v_a_1962_, v_a_1963_);
v___y_2039_ = _res.v0;
v___y_2040_ = _res.v1;
}
if (v___y_2040_ == 0)
{
lean_object* v___x_2041_; double v___x_2042_; uint8_t v_tag_2043_; 
v___x_2041_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_2041_, 0, v_x_1961_);
v___x_2042_ = lean_unbox_float(v___y_2039_);
lean_dec(v___y_2039_);
lean_ctor_set_float(v___x_2041_, sizeof(void*)*1, v___x_2042_);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v___x_2041_, v_tag_2043_};
return _res;
}
else
{
uint8_t v_tag_2044_; 
lean_dec(v_x_1961_);
v_tag_2044_ = 1;
struct lean_results_1 _res = {v___y_2039_, v_tag_2044_};
return _res;
}
}
}
}
lean_object* runtime_initialize_Lake_Toml_Data_Value(uint8_t builtin);
lean_object* runtime_initialize_Lake_Toml_Grammar(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Toml_Elab_Value(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Toml_Data_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lake_Toml_Grammar(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Toml_Elab_Value(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Toml_Data_Value(uint8_t builtin);
lean_object* initialize_Lake_Toml_Grammar(uint8_t builtin);
lean_object* initialize_Lake_Toml_Grammar(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Toml_Elab_Value(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Toml_Data_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Toml_Grammar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Toml_Elab_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Toml_Elab_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Toml_Elab_Value(builtin);
}
#ifdef __cplusplus
}
#endif
