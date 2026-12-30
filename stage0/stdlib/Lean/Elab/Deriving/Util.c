// Lean compiler output
// Module: Lean.Elab.Deriving.Util
// Imports: public import Lean.Elab.Command import Lean.Elab.DeclNameGen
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getRef___redArg(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_matchesIdent(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Command_withScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_mkIdent(lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeCorrect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkCIdent(lean_object*);
lean_object* l_Lean_Syntax_node4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_NameGen_mkBaseNameWithSuffix_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray1___redArg(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Parser_Term_instBinder;
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_InductiveVal_isNested(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Parser_Term_implicitBinder(uint8_t);
lean_object* l_Lean_Parser_Term_explicitBinder(uint8_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedInductiveVal_default;
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Deriving_implicitBinderF___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_implicitBinderF___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_implicitBinderF;
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_instBinderF;
static lean_once_cell_t l_Lean_Elab_Deriving_explicitBinderF___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_explicitBinderF___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_explicitBinderF;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductArgNames___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductArgNames___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Deriving_mkInductArgNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Deriving_mkInductArgNames___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Deriving_mkInductArgNames___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductArgNames___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductArgNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductArgNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "explicit"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(141, 201, 75, 195, 250, 223, 114, 184)}};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__7_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9_value;
static lean_once_cell_t l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductiveApp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductiveApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductiveApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "implicitBinder"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(39, 181, 62, 102, 86, 14, 161, 96)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkImplicitBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkImplicitBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instBinder"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(198, 219, 89, 171, 221, 95, 22, 227)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstImplicitBinders(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstImplicitBinders___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "attrInstance"};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__0 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__0_value;
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value_aux_2),((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(241, 75, 242, 110, 47, 5, 20, 104)}};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1_value;
static const lean_string_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "attrKind"};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__2 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__2_value;
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value_aux_2),((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__2_value),LEAN_SCALAR_PTR_LITERAL(32, 164, 20, 104, 12, 221, 204, 110)}};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3_value;
static const lean_string_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__4 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__4_value;
static const lean_string_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__5 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__5_value;
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_1),((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__4_value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value_aux_2),((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__5_value),LEAN_SCALAR_PTR_LITERAL(107, 67, 254, 234, 65, 174, 209, 53)}};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6_value;
static const lean_string_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "expose"};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__7 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__7_value;
static const lean_ctor_object l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__7_value),LEAN_SCALAR_PTR_LITERAL(170, 113, 233, 77, 243, 78, 243, 129)}};
static const lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__8 = (const lean_object*)&l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__8_value;
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1;
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__2 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "cannot use `deriving ... @[expose]` with `"};
static const lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2;
static const lean_string_object l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "` as it has one or more private constructors"};
static const lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtorsAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Deriving_mkInstName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "inst"};
static const lean_object* l_Lean_Elab_Deriving_mkInstName___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstName___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Deriving_mkContext_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Deriving_mkContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__0_value;
static const lean_string_object l_Lean_Elab_Deriving_mkContext___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Deriving"};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkContext___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkContext___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__1_value),LEAN_SCALAR_PTR_LITERAL(195, 196, 35, 37, 101, 57, 52, 43)}};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__2 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__2_value;
static const lean_string_object l_Lean_Elab_Deriving_mkContext___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__3 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkContext___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__4 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Deriving_mkContext___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_mkContext___closed__5;
static const lean_string_object l_Lean_Elab_Deriving_mkContext___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instName: "};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__6 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Deriving_mkContext___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_mkContext___closed__7;
static const lean_string_object l_Lean_Elab_Deriving_mkContext___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " auxFunNames: "};
static const lean_object* l_Lean_Elab_Deriving_mkContext___closed__8 = (const lean_object*)&l_Lean_Elab_Deriving_mkContext___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Deriving_mkContext___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_mkContext___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkContext(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "anonymousCtor"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 53, 154, 97, 179, 232, 94, 186)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "localinst"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(49, 72, 186, 87, 62, 92, 205, 11)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__6_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letIdDecl"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__8_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(82, 96, 243, 36, 251, 209, 136, 237)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "letId"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__10 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__10_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(67, 92, 92, 51, 38, 250, 60, 190)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__12 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__12_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":="};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__15 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkLocalInstanceLetDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkLocalInstanceLetDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "let"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 166, 195, 152, 24, 103, 8, 2)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Command"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declModifiers"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instance"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "declId"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__4_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "declSig"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "declValSimple"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__6_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__7_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__8_value;
static const lean_array_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__9 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "attributes"};
static const lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__0_value),LEAN_SCALAR_PTR_LITERAL(66, 184, 196, 169, 25, 125, 40, 35)}};
static const lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__1_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "@["};
static const lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__2 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__2_value;
static const lean_string_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "method_specs"};
static const lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__3 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Deriving_mkInstanceCmds___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__4;
static const lean_ctor_object l_Lean_Elab_Deriving_mkInstanceCmds___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__3_value),LEAN_SCALAR_PTR_LITERAL(101, 159, 225, 215, 58, 146, 25, 204)}};
static const lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___closed__5 = (const lean_object*)&l_Lean_Elab_Deriving_mkInstanceCmds___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstanceCmds(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Deriving_groupByMutualBlock___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Deriving_groupByMutualBlock___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_groupByMutualBlock___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Deriving_groupByMutualBlock___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_groupByMutualBlock___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Deriving_groupByMutualBlock___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_groupByMutualBlock___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_groupByMutualBlock(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_groupByMutualBlock___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Deriving_mkDiscr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "matchDiscr"};
static const lean_object* l_Lean_Elab_Deriving_mkDiscr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 51, 127, 238, 206, 239, 57, 130)}};
static const lean_object* l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscr___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "explicitBinder"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 119, 193, 23, 170, 93, 183, 238)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkHeader(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkHeader___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscrs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Elab_Deriving_implicitBinderF___closed__0(void){
_start:
{
uint8_t v___x_1_; lean_object* v___x_2_; 
v___x_1_ = 0;
v___x_2_ = l_Lean_Parser_Term_implicitBinder(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_implicitBinderF(void){
_start:
{
lean_object* v___x_3_; 
v___x_3_ = lean_obj_once(&l_Lean_Elab_Deriving_implicitBinderF___closed__0, &l_Lean_Elab_Deriving_implicitBinderF___closed__0_once, _init_l_Lean_Elab_Deriving_implicitBinderF___closed__0);
return v___x_3_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_instBinderF(void){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Lean_Parser_Term_instBinder;
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_explicitBinderF___closed__0(void){
_start:
{
uint8_t v___x_5_; lean_object* v___x_6_; 
v___x_5_ = 0;
v___x_6_ = l_Lean_Parser_Term_explicitBinder(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_explicitBinderF(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Lean_Elab_Deriving_explicitBinderF___closed__0, &l_Lean_Elab_Deriving_explicitBinderF___closed__0_once, _init_l_Lean_Elab_Deriving_explicitBinderF___closed__0);
return v___x_7_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0(lean_object* v_k_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_){
_start:
{
lean_object* v___x_18_; 
lean_inc(v___y_16_);
lean_inc_ref(v___y_15_);
lean_inc(v___y_14_);
lean_inc_ref(v___y_13_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
v___x_18_ = lean_apply_9(v_k_8_, v_b_11_, v_c_12_, v___y_9_, v___y_10_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_18_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_18_);
lean_dec_ref(v___x_18_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0___boxed(lean_object* v_k_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v_b_22_, lean_object* v_c_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0(v_k_19_, v___y_20_, v___y_21_, v_b_22_, v_c_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_29_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg(lean_object* v_type_30_, lean_object* v_k_31_, uint8_t v_cleanupAnnotations_32_, uint8_t v_whnfType_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v___f_41_; lean_object* v___y_42_; uint8_t v___y_43_; 
lean_inc(v___y_35_);
lean_inc_ref(v___y_34_);
v___f_41_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_41_, 0, v_k_31_);
lean_closure_set(v___f_41_, 1, v___y_34_);
lean_closure_set(v___f_41_, 2, v___y_35_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_30_, v___f_41_, v_cleanupAnnotations_32_, v_whnfType_33_, v___y_36_, v___y_37_, v___y_38_, v___y_39_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
struct lean_results_1 _res = {v___y_42_, v___y_43_};
return _res;
}
else
{
uint8_t v_tag_44_; 
v_tag_44_ = 1;
struct lean_results_1 _res = {v___y_42_, v_tag_44_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___boxed(lean_object* v_type_45_, lean_object* v_k_46_, lean_object* v_cleanupAnnotations_47_, lean_object* v_whnfType_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_56_; uint8_t v_whnfType_boxed_57_; lean_object* v_res_58_; 
v_cleanupAnnotations_boxed_56_ = lean_unbox(v_cleanupAnnotations_47_);
v_whnfType_boxed_57_ = lean_unbox(v_whnfType_48_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg(v_type_45_, v_k_46_, v_cleanupAnnotations_boxed_56_, v_whnfType_boxed_57_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1(lean_object* v_00_u03b1_59_, lean_object* v_type_60_, lean_object* v_k_61_, uint8_t v_cleanupAnnotations_62_, uint8_t v_whnfType_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg(v_type_60_, v_k_61_, v_cleanupAnnotations_62_, v_whnfType_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___boxed(lean_object* v_00_u03b1_73_, lean_object* v_type_74_, lean_object* v_k_75_, lean_object* v_cleanupAnnotations_76_, lean_object* v_whnfType_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_85_; uint8_t v_whnfType_boxed_86_; lean_object* v_res_87_; 
v_cleanupAnnotations_boxed_85_ = lean_unbox(v_cleanupAnnotations_76_);
v_whnfType_boxed_86_ = lean_unbox(v_whnfType_77_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1(v_00_u03b1_73_, v_type_74_, v_k_75_, v_cleanupAnnotations_boxed_85_, v_whnfType_boxed_86_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
return v_res_87_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg(lean_object* v_as_88_, size_t v_sz_89_, size_t v_i_90_, lean_object* v_b_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_){
_start:
{
uint8_t v___x_96_; 
v___x_96_ = lean_usize_dec_lt(v_i_90_, v_sz_89_);
if (v___x_96_ == 0)
{
uint8_t v_tag_97_; 
v_tag_97_ = 0;
struct lean_results_1 _res = {v_b_91_, v_tag_97_};
return _res;
}
else
{
lean_object* v_a_98_; lean_object* v___x_99_; lean_object* v___y_100_; uint8_t v___y_101_; 
v_a_98_ = lean_array_uget_borrowed(v_as_88_, v_i_90_);
v___x_99_ = l_Lean_Expr_fvarId_x21(v_a_98_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_99_, v___y_92_, v___y_93_, v___y_94_);
v___y_100_ = _res.v0;
v___y_101_ = _res.v1;
}
if (v___y_101_ == 0)
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___y_104_; uint8_t v___y_105_; 
v___x_102_ = l_Lean_LocalDecl_userName(v___y_100_);
lean_dec(v___y_100_);
v___x_103_ = l_Lean_Name_eraseMacroScopes(v___x_102_);
lean_dec(v___x_102_);
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_103_, v___y_93_, v___y_94_);
v___y_104_ = _res.v0;
v___y_105_ = _res.v1;
}
if (v___y_105_ == 0)
{
lean_object* v___x_106_; size_t v___x_107_; size_t v___x_108_; 
v___x_106_ = lean_array_push(v_b_91_, v___y_104_);
v___x_107_ = ((size_t)1ULL);
v___x_108_ = lean_usize_add(v_i_90_, v___x_107_);
v_i_90_ = v___x_108_;
v_b_91_ = v___x_106_;
goto _start;
}
else
{
uint8_t v_tag_111_; 
lean_dec_ref(v_b_91_);
v_tag_111_ = 1;
struct lean_results_1 _res = {v___y_104_, v_tag_111_};
return _res;
}
}
else
{
uint8_t v_tag_112_; 
lean_dec_ref(v_b_91_);
v_tag_112_ = 1;
struct lean_results_1 _res = {v___y_100_, v_tag_112_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg___boxed(lean_object* v_as_113_, lean_object* v_sz_114_, lean_object* v_i_115_, lean_object* v_b_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
size_t v_sz_boxed_121_; size_t v_i_boxed_122_; lean_object* v_res_123_; 
v_sz_boxed_121_ = lean_unbox_usize(v_sz_114_);
lean_dec(v_sz_114_);
v_i_boxed_122_ = lean_unbox_usize(v_i_115_);
lean_dec(v_i_115_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg(v_as_113_, v_sz_boxed_121_, v_i_boxed_122_, v_b_116_, v___y_117_, v___y_118_, v___y_119_);
v_res_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_123_, 0, _res.v0);
}
lean_dec(v___y_119_);
lean_dec_ref(v___y_118_);
lean_dec_ref(v___y_117_);
lean_dec_ref(v_as_113_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductArgNames___lam__0(lean_object* v_xs_126_, lean_object* v_x_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
lean_object* v_argNames_135_; size_t v_sz_136_; size_t v___x_137_; 
v_argNames_135_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0));
v_sz_136_ = lean_array_size(v_xs_126_);
v___x_137_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg(v_xs_126_, v_sz_136_, v___x_137_, v_argNames_135_, v___y_130_, v___y_132_, v___y_133_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductArgNames___lam__0___boxed(lean_object* v_xs_140_, lean_object* v_x_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames___lam__0(v_xs_140_, v_x_141_, v___y_142_, v___y_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec_ref(v_x_141_);
lean_dec_ref(v_xs_140_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductArgNames(lean_object* v_indVal_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_){
_start:
{
lean_object* v_toConstantVal_159_; lean_object* v_type_160_; lean_object* v___f_161_; uint8_t v___x_162_; 
v_toConstantVal_159_ = lean_ctor_get(v_indVal_151_, 0);
lean_inc_ref(v_toConstantVal_159_);
lean_dec_ref(v_indVal_151_);
v_type_160_ = lean_ctor_get(v_toConstantVal_159_, 2);
lean_inc_ref(v_type_160_);
lean_dec_ref(v_toConstantVal_159_);
v___f_161_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductArgNames___closed__0));
v___x_162_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg(v_type_160_, v___f_161_, v___x_162_, v___x_162_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductArgNames___boxed(lean_object* v_indVal_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames(v_indVal_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec_ref(v_a_166_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0(lean_object* v_as_174_, size_t v_sz_175_, size_t v_i_176_, lean_object* v_b_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___redArg(v_as_174_, v_sz_175_, v_i_176_, v_b_177_, v___y_180_, v___y_182_, v___y_183_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0___boxed(lean_object* v_as_187_, lean_object* v_sz_188_, lean_object* v_i_189_, lean_object* v_b_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_){
_start:
{
size_t v_sz_boxed_198_; size_t v_i_boxed_199_; lean_object* v_res_200_; 
v_sz_boxed_198_ = lean_unbox_usize(v_sz_188_);
lean_dec(v_sz_188_);
v_i_boxed_199_ = lean_unbox_usize(v_i_189_);
lean_dec(v_i_189_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_mkInductArgNames_spec__0(v_as_187_, v_sz_boxed_198_, v_i_boxed_199_, v_b_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v___y_196_);
lean_dec_ref(v___y_195_);
lean_dec(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec_ref(v_as_187_);
return v_res_200_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1(size_t v_sz_201_, size_t v_i_202_, lean_object* v_bs_203_){
_start:
{
uint8_t v___x_204_; 
v___x_204_ = lean_usize_dec_lt(v_i_202_, v_sz_201_);
if (v___x_204_ == 0)
{
return v_bs_203_;
}
else
{
lean_object* v_v_205_; lean_object* v___x_206_; lean_object* v_bs_x27_207_; size_t v___x_208_; size_t v___x_209_; lean_object* v___x_210_; 
v_v_205_ = lean_array_uget(v_bs_203_, v_i_202_);
v___x_206_ = lean_unsigned_to_nat(0u);
v_bs_x27_207_ = lean_array_uset(v_bs_203_, v_i_202_, v___x_206_);
v___x_208_ = ((size_t)1ULL);
v___x_209_ = lean_usize_add(v_i_202_, v___x_208_);
v___x_210_ = lean_array_uset(v_bs_x27_207_, v_i_202_, v_v_205_);
v_i_202_ = v___x_209_;
v_bs_203_ = v___x_210_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1___boxed(lean_object* v_sz_212_, lean_object* v_i_213_, lean_object* v_bs_214_){
_start:
{
size_t v_sz_boxed_215_; size_t v_i_boxed_216_; lean_object* v_res_217_; 
v_sz_boxed_215_ = lean_unbox_usize(v_sz_212_);
lean_dec(v_sz_212_);
v_i_boxed_216_ = lean_unbox_usize(v_i_213_);
lean_dec(v_i_213_);
v_res_217_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1(v_sz_boxed_215_, v_i_boxed_216_, v_bs_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0(size_t v_sz_218_, size_t v_i_219_, lean_object* v_bs_220_){
_start:
{
uint8_t v___x_221_; 
v___x_221_ = lean_usize_dec_lt(v_i_219_, v_sz_218_);
if (v___x_221_ == 0)
{
return v_bs_220_;
}
else
{
lean_object* v_v_222_; lean_object* v___x_223_; lean_object* v_bs_x27_224_; lean_object* v___x_225_; size_t v___x_226_; size_t v___x_227_; lean_object* v___x_228_; 
v_v_222_ = lean_array_uget(v_bs_220_, v_i_219_);
v___x_223_ = lean_unsigned_to_nat(0u);
v_bs_x27_224_ = lean_array_uset(v_bs_220_, v_i_219_, v___x_223_);
v___x_225_ = l_Lean_mkIdent(v_v_222_);
v___x_226_ = ((size_t)1ULL);
v___x_227_ = lean_usize_add(v_i_219_, v___x_226_);
v___x_228_ = lean_array_uset(v_bs_x27_224_, v_i_219_, v___x_225_);
v_i_219_ = v___x_227_;
v_bs_220_ = v___x_228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0___boxed(lean_object* v_sz_230_, lean_object* v_i_231_, lean_object* v_bs_232_){
_start:
{
size_t v_sz_boxed_233_; size_t v_i_boxed_234_; lean_object* v_res_235_; 
v_sz_boxed_233_ = lean_unbox_usize(v_sz_230_);
lean_dec(v_sz_230_);
v_i_boxed_234_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
v_res_235_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0(v_sz_boxed_233_, v_i_boxed_234_, v_bs_232_);
return v_res_235_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10(void){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Array_mkArray0___redArg();
return v___x_255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductiveApp___redArg(lean_object* v_indVal_256_, lean_object* v_argNames_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_toConstantVal_260_; lean_object* v_name_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_287_; 
v_toConstantVal_260_ = lean_ctor_get(v_indVal_256_, 0);
lean_inc_ref(v_toConstantVal_260_);
lean_dec_ref(v_indVal_256_);
v_name_261_ = lean_ctor_get(v_toConstantVal_260_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v_toConstantVal_260_);
if (v_isSharedCheck_287_ == 0)
{
lean_object* v_unused_288_; lean_object* v_unused_289_; 
v_unused_288_ = lean_ctor_get(v_toConstantVal_260_, 2);
lean_dec(v_unused_288_);
v_unused_289_ = lean_ctor_get(v_toConstantVal_260_, 1);
lean_dec(v_unused_289_);
v___x_263_ = v_toConstantVal_260_;
v_isShared_264_ = v_isSharedCheck_287_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_name_261_);
lean_dec(v_toConstantVal_260_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_287_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v_ref_265_; size_t v_sz_266_; lean_object* v_f_267_; size_t v___x_268_; lean_object* v_args_269_; uint8_t v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; size_t v_sz_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_283_; 
v_ref_265_ = lean_ctor_get(v_a_258_, 2);
v_sz_266_ = lean_array_size(v_argNames_257_);
v_f_267_ = l_Lean_mkCIdent(v_name_261_);
v___x_268_ = ((size_t)0ULL);
v_args_269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__0(v_sz_266_, v___x_268_, v_argNames_257_);
v___x_270_ = 0;
v___x_271_ = l_Lean_SourceInfo_fromRef(v_ref_265_, v___x_270_);
v___x_272_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4));
v___x_273_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__6));
v___x_274_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__7));
lean_inc_n(v___x_271_, 3);
v___x_275_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_275_, 0, v___x_271_);
lean_ctor_set(v___x_275_, 1, v___x_274_);
v___x_276_ = l_Lean_Syntax_node2(v___x_271_, v___x_273_, v___x_275_, v_f_267_);
v___x_277_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_278_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v_sz_279_ = lean_array_size(v_args_269_);
v___x_280_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInductiveApp_spec__1(v_sz_279_, v___x_268_, v_args_269_);
v___x_281_ = l_Array_append___redArg(v___x_278_, v___x_280_);
lean_dec_ref(v___x_280_);
if (v_isShared_264_ == 0)
{
lean_ctor_set_tag(v___x_263_, 1);
lean_ctor_set(v___x_263_, 2, v___x_281_);
lean_ctor_set(v___x_263_, 1, v___x_277_);
lean_ctor_set(v___x_263_, 0, v___x_271_);
v___x_283_ = v___x_263_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v___x_277_);
lean_ctor_set(v_reuseFailAlloc_286_, 2, v___x_281_);
v___x_283_ = v_reuseFailAlloc_286_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v___x_284_; uint8_t v_tag_285_; 
v___x_284_ = l_Lean_Syntax_node2(v___x_271_, v___x_272_, v___x_276_, v___x_283_);
v_tag_285_ = 0;
struct lean_results_1 _res = {v___x_284_, v_tag_285_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductiveApp___redArg___boxed(lean_object* v_indVal_290_, lean_object* v_argNames_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp___redArg(v_indVal_290_, v_argNames_291_, v_a_292_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec_ref(v_a_292_);
return v_res_294_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInductiveApp(lean_object* v_indVal_295_, lean_object* v_argNames_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_){
_start:
{
return l_Lean_Elab_Deriving_mkInductiveApp___redArg(v_indVal_295_, v_argNames_296_, v_a_301_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInductiveApp___boxed(lean_object* v_indVal_306_, lean_object* v_argNames_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp(v_indVal_306_, v_argNames_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg(size_t v_sz_324_, size_t v_i_325_, lean_object* v_bs_326_, lean_object* v___y_327_){
_start:
{
uint8_t v___x_329_; 
v___x_329_ = lean_usize_dec_lt(v_i_325_, v_sz_324_);
if (v___x_329_ == 0)
{
uint8_t v_tag_330_; 
v_tag_330_ = 0;
struct lean_results_1 _res = {v_bs_326_, v_tag_330_};
return _res;
}
else
{
lean_object* v_ref_331_; lean_object* v_v_332_; lean_object* v___x_333_; lean_object* v_bs_x27_334_; uint8_t v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; size_t v___x_348_; size_t v___x_349_; lean_object* v___x_350_; 
v_ref_331_ = lean_ctor_get(v___y_327_, 2);
v_v_332_ = lean_array_uget(v_bs_326_, v_i_325_);
v___x_333_ = lean_unsigned_to_nat(0u);
v_bs_x27_334_ = lean_array_uset(v_bs_326_, v_i_325_, v___x_333_);
v___x_335_ = 0;
v___x_336_ = l_Lean_SourceInfo_fromRef(v_ref_331_, v___x_335_);
v___x_337_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__1));
v___x_338_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__2));
lean_inc_n(v___x_336_, 4);
v___x_339_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_336_);
lean_ctor_set(v___x_339_, 1, v___x_338_);
v___x_340_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_341_ = l_Lean_mkIdent(v_v_332_);
v___x_342_ = l_Lean_Syntax_node1(v___x_336_, v___x_340_, v___x_341_);
v___x_343_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_344_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_344_, 0, v___x_336_);
lean_ctor_set(v___x_344_, 1, v___x_340_);
lean_ctor_set(v___x_344_, 2, v___x_343_);
v___x_345_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___closed__3));
v___x_346_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_336_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
v___x_347_ = l_Lean_Syntax_node4(v___x_336_, v___x_337_, v___x_339_, v___x_342_, v___x_344_, v___x_346_);
v___x_348_ = ((size_t)1ULL);
v___x_349_ = lean_usize_add(v_i_325_, v___x_348_);
v___x_350_ = lean_array_uset(v_bs_x27_334_, v_i_325_, v___x_347_);
v_i_325_ = v___x_349_;
v_bs_326_ = v___x_350_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg___boxed(lean_object* v_sz_353_, lean_object* v_i_354_, lean_object* v_bs_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
size_t v_sz_boxed_358_; size_t v_i_boxed_359_; lean_object* v_res_360_; 
v_sz_boxed_358_ = lean_unbox_usize(v_sz_353_);
lean_dec(v_sz_353_);
v_i_boxed_359_ = lean_unbox_usize(v_i_354_);
lean_dec(v_i_354_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg(v_sz_boxed_358_, v_i_boxed_359_, v_bs_355_, v___y_356_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec_ref(v___y_356_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkImplicitBinders(lean_object* v_argNames_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
size_t v_sz_369_; size_t v___x_370_; 
v_sz_369_ = lean_array_size(v_argNames_361_);
v___x_370_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg(v_sz_369_, v___x_370_, v_argNames_361_, v_a_366_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkImplicitBinders___boxed(lean_object* v_argNames_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
lean_object* v_res_381_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkImplicitBinders(v_argNames_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_, v_a_379_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0(size_t v_sz_382_, size_t v_i_383_, lean_object* v_bs_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___redArg(v_sz_382_, v_i_383_, v_bs_384_, v___y_389_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0___boxed(lean_object* v_sz_394_, lean_object* v_i_395_, lean_object* v_bs_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
size_t v_sz_boxed_404_; size_t v_i_boxed_405_; lean_object* v_res_406_; 
v_sz_boxed_404_ = lean_unbox_usize(v_sz_394_);
lean_dec(v_sz_394_);
v_i_boxed_405_ = lean_unbox_usize(v_i_395_);
lean_dec(v_i_395_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkImplicitBinders_spec__0(v_sz_boxed_404_, v_i_boxed_405_, v_bs_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg(lean_object* v_type_407_, lean_object* v_maxFVars_x3f_408_, lean_object* v_k_409_, uint8_t v_cleanupAnnotations_410_, uint8_t v_whnfType_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_){
_start:
{
lean_object* v___f_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
lean_inc(v___y_413_);
lean_inc_ref(v___y_412_);
v___f_419_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Elab_Deriving_mkInductArgNames_spec__1___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_419_, 0, v_k_409_);
lean_closure_set(v___f_419_, 1, v___y_412_);
lean_closure_set(v___f_419_, 2, v___y_413_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_407_, v_maxFVars_x3f_408_, v___f_419_, v_cleanupAnnotations_410_, v_whnfType_411_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
struct lean_results_1 _res = {v___y_420_, v___y_421_};
return _res;
}
else
{
uint8_t v_tag_422_; 
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_422_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg___boxed(lean_object* v_type_423_, lean_object* v_maxFVars_x3f_424_, lean_object* v_k_425_, lean_object* v_cleanupAnnotations_426_, lean_object* v_whnfType_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_435_; uint8_t v_whnfType_boxed_436_; lean_object* v_res_437_; 
v_cleanupAnnotations_boxed_435_ = lean_unbox(v_cleanupAnnotations_426_);
v_whnfType_boxed_436_ = lean_unbox(v_whnfType_427_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg(v_type_423_, v_maxFVars_x3f_424_, v_k_425_, v_cleanupAnnotations_boxed_435_, v_whnfType_boxed_436_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_);
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
lean_dec(v___y_433_);
lean_dec_ref(v___y_432_);
lean_dec(v___y_431_);
lean_dec_ref(v___y_430_);
lean_dec(v___y_429_);
lean_dec_ref(v___y_428_);
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1(lean_object* v_00_u03b1_438_, lean_object* v_type_439_, lean_object* v_maxFVars_x3f_440_, lean_object* v_k_441_, uint8_t v_cleanupAnnotations_442_, uint8_t v_whnfType_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg(v_type_439_, v_maxFVars_x3f_440_, v_k_441_, v_cleanupAnnotations_442_, v_whnfType_443_, v___y_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___boxed(lean_object* v_00_u03b1_453_, lean_object* v_type_454_, lean_object* v_maxFVars_x3f_455_, lean_object* v_k_456_, lean_object* v_cleanupAnnotations_457_, lean_object* v_whnfType_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_466_; uint8_t v_whnfType_boxed_467_; lean_object* v_res_468_; 
v_cleanupAnnotations_boxed_466_ = lean_unbox(v_cleanupAnnotations_457_);
v_whnfType_boxed_467_ = lean_unbox(v_whnfType_458_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1(v_00_u03b1_453_, v_type_454_, v_maxFVars_x3f_455_, v_k_456_, v_cleanupAnnotations_boxed_466_, v_whnfType_boxed_467_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
v_res_468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_468_, 0, _res.v0);
}
lean_dec(v___y_464_);
lean_dec_ref(v___y_463_);
lean_dec(v___y_462_);
lean_dec_ref(v___y_461_);
lean_dec(v___y_460_);
lean_dec_ref(v___y_459_);
return v_res_468_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg(lean_object* v_upperBound_477_, lean_object* v_xs_478_, lean_object* v_className_479_, lean_object* v_argNames_480_, lean_object* v_a_481_, lean_object* v_b_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v_snd_489_; lean_object* v_a_495_; uint8_t v___x_500_; 
v___x_500_ = lean_nat_dec_lt(v_a_481_, v_upperBound_477_);
if (v___x_500_ == 0)
{
uint8_t v_tag_501_; 
lean_dec(v_a_481_);
lean_dec(v_className_479_);
v_tag_501_ = 0;
struct lean_results_1 _res = {v_b_482_, v_tag_501_};
return _res;
}
else
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
v___x_502_ = lean_box(0);
v___x_503_ = lean_array_fget_borrowed(v_xs_478_, v_a_481_);
v___x_504_ = lean_unsigned_to_nat(1u);
v___x_505_ = lean_mk_empty_array_with_capacity(v___x_504_);
lean_inc(v___x_503_);
v___x_506_ = lean_array_push(v___x_505_, v___x_503_);
lean_inc(v_className_479_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v_className_479_, v___x_506_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
lean_object* v___y_509_; uint8_t v___y_510_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeCorrect(v___y_507_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v___y_509_ = _res.v0;
v___y_510_ = _res.v1;
}
if (v___y_510_ == 0)
{
uint8_t v___x_511_; 
v___x_511_ = lean_unbox(v___y_509_);
lean_dec(v___y_509_);
if (v___x_511_ == 0)
{
v_snd_489_ = v_b_482_;
goto v___jp_488_;
}
else
{
lean_object* v_ref_512_; lean_object* v___x_513_; uint8_t v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v_ref_512_ = lean_ctor_get(v___y_485_, 2);
v___x_513_ = lean_array_get_borrowed(v___x_502_, v_argNames_480_, v_a_481_);
v___x_514_ = 0;
v___x_515_ = l_Lean_SourceInfo_fromRef(v_ref_512_, v___x_514_);
v___x_516_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__1));
v___x_517_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__2));
lean_inc_n(v___x_515_, 5);
v___x_518_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_518_, 0, v___x_515_);
lean_ctor_set(v___x_518_, 1, v___x_517_);
v___x_519_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_520_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_521_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_521_, 0, v___x_515_);
lean_ctor_set(v___x_521_, 1, v___x_519_);
lean_ctor_set(v___x_521_, 2, v___x_520_);
v___x_522_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4));
lean_inc(v_className_479_);
v___x_523_ = l_Lean_mkCIdent(v_className_479_);
lean_inc(v___x_513_);
v___x_524_ = l_Lean_mkIdent(v___x_513_);
v___x_525_ = l_Lean_Syntax_node1(v___x_515_, v___x_519_, v___x_524_);
v___x_526_ = l_Lean_Syntax_node2(v___x_515_, v___x_522_, v___x_523_, v___x_525_);
v___x_527_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__3));
v___x_528_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_515_);
lean_ctor_set(v___x_528_, 1, v___x_527_);
v___x_529_ = l_Lean_Syntax_node4(v___x_515_, v___x_516_, v___x_518_, v___x_521_, v___x_526_, v___x_528_);
v___x_530_ = lean_array_push(v_b_482_, v___x_529_);
v_snd_489_ = v___x_530_;
goto v___jp_488_;
}
}
else
{
v_a_495_ = v___y_509_;
goto v___jp_494_;
}
}
else
{
v_a_495_ = v___y_507_;
goto v___jp_494_;
}
}
v___jp_488_:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = lean_unsigned_to_nat(1u);
v___x_491_ = lean_nat_add(v_a_481_, v___x_490_);
lean_dec(v_a_481_);
v_a_481_ = v___x_491_;
v_b_482_ = v_snd_489_;
goto _start;
}
v___jp_494_:
{
uint8_t v___x_496_; 
v___x_496_ = l_Lean_Exception_isInterrupt(v_a_495_);
if (v___x_496_ == 0)
{
uint8_t v___x_497_; 
lean_inc_ref(v_a_495_);
v___x_497_ = l_Lean_Exception_isRuntime(v_a_495_);
if (v___x_497_ == 0)
{
lean_dec_ref(v_a_495_);
v_snd_489_ = v_b_482_;
goto v___jp_488_;
}
else
{
uint8_t v_tag_498_; 
lean_dec_ref(v_b_482_);
lean_dec(v_a_481_);
lean_dec(v_className_479_);
v_tag_498_ = 1;
struct lean_results_1 _res = {v_a_495_, v_tag_498_};
return _res;
}
}
else
{
uint8_t v_tag_499_; 
lean_dec_ref(v_b_482_);
lean_dec(v_a_481_);
lean_dec(v_className_479_);
v_tag_499_ = 1;
struct lean_results_1 _res = {v_a_495_, v_tag_499_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___boxed(lean_object* v_upperBound_531_, lean_object* v_xs_532_, lean_object* v_className_533_, lean_object* v_argNames_534_, lean_object* v_a_535_, lean_object* v_b_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
lean_object* v_res_542_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg(v_upperBound_531_, v_xs_532_, v_className_533_, v_argNames_534_, v_a_535_, v_b_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_);
v_res_542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_542_, 0, _res.v0);
}
lean_dec(v___y_540_);
lean_dec_ref(v___y_539_);
lean_dec(v___y_538_);
lean_dec_ref(v___y_537_);
lean_dec_ref(v_argNames_534_);
lean_dec_ref(v_xs_532_);
lean_dec(v_upperBound_531_);
return v_res_542_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0(lean_object* v_className_545_, lean_object* v_argNames_546_, lean_object* v_xs_547_, lean_object* v_x_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v_binders_558_; 
v___x_556_ = lean_array_get_size(v_xs_547_);
v___x_557_ = lean_unsigned_to_nat(0u);
v_binders_558_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0));
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg(v___x_556_, v_xs_547_, v_className_545_, v_argNames_546_, v___x_557_, v_binders_558_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___boxed(lean_object* v_className_561_, lean_object* v_argNames_562_, lean_object* v_xs_563_, lean_object* v_x_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
lean_object* v_res_572_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0(v_className_561_, v_argNames_562_, v_xs_563_, v_x_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v_res_572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_572_, 0, _res.v0);
}
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
lean_dec(v___y_566_);
lean_dec_ref(v___y_565_);
lean_dec_ref(v_x_564_);
lean_dec_ref(v_xs_563_);
lean_dec_ref(v_argNames_562_);
return v_res_572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstImplicitBinders(lean_object* v_className_573_, lean_object* v_indVal_574_, lean_object* v_argNames_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_, lean_object* v_a_581_){
_start:
{
lean_object* v_toConstantVal_583_; lean_object* v_numParams_584_; lean_object* v_type_585_; lean_object* v___f_586_; lean_object* v___x_587_; uint8_t v___x_588_; 
v_toConstantVal_583_ = lean_ctor_get(v_indVal_574_, 0);
lean_inc_ref(v_toConstantVal_583_);
v_numParams_584_ = lean_ctor_get(v_indVal_574_, 1);
lean_inc(v_numParams_584_);
lean_dec_ref(v_indVal_574_);
v_type_585_ = lean_ctor_get(v_toConstantVal_583_, 2);
lean_inc_ref(v_type_585_);
lean_dec_ref(v_toConstantVal_583_);
v___f_586_ = lean_alloc_closure((void*)(l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___boxed), 11, 2);
lean_closure_set(v___f_586_, 0, v_className_573_);
lean_closure_set(v___f_586_, 1, v_argNames_575_);
v___x_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_587_, 0, v_numParams_584_);
v___x_588_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__1___redArg(v_type_585_, v___x_587_, v___f_586_, v___x_588_, v___x_588_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_, v_a_581_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstImplicitBinders___boxed(lean_object* v_className_591_, lean_object* v_indVal_592_, lean_object* v_argNames_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v_res_601_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstImplicitBinders(v_className_591_, v_indVal_592_, v_argNames_593_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_, v_a_599_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v_a_599_);
lean_dec_ref(v_a_598_);
lean_dec(v_a_597_);
lean_dec_ref(v_a_596_);
lean_dec(v_a_595_);
lean_dec_ref(v_a_594_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0(lean_object* v_upperBound_602_, lean_object* v_xs_603_, lean_object* v_className_604_, lean_object* v_argNames_605_, lean_object* v_inst_606_, lean_object* v_R_607_, lean_object* v_a_608_, lean_object* v_b_609_, lean_object* v_c_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg(v_upperBound_602_, v_xs_603_, v_className_604_, v_argNames_605_, v_a_608_, v_b_609_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___boxed(lean_object* v_upperBound_620_, lean_object* v_xs_621_, lean_object* v_className_622_, lean_object* v_argNames_623_, lean_object* v_inst_624_, lean_object* v_R_625_, lean_object* v_a_626_, lean_object* v_b_627_, lean_object* v_c_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0(v_upperBound_620_, v_xs_621_, v_className_622_, v_argNames_623_, v_inst_624_, v_R_625_, v_a_626_, v_b_627_, v_c_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec_ref(v_argNames_623_);
lean_dec_ref(v_xs_621_);
lean_dec(v_upperBound_620_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4(uint8_t v___x_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
if (!lean_is_scalar(v_a_660_))
{
lean_object* v_head_663_; lean_object* v_tail_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_693_; 
v_head_663_ = lean_ctor_get(v_a_660_, 0);
v_tail_664_ = lean_ctor_get(v_a_660_, 1);
v_isSharedCheck_693_ = !lean_is_exclusive(v_a_660_);
if (v_isSharedCheck_693_ == 0)
{
v___x_666_ = v_a_660_;
v_isShared_667_ = v_isSharedCheck_693_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_tail_664_);
lean_inc(v_head_663_);
lean_dec(v_a_660_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_693_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
uint8_t v___y_669_; lean_object* v___x_675_; uint8_t v___x_676_; 
v___x_675_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1));
lean_inc(v_head_663_);
v___x_676_ = l_Lean_Syntax_isOfKind(v_head_663_, v___x_675_);
if (v___x_676_ == 0)
{
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; uint8_t v___x_680_; 
v___x_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = l_Lean_Syntax_getArg(v_head_663_, v___x_677_);
v___x_679_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3));
lean_inc(v___x_678_);
v___x_680_ = l_Lean_Syntax_isOfKind(v___x_678_, v___x_679_);
if (v___x_680_ == 0)
{
lean_dec(v___x_678_);
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_object* v___x_681_; uint8_t v___x_682_; 
v___x_681_ = l_Lean_Syntax_getArg(v___x_678_, v___x_677_);
lean_dec(v___x_678_);
v___x_682_ = l_Lean_Syntax_matchesNull(v___x_681_, v___x_677_);
if (v___x_682_ == 0)
{
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v___x_686_; 
v___x_683_ = lean_unsigned_to_nat(1u);
v___x_684_ = l_Lean_Syntax_getArg(v_head_663_, v___x_683_);
v___x_685_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6));
lean_inc(v___x_684_);
v___x_686_ = l_Lean_Syntax_isOfKind(v___x_684_, v___x_685_);
if (v___x_686_ == 0)
{
lean_dec(v___x_684_);
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_687_ = l_Lean_Syntax_getArg(v___x_684_, v___x_677_);
v___x_688_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__8));
v___x_689_ = l_Lean_Syntax_matchesIdent(v___x_687_, v___x_688_);
lean_dec(v___x_687_);
if (v___x_689_ == 0)
{
lean_dec(v___x_684_);
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_object* v___x_690_; uint8_t v___x_691_; 
v___x_690_ = l_Lean_Syntax_getArg(v___x_684_, v___x_683_);
lean_dec(v___x_684_);
v___x_691_ = l_Lean_Syntax_matchesNull(v___x_690_, v___x_677_);
if (v___x_691_ == 0)
{
v___y_669_ = v___x_659_;
goto v___jp_668_;
}
else
{
lean_del_object(v___x_666_);
lean_dec(v_head_663_);
v_a_660_ = v_tail_664_;
goto _start;
}
}
}
}
}
}
v___jp_668_:
{
if (v___y_669_ == 0)
{
lean_del_object(v___x_666_);
lean_dec(v_head_663_);
v_a_660_ = v_tail_664_;
goto _start;
}
else
{
lean_object* v___x_672_; 
if (v_isShared_667_ == 0)
{
lean_ctor_set(v___x_666_, 1, v_a_661_);
v___x_672_ = v___x_666_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_head_663_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_a_661_);
v___x_672_ = v_reuseFailAlloc_674_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
v_a_660_ = v_tail_664_;
v_a_661_ = v___x_672_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_662_; 
v___x_662_ = l_List_reverse___redArg(v_a_661_);
return v___x_662_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___boxed(lean_object* v___x_694_, lean_object* v_a_695_, lean_object* v_a_696_){
_start:
{
uint8_t v___x_3221__boxed_697_; lean_object* v_res_698_; 
v___x_3221__boxed_697_ = lean_unbox(v___x_694_);
v_res_698_ = l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4(v___x_3221__boxed_697_, v_a_695_, v_a_696_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0(uint8_t v___x_699_, lean_object* v_sc_700_){
_start:
{
lean_object* v_header_701_; lean_object* v_opts_702_; lean_object* v_currNamespace_703_; lean_object* v_openDecls_704_; lean_object* v_levelNames_705_; lean_object* v_varDecls_706_; lean_object* v_varUIds_707_; lean_object* v_includedVars_708_; lean_object* v_omittedVars_709_; uint8_t v_isNoncomputable_710_; uint8_t v_isPublic_711_; uint8_t v_isMeta_712_; lean_object* v_attrs_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_722_; 
v_header_701_ = lean_ctor_get(v_sc_700_, 0);
v_opts_702_ = lean_ctor_get(v_sc_700_, 1);
v_currNamespace_703_ = lean_ctor_get(v_sc_700_, 2);
v_openDecls_704_ = lean_ctor_get(v_sc_700_, 3);
v_levelNames_705_ = lean_ctor_get(v_sc_700_, 4);
v_varDecls_706_ = lean_ctor_get(v_sc_700_, 5);
v_varUIds_707_ = lean_ctor_get(v_sc_700_, 6);
v_includedVars_708_ = lean_ctor_get(v_sc_700_, 7);
v_omittedVars_709_ = lean_ctor_get(v_sc_700_, 8);
v_isNoncomputable_710_ = lean_ctor_get_uint8(v_sc_700_, sizeof(void*)*10);
v_isPublic_711_ = lean_ctor_get_uint8(v_sc_700_, sizeof(void*)*10 + 1);
v_isMeta_712_ = lean_ctor_get_uint8(v_sc_700_, sizeof(void*)*10 + 2);
v_attrs_713_ = lean_ctor_get(v_sc_700_, 9);
v_isSharedCheck_722_ = !lean_is_exclusive(v_sc_700_);
if (v_isSharedCheck_722_ == 0)
{
v___x_715_ = v_sc_700_;
v_isShared_716_ = v_isSharedCheck_722_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_attrs_713_);
lean_inc(v_omittedVars_709_);
lean_inc(v_includedVars_708_);
lean_inc(v_varUIds_707_);
lean_inc(v_varDecls_706_);
lean_inc(v_levelNames_705_);
lean_inc(v_openDecls_704_);
lean_inc(v_currNamespace_703_);
lean_inc(v_opts_702_);
lean_inc(v_header_701_);
lean_dec(v_sc_700_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_722_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_717_ = lean_box(0);
v___x_718_ = l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4(v___x_699_, v_attrs_713_, v___x_717_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 9, v___x_718_);
v___x_720_ = v___x_715_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(0, 10, 3);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_header_701_);
lean_ctor_set(v_reuseFailAlloc_721_, 1, v_opts_702_);
lean_ctor_set(v_reuseFailAlloc_721_, 2, v_currNamespace_703_);
lean_ctor_set(v_reuseFailAlloc_721_, 3, v_openDecls_704_);
lean_ctor_set(v_reuseFailAlloc_721_, 4, v_levelNames_705_);
lean_ctor_set(v_reuseFailAlloc_721_, 5, v_varDecls_706_);
lean_ctor_set(v_reuseFailAlloc_721_, 6, v_varUIds_707_);
lean_ctor_set(v_reuseFailAlloc_721_, 7, v_includedVars_708_);
lean_ctor_set(v_reuseFailAlloc_721_, 8, v_omittedVars_709_);
lean_ctor_set(v_reuseFailAlloc_721_, 9, v___x_718_);
lean_ctor_set_uint8(v_reuseFailAlloc_721_, sizeof(void*)*10, v_isNoncomputable_710_);
lean_ctor_set_uint8(v_reuseFailAlloc_721_, sizeof(void*)*10 + 1, v_isPublic_711_);
lean_ctor_set_uint8(v_reuseFailAlloc_721_, sizeof(void*)*10 + 2, v_isMeta_712_);
v___x_720_ = v_reuseFailAlloc_721_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
return v___x_720_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0___boxed(lean_object* v___x_723_, lean_object* v_sc_724_){
_start:
{
uint8_t v___x_3316__boxed_725_; lean_object* v_res_726_; 
v___x_3316__boxed_725_ = lean_unbox(v___x_723_);
v_res_726_ = l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0(v___x_3316__boxed_725_, v_sc_724_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9(lean_object* v_x_734_, lean_object* v_x_735_){
_start:
{
if (!lean_is_scalar(v_x_735_))
{
lean_object* v_head_736_; lean_object* v_tail_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_759_; 
v_head_736_ = lean_ctor_get(v_x_735_, 0);
v_tail_737_ = lean_ctor_get(v_x_735_, 1);
v_isSharedCheck_759_ = !lean_is_exclusive(v_x_735_);
if (v_isSharedCheck_759_ == 0)
{
v___x_739_ = v_x_735_;
v_isShared_740_ = v_isSharedCheck_759_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_tail_737_);
lean_inc(v_head_736_);
lean_dec(v_x_735_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_759_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
lean_object* v_before_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_757_; 
v_before_741_ = lean_ctor_get(v_head_736_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v_head_736_);
if (v_isSharedCheck_757_ == 0)
{
lean_object* v_unused_758_; 
v_unused_758_ = lean_ctor_get(v_head_736_, 1);
lean_dec(v_unused_758_);
v___x_743_ = v_head_736_;
v_isShared_744_ = v_isSharedCheck_757_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_before_741_);
lean_dec(v_head_736_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_757_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_745_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0));
if (v_isShared_744_ == 0)
{
lean_ctor_set_tag(v___x_743_, 8);
lean_ctor_set(v___x_743_, 1, v___x_745_);
lean_ctor_set(v___x_743_, 0, v_x_734_);
v___x_747_ = v___x_743_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_x_734_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_745_);
v___x_747_ = v_reuseFailAlloc_756_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v___x_748_; lean_object* v___x_750_; 
v___x_748_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__3));
if (v_isShared_740_ == 0)
{
lean_ctor_set_tag(v___x_739_, 8);
lean_ctor_set(v___x_739_, 1, v___x_748_);
lean_ctor_set(v___x_739_, 0, v___x_747_);
v___x_750_ = v___x_739_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_755_; 
v_reuseFailAlloc_755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_755_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_755_, 1, v___x_748_);
v___x_750_ = v_reuseFailAlloc_755_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_751_ = l_Lean_MessageData_ofSyntax(v_before_741_);
v___x_752_ = l_Lean_indentD(v___x_751_);
v___x_753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_750_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
v_x_734_ = v___x_753_;
v_x_735_ = v_tail_737_;
goto _start;
}
}
}
}
}
else
{
return v_x_734_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8(lean_object* v_opts_760_, lean_object* v_opt_761_){
_start:
{
lean_object* v_name_762_; lean_object* v_defValue_763_; lean_object* v_map_764_; lean_object* v___x_765_; 
v_name_762_ = lean_ctor_get(v_opt_761_, 0);
v_defValue_763_ = lean_ctor_get(v_opt_761_, 1);
v_map_764_ = lean_ctor_get(v_opts_760_, 0);
v___x_765_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_764_, v_name_762_);
if (!lean_is_scalar(v___x_765_))
{
lean_object* v_val_767_; 
v_val_767_ = lean_ctor_get(v___x_765_, 0);
lean_inc(v_val_767_);
lean_dec_ref_known(v___x_765_, 1);
if (lean_obj_tag(v_val_767_) == 1)
{
uint8_t v_v_768_; 
v_v_768_ = lean_ctor_get_uint8(v_val_767_, 0);
lean_dec_ref_known(v_val_767_, 0);
return v_v_768_;
}
else
{
uint8_t v___x_769_; 
lean_dec(v_val_767_);
v___x_769_ = lean_unbox(v_defValue_763_);
return v___x_769_;
}
}
else
{
uint8_t v___x_766_; 
v___x_766_ = lean_unbox(v_defValue_763_);
return v___x_766_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8___boxed(lean_object* v_opts_770_, lean_object* v_opt_771_){
_start:
{
uint8_t v_res_772_; lean_object* v_r_773_; 
v_res_772_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8(v_opts_770_, v_opt_771_);
lean_dec_ref(v_opt_771_);
lean_dec_ref(v_opts_770_);
v_r_773_ = lean_box(v_res_772_);
return v_r_773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg(lean_object* v_msgData_779_, lean_object* v_macroStack_780_, lean_object* v___y_781_){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v_scopes_785_; lean_object* v___x_786_; lean_object* v_opts_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_783_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_784_ = lean_st_ref_get(v___y_781_);
v_scopes_785_ = lean_ctor_get(v___x_784_, 2);
lean_inc(v_scopes_785_);
lean_dec(v___x_784_);
v___x_786_ = l_List_head_x21___redArg(v___x_783_, v_scopes_785_);
lean_dec(v_scopes_785_);
v_opts_787_ = lean_ctor_get(v___x_786_, 1);
lean_inc_ref(v_opts_787_);
lean_dec(v___x_786_);
v___x_788_ = l_Lean_Elab_pp_macroStack;
v___x_789_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8(v_opts_787_, v___x_788_);
lean_dec_ref(v_opts_787_);
if (v___x_789_ == 0)
{
uint8_t v_tag_790_; 
lean_dec(v_macroStack_780_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v_msgData_779_, v_tag_790_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_780_))
{
lean_object* v_head_792_; lean_object* v_after_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_808_; 
v_head_792_ = lean_ctor_get(v_macroStack_780_, 0);
lean_inc(v_head_792_);
v_after_793_ = lean_ctor_get(v_head_792_, 1);
v_isSharedCheck_808_ = !lean_is_exclusive(v_head_792_);
if (v_isSharedCheck_808_ == 0)
{
lean_object* v_unused_809_; 
v_unused_809_ = lean_ctor_get(v_head_792_, 0);
lean_dec(v_unused_809_);
v___x_795_ = v_head_792_;
v_isShared_796_ = v_isSharedCheck_808_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_after_793_);
lean_dec(v_head_792_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_808_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; lean_object* v___x_799_; 
v___x_797_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0));
if (v_isShared_796_ == 0)
{
lean_ctor_set_tag(v___x_795_, 8);
lean_ctor_set(v___x_795_, 1, v___x_797_);
lean_ctor_set(v___x_795_, 0, v_msgData_779_);
v___x_799_ = v___x_795_;
goto v_reusejp_798_;
}
else
{
lean_object* v_reuseFailAlloc_807_; 
v_reuseFailAlloc_807_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_807_, 0, v_msgData_779_);
lean_ctor_set(v_reuseFailAlloc_807_, 1, v___x_797_);
v___x_799_ = v_reuseFailAlloc_807_;
goto v_reusejp_798_;
}
v_reusejp_798_:
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v_msgData_804_; lean_object* v___x_805_; uint8_t v_tag_806_; 
v___x_800_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__2));
v___x_801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_799_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
v___x_802_ = l_Lean_MessageData_ofSyntax(v_after_793_);
v___x_803_ = l_Lean_indentD(v___x_802_);
v_msgData_804_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_804_, 0, v___x_801_);
lean_ctor_set(v_msgData_804_, 1, v___x_803_);
v___x_805_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9(v_msgData_804_, v_macroStack_780_);
v_tag_806_ = 0;
struct lean_results_1 _res = {v___x_805_, v_tag_806_};
return _res;
}
}
}
else
{
uint8_t v_tag_791_; 
v_tag_791_ = 0;
struct lean_results_1 _res = {v_msgData_779_, v_tag_791_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___boxed(lean_object* v_msgData_810_, lean_object* v_macroStack_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v_res_814_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg(v_msgData_810_, v_macroStack_811_, v___y_812_);
v_res_814_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_814_, 0, _res.v0);
}
lean_dec(v___y_812_);
return v_res_814_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_815_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__0);
v___x_817_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_817_, 0, v___x_816_);
return v___x_817_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_818_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1);
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_820_, 0, v___x_819_);
lean_ctor_set(v___x_820_, 1, v___x_819_);
lean_ctor_set(v___x_820_, 2, v___x_819_);
lean_ctor_set(v___x_820_, 3, v___x_819_);
lean_ctor_set(v___x_820_, 4, v___x_818_);
lean_ctor_set(v___x_820_, 5, v___x_818_);
lean_ctor_set(v___x_820_, 6, v___x_818_);
lean_ctor_set(v___x_820_, 7, v___x_818_);
lean_ctor_set(v___x_820_, 8, v___x_818_);
lean_ctor_set(v___x_820_, 9, v___x_818_);
lean_ctor_set(v___x_820_, 10, v___x_818_);
return v___x_820_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_821_ = lean_unsigned_to_nat(32u);
v___x_822_ = lean_mk_empty_array_with_capacity(v___x_821_);
v___x_823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
return v___x_823_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_824_ = ((size_t)5ULL);
v___x_825_ = lean_unsigned_to_nat(0u);
v___x_826_ = lean_unsigned_to_nat(32u);
v___x_827_ = lean_mk_empty_array_with_capacity(v___x_826_);
v___x_828_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__3);
v___x_829_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v___x_827_);
lean_ctor_set(v___x_829_, 2, v___x_825_);
lean_ctor_set(v___x_829_, 3, v___x_825_);
lean_ctor_set_usize(v___x_829_, 4, v___x_824_);
return v___x_829_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_830_ = lean_box(1);
v___x_831_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__4);
v___x_832_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__1);
v___x_833_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___x_831_);
lean_ctor_set(v___x_833_, 2, v___x_830_);
return v___x_833_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg(lean_object* v_msgData_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___x_837_; lean_object* v_env_838_; uint8_t v___x_839_; lean_object* v_env_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v_scopes_843_; lean_object* v___x_844_; lean_object* v_opts_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; uint8_t v_tag_850_; 
v___x_837_ = lean_st_ref_get(v___y_835_);
v_env_838_ = lean_ctor_get(v___x_837_, 0);
lean_inc_ref(v_env_838_);
lean_dec(v___x_837_);
v___x_839_ = 0;
v_env_840_ = l_Lean_Environment_setRecordingDeps(v_env_838_, v___x_839_);
v___x_841_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_842_ = lean_st_ref_get(v___y_835_);
v_scopes_843_ = lean_ctor_get(v___x_842_, 2);
lean_inc(v_scopes_843_);
lean_dec(v___x_842_);
v___x_844_ = l_List_head_x21___redArg(v___x_841_, v_scopes_843_);
lean_dec(v_scopes_843_);
v_opts_845_ = lean_ctor_get(v___x_844_, 1);
lean_inc_ref(v_opts_845_);
lean_dec(v___x_844_);
v___x_846_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2);
v___x_847_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5);
v___x_848_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_848_, 0, v_env_840_);
lean_ctor_set(v___x_848_, 1, v___x_846_);
lean_ctor_set(v___x_848_, 2, v___x_847_);
lean_ctor_set(v___x_848_, 3, v_opts_845_);
v___x_849_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
lean_ctor_set(v___x_849_, 1, v_msgData_834_);
v_tag_850_ = 0;
struct lean_results_1 _res = {v___x_849_, v_tag_850_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___boxed(lean_object* v_msgData_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg(v_msgData_851_, v___y_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
lean_dec(v___y_852_);
return v_res_854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(lean_object* v_msg_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
lean_object* v___y_859_; uint8_t v___y_860_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_856_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v_macroStack_861_; lean_object* v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; lean_object* v___y_865_; uint8_t v___y_866_; lean_object* v___x_867_; uint8_t v_tag_868_; 
v_macroStack_861_ = lean_ctor_get(v___y_856_, 4);
v___x_862_ = l_Lean_Elab_getBetterRef(v___y_859_, v_macroStack_861_);
lean_dec(v___y_859_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg(v_msg_855_, v___y_857_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
lean_inc(v_macroStack_861_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg(v___y_863_, v_macroStack_861_, v___y_857_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
v___x_867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_867_, 0, v___x_862_);
lean_ctor_set(v___x_867_, 1, v___y_865_);
v_tag_868_ = 1;
struct lean_results_1 _res = {v___x_867_, v_tag_868_};
return _res;
}
else
{
uint8_t v_tag_869_; 
lean_dec_ref(v_msg_855_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg___boxed(lean_object* v_msg_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
lean_object* v_res_874_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(v_msg_870_, v___y_871_, v___y_872_);
v_res_874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_874_, 0, _res.v0);
}
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
return v_res_874_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1(void){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; 
v___x_876_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__0));
v___x_877_ = l_Lean_stringToMessageData(v___x_876_);
return v___x_877_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3(void){
_start:
{
lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_879_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__2));
v___x_880_ = l_Lean_stringToMessageData(v___x_879_);
return v___x_880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1(lean_object* v_constName_881_, lean_object* v___y_882_, lean_object* v___y_883_){
_start:
{
lean_object* v___x_885_; lean_object* v_env_886_; lean_object* v___x_887_; 
v___x_885_ = lean_st_ref_get(v___y_883_);
v_env_886_ = lean_ctor_get(v___x_885_, 0);
lean_inc_ref(v_env_886_);
lean_dec(v___x_885_);
v___x_887_ = l_Lean_isInductiveCore_x3f(v_env_886_, v_constName_881_);
lean_dec_ref(v_env_886_);
if (!lean_is_scalar(v___x_887_))
{
lean_object* v_val_896_; uint8_t v_tag_897_; 
lean_dec(v_constName_881_);
v_val_896_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_val_896_);
lean_dec_ref_known(v___x_887_, 1);
v_tag_897_ = 0;
struct lean_results_1 _res = {v_val_896_, v_tag_897_};
return _res;
}
else
{
lean_object* v___x_888_; uint8_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_888_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1);
v___x_889_ = 0;
v___x_890_ = l_Lean_MessageData_ofConstName(v_constName_881_, v___x_889_);
v___x_891_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_891_, 0, v___x_888_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v___x_892_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3);
v___x_893_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_893_, 0, v___x_891_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
return l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(v___x_893_, v___y_882_, v___y_883_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___boxed(lean_object* v_constName_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_res_902_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1(v_constName_898_, v___y_899_, v___y_900_);
v_res_902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_902_, 0, _res.v0);
}
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
return v_res_902_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg(lean_object* v_as_x27_903_, lean_object* v_b_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
if (!lean_is_scalar(v_as_x27_903_))
{
lean_object* v_head_909_; lean_object* v_tail_910_; lean_object* v___y_911_; uint8_t v___y_912_; 
v_head_909_ = lean_ctor_get(v_as_x27_903_, 0);
v_tail_910_ = lean_ctor_get(v_as_x27_903_, 1);
lean_inc(v_head_909_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1(v_head_909_, v___y_905_, v___y_906_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_object* v___x_913_; 
v___x_913_ = lean_array_push(v_b_904_, v___y_911_);
v_as_x27_903_ = v_tail_910_;
v_b_904_ = v___x_913_;
goto _start;
}
else
{
uint8_t v_tag_916_; 
lean_dec_ref(v_b_904_);
v_tag_916_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_916_};
return _res;
}
}
else
{
uint8_t v_tag_908_; 
v_tag_908_ = 0;
struct lean_results_1 _res = {v_b_904_, v_tag_908_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg___boxed(lean_object* v_as_x27_917_, lean_object* v_b_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v_res_922_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg(v_as_x27_917_, v_b_918_, v___y_919_, v___y_920_);
v_res_922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_922_, 0, _res.v0);
}
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec(v_as_x27_917_);
return v_res_922_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5(lean_object* v___y_923_, lean_object* v_x_924_){
_start:
{
if (!lean_is_scalar(v_x_924_))
{
lean_object* v_head_926_; lean_object* v_tail_927_; lean_object* v___x_928_; uint8_t v___x_929_; 
v_head_926_ = lean_ctor_get(v_x_924_, 0);
lean_inc_n(v_head_926_, 2);
v_tail_927_ = lean_ctor_get(v_x_924_, 1);
lean_inc(v_tail_927_);
lean_dec_ref_known(v_x_924_, 2);
v___x_928_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1));
v___x_929_ = l_Lean_Syntax_isOfKind(v_head_926_, v___x_928_);
if (v___x_929_ == 0)
{
lean_dec(v_head_926_);
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; uint8_t v___x_934_; 
v___x_931_ = lean_unsigned_to_nat(0u);
v___x_932_ = l_Lean_Syntax_getArg(v_head_926_, v___x_931_);
v___x_933_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3));
lean_inc(v___x_932_);
v___x_934_ = l_Lean_Syntax_isOfKind(v___x_932_, v___x_933_);
if (v___x_934_ == 0)
{
lean_dec(v___x_932_);
lean_dec(v_head_926_);
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_936_ = l_Lean_Syntax_getArg(v___x_932_, v___x_931_);
lean_dec(v___x_932_);
v___x_937_ = l_Lean_Syntax_matchesNull(v___x_936_, v___x_931_);
if (v___x_937_ == 0)
{
lean_dec(v_head_926_);
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; uint8_t v___x_942_; 
v___x_939_ = lean_unsigned_to_nat(1u);
v___x_940_ = l_Lean_Syntax_getArg(v_head_926_, v___x_939_);
lean_dec(v_head_926_);
v___x_941_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6));
lean_inc(v___x_940_);
v___x_942_ = l_Lean_Syntax_isOfKind(v___x_940_, v___x_941_);
if (v___x_942_ == 0)
{
lean_dec(v___x_940_);
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_944_ = l_Lean_Syntax_getArg(v___x_940_, v___x_931_);
v___x_945_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__8));
v___x_946_ = l_Lean_Syntax_matchesIdent(v___x_944_, v___x_945_);
lean_dec(v___x_944_);
if (v___x_946_ == 0)
{
lean_dec(v___x_940_);
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_object* v___x_948_; uint8_t v___x_949_; 
v___x_948_ = l_Lean_Syntax_getArg(v___x_940_, v___x_939_);
lean_dec(v___x_940_);
v___x_949_ = l_Lean_Syntax_matchesNull(v___x_948_, v___x_931_);
if (v___x_949_ == 0)
{
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
uint8_t v___x_951_; 
v___x_951_ = lean_nat_dec_lt(v___x_931_, v___y_923_);
if (v___x_951_ == 0)
{
v_x_924_ = v_tail_927_;
goto _start;
}
else
{
lean_dec(v_tail_927_);
return v___x_951_;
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
uint8_t v___x_925_; 
v___x_925_ = 0;
return v___x_925_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5___boxed(lean_object* v___y_953_, lean_object* v_x_954_){
_start:
{
uint8_t v_res_955_; lean_object* v_r_956_; 
v_res_955_ = l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5(v___y_953_, v_x_954_);
lean_dec(v___y_953_);
v_r_956_ = lean_box(v_res_955_);
return v_r_956_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0(lean_object* v_x_957_){
_start:
{
if (!lean_is_scalar(v_x_957_))
{
lean_object* v_head_959_; lean_object* v_tail_960_; uint8_t v___x_961_; 
v_head_959_ = lean_ctor_get(v_x_957_, 0);
v_tail_960_ = lean_ctor_get(v_x_957_, 1);
v___x_961_ = l_Lean_isPrivateName(v_head_959_);
if (v___x_961_ == 0)
{
v_x_957_ = v_tail_960_;
goto _start;
}
else
{
return v___x_961_;
}
}
else
{
uint8_t v___x_958_; 
v___x_958_ = 0;
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0___boxed(lean_object* v_x_963_){
_start:
{
uint8_t v_res_964_; lean_object* v_r_965_; 
v_res_964_ = l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0(v_x_963_);
lean_dec(v_x_963_);
v_r_965_ = lean_box(v_res_964_);
return v_r_965_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3(lean_object* v_as_966_, size_t v_i_967_, size_t v_stop_968_){
_start:
{
uint8_t v___x_969_; 
v___x_969_ = lean_usize_dec_eq(v_i_967_, v_stop_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; lean_object* v_ctors_971_; uint8_t v___x_972_; 
v___x_970_ = lean_array_uget_borrowed(v_as_966_, v_i_967_);
v_ctors_971_ = lean_ctor_get(v___x_970_, 4);
v___x_972_ = l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__0(v_ctors_971_);
if (v___x_972_ == 0)
{
size_t v___x_973_; size_t v___x_974_; 
v___x_973_ = ((size_t)1ULL);
v___x_974_ = lean_usize_add(v_i_967_, v___x_973_);
v_i_967_ = v___x_974_;
goto _start;
}
else
{
return v___x_972_;
}
}
else
{
uint8_t v___x_976_; 
v___x_976_ = 0;
return v___x_976_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3___boxed(lean_object* v_as_977_, lean_object* v_i_978_, lean_object* v_stop_979_){
_start:
{
size_t v_i_boxed_980_; size_t v_stop_boxed_981_; uint8_t v_res_982_; lean_object* v_r_983_; 
v_i_boxed_980_ = lean_unbox_usize(v_i_978_);
lean_dec(v_i_978_);
v_stop_boxed_981_ = lean_unbox_usize(v_stop_979_);
lean_dec(v_stop_979_);
v_res_982_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3(v_as_977_, v_i_boxed_980_, v_stop_boxed_981_);
lean_dec_ref(v_as_977_);
v_r_983_ = lean_box(v_res_982_);
return v_r_983_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = ((lean_object*)(l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__1));
v___x_988_ = l_Lean_stringToMessageData(v___x_987_);
return v___x_988_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; 
v___x_990_ = ((lean_object*)(l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__3));
v___x_991_ = l_Lean_stringToMessageData(v___x_990_);
return v___x_991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(lean_object* v_typeName_992_, lean_object* v_cont_993_, lean_object* v_a_994_, lean_object* v_a_995_){
_start:
{
lean_object* v___y_997_; uint8_t v___y_998_; 
lean_inc(v_typeName_992_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1(v_typeName_992_, v_a_994_, v_a_995_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v_all_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; 
v_all_999_ = lean_ctor_get(v___y_997_, 3);
lean_inc(v_all_999_);
lean_dec(v___y_997_);
v___x_1000_ = lean_unsigned_to_nat(0u);
v___x_1001_ = ((lean_object*)(l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg(v_all_999_, v___x_1001_, v_a_994_, v_a_995_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
lean_dec(v_all_999_);
if (v___y_1003_ == 0)
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = lean_array_get_size(v___y_1002_);
v___x_1005_ = lean_nat_dec_lt(v___x_1000_, v___x_1004_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec(v___y_1002_);
lean_dec(v_typeName_992_);
lean_inc(v_a_995_);
lean_inc_ref(v_a_994_);
v___x_1006_ = lean_apply_3(v_cont_993_, v_a_994_, v_a_995_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1006_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1006_);
lean_dec_ref(v___x_1006_);
return _res;
}
else
{
if (v___x_1005_ == 0)
{
lean_object* v___x_1007_; 
lean_dec(v___y_1002_);
lean_dec(v_typeName_992_);
lean_inc(v_a_995_);
lean_inc_ref(v_a_994_);
v___x_1007_ = lean_apply_3(v_cont_993_, v_a_994_, v_a_995_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1007_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1007_);
lean_dec_ref(v___x_1007_);
return _res;
}
else
{
size_t v___x_1008_; size_t v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = ((size_t)0ULL);
v___x_1009_ = lean_usize_of_nat(v___x_1004_);
v___x_1010_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__3(v___y_1002_, v___x_1008_, v___x_1009_);
lean_dec(v___y_1002_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; 
lean_dec(v_typeName_992_);
lean_inc(v_a_995_);
lean_inc_ref(v_a_994_);
v___x_1011_ = lean_apply_3(v_cont_993_, v_a_994_, v_a_995_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1011_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1011_);
lean_dec_ref(v___x_1011_);
return _res;
}
else
{
lean_object* v___x_1012_; lean_object* v___f_1013_; uint8_t v___x_1014_; 
v___x_1012_ = lean_box(v___x_1010_);
v___f_1013_ = lean_alloc_closure((void*)(l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1013_, 0, v___x_1012_);
v___x_1014_ = l_Lean_isPrivateName(v_typeName_992_);
if (v___x_1014_ == 0)
{
lean_object* v___y_1015_; uint8_t v___y_1016_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v_a_995_);
v___y_1015_ = _res.v0;
v___y_1016_ = _res.v1;
}
if (v___y_1016_ == 0)
{
lean_object* v_attrs_1017_; uint8_t v___x_1018_; 
v_attrs_1017_ = lean_ctor_get(v___y_1015_, 9);
lean_inc(v_attrs_1017_);
lean_dec(v___y_1015_);
v___x_1018_ = l_List_any___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__5(v___x_1004_, v_attrs_1017_);
if (v___x_1018_ == 0)
{
lean_dec(v_typeName_992_);
return l_Lean_Elab_Command_withScope___redArg(v___f_1013_, v_cont_993_, v_a_994_, v_a_995_);
}
else
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___y_1026_; uint8_t v___y_1027_; uint8_t v_tag_1028_; 
lean_dec_ref(v___f_1013_);
lean_dec_ref(v_cont_993_);
v___x_1021_ = lean_obj_once(&l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2, &l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2_once, _init_l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__2);
v___x_1022_ = l_Lean_MessageData_ofConstName(v_typeName_992_, v___x_1014_);
v___x_1023_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1021_);
lean_ctor_set(v___x_1023_, 1, v___x_1022_);
v___x_1024_ = lean_obj_once(&l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4, &l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4_once, _init_l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__4);
v___x_1025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(v___x_1025_, v_a_994_, v_a_995_);
v___y_1026_ = _res.v0;
v___y_1027_ = _res.v1;
}
v_tag_1028_ = 1;
struct lean_results_1 _res = {v___y_1026_, v_tag_1028_};
return _res;
}
}
else
{
uint8_t v_tag_1029_; 
lean_dec_ref(v___f_1013_);
lean_dec_ref(v_cont_993_);
lean_dec(v_typeName_992_);
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1015_, v_tag_1029_};
return _res;
}
}
else
{
lean_dec(v_typeName_992_);
return l_Lean_Elab_Command_withScope___redArg(v___f_1013_, v_cont_993_, v_a_994_, v_a_995_);
}
}
}
}
}
else
{
uint8_t v_tag_1032_; 
lean_dec_ref(v_cont_993_);
lean_dec(v_typeName_992_);
v_tag_1032_ = 1;
struct lean_results_1 _res = {v___y_1002_, v_tag_1032_};
return _res;
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec_ref(v_cont_993_);
lean_dec(v_typeName_992_);
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1033_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___boxed(lean_object* v_typeName_1034_, lean_object* v_cont_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(v_typeName_1034_, v_cont_1035_, v_a_1036_, v_a_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtors(lean_object* v_00_u03b1_1040_, lean_object* v_typeName_1041_, lean_object* v_cont_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
return l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(v_typeName_1041_, v_cont_1042_, v_a_1043_, v_a_1044_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtors___boxed(lean_object* v_00_u03b1_1048_, lean_object* v_typeName_1049_, lean_object* v_cont_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_withoutExposeFromCtors(v_00_u03b1_1048_, v_typeName_1049_, v_cont_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2(lean_object* v_as_1055_, lean_object* v_as_x27_1056_, lean_object* v_b_1057_, lean_object* v_a_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___redArg(v_as_x27_1056_, v_b_1057_, v___y_1059_, v___y_1060_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2___boxed(lean_object* v_as_1064_, lean_object* v_as_x27_1065_, lean_object* v_b_1066_, lean_object* v_a_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__2(v_as_1064_, v_as_x27_1065_, v_b_1066_, v_a_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v_as_x27_1065_);
lean_dec(v_as_1064_);
return v_res_1071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6(lean_object* v_msgData_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg(v_msgData_1072_, v___y_1074_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___boxed(lean_object* v_msgData_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v_res_1082_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6(v_msgData_1078_, v___y_1079_, v___y_1080_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
return v_res_1082_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6(lean_object* v_00_u03b1_1083_, lean_object* v_msg_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___redArg(v_msg_1084_, v___y_1085_, v___y_1086_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6___boxed(lean_object* v_00_u03b1_1090_, lean_object* v_msg_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6(v_00_u03b1_1090_, v_msg_1091_, v___y_1092_, v___y_1093_);
v_res_1095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1095_, 0, _res.v0);
}
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
return v_res_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7(lean_object* v_msgData_1096_, lean_object* v_macroStack_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg(v_msgData_1096_, v_macroStack_1097_, v___y_1099_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___boxed(lean_object* v_msgData_1103_, lean_object* v_macroStack_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7(v_msgData_1103_, v_macroStack_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0(lean_object* v___x_1109_, lean_object* v_b_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
return l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg(v___x_1109_, v_b_1110_, v___y_1111_, v___y_1112_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0___boxed(lean_object* v___x_1116_, lean_object* v_b_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v_res_1121_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0(v___x_1116_, v_b_1117_, v___y_1118_, v___y_1119_);
v_res_1121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1121_, 0, _res.v0);
}
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg(lean_object* v_as_1122_, size_t v_i_1123_, size_t v_stop_1124_, lean_object* v_b_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_usize_dec_eq(v_i_1123_, v_stop_1124_);
if (v___x_1129_ == 0)
{
size_t v___x_1130_; size_t v___x_1131_; lean_object* v___x_1132_; lean_object* v___f_1133_; 
v___x_1130_ = ((size_t)1ULL);
v___x_1131_ = lean_usize_sub(v_i_1123_, v___x_1130_);
v___x_1132_ = lean_array_uget_borrowed(v_as_1122_, v___x_1131_);
lean_inc(v___x_1132_);
v___f_1133_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1133_, 0, v___x_1132_);
lean_closure_set(v___f_1133_, 1, v_b_1125_);
v_i_1123_ = v___x_1131_;
v_b_1125_ = v___f_1133_;
goto _start;
}
else
{
lean_object* v___x_1136_; 
lean_inc(v___y_1127_);
lean_inc_ref(v___y_1126_);
v___x_1136_ = lean_apply_3(v_b_1125_, v___y_1126_, v___y_1127_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1136_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1136_);
lean_dec_ref(v___x_1136_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg___boxed(lean_object* v_as_1137_, lean_object* v_i_1138_, lean_object* v_stop_1139_, lean_object* v_b_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_){
_start:
{
size_t v_i_boxed_1144_; size_t v_stop_boxed_1145_; lean_object* v_res_1146_; 
v_i_boxed_1144_ = lean_unbox_usize(v_i_1138_);
lean_dec(v_i_1138_);
v_stop_boxed_1145_ = lean_unbox_usize(v_stop_1139_);
lean_dec(v_stop_1139_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg(v_as_1137_, v_i_boxed_1144_, v_stop_boxed_1145_, v_b_1140_, v___y_1141_, v___y_1142_);
v_res_1146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1146_, 0, _res.v0);
}
lean_dec(v___y_1142_);
lean_dec_ref(v___y_1141_);
lean_dec_ref(v_as_1137_);
return v_res_1146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg(lean_object* v_typeNames_1147_, lean_object* v_cont_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1152_ = lean_array_get_size(v_typeNames_1147_);
v___x_1153_ = lean_unsigned_to_nat(0u);
v___x_1154_ = lean_nat_dec_lt(v___x_1153_, v___x_1152_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; 
lean_inc(v_a_1150_);
lean_inc_ref(v_a_1149_);
v___x_1155_ = lean_apply_3(v_cont_1148_, v_a_1149_, v_a_1150_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1155_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1155_);
lean_dec_ref(v___x_1155_);
return _res;
}
else
{
size_t v___x_1156_; size_t v___x_1157_; 
v___x_1156_ = lean_usize_of_nat(v___x_1152_);
v___x_1157_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg(v_typeNames_1147_, v___x_1156_, v___x_1157_, v_cont_1148_, v_a_1149_, v_a_1150_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg___boxed(lean_object* v_typeNames_1160_, lean_object* v_cont_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_){
_start:
{
lean_object* v_res_1165_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg(v_typeNames_1160_, v_cont_1161_, v_a_1162_, v_a_1163_);
v_res_1165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1165_, 0, _res.v0);
}
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
lean_dec_ref(v_typeNames_1160_);
return v_res_1165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_withoutExposeFromCtorsAll(lean_object* v_00_u03b1_1166_, lean_object* v_typeNames_1167_, lean_object* v_cont_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_){
_start:
{
return l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___redArg(v_typeNames_1167_, v_cont_1168_, v_a_1169_, v_a_1170_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_withoutExposeFromCtorsAll___boxed(lean_object* v_00_u03b1_1174_, lean_object* v_typeNames_1175_, lean_object* v_cont_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_res_1180_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_withoutExposeFromCtorsAll(v_00_u03b1_1174_, v_typeNames_1175_, v_cont_1176_, v_a_1177_, v_a_1178_);
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec_ref(v_typeNames_1175_);
return v_res_1180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0(lean_object* v_00_u03b1_1181_, lean_object* v_as_1182_, size_t v_i_1183_, size_t v_stop_1184_, lean_object* v_b_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___redArg(v_as_1182_, v_i_1183_, v_stop_1184_, v_b_1185_, v___y_1186_, v___y_1187_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0___boxed(lean_object* v_00_u03b1_1191_, lean_object* v_as_1192_, lean_object* v_i_1193_, lean_object* v_stop_1194_, lean_object* v_b_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
size_t v_i_boxed_1199_; size_t v_stop_boxed_1200_; lean_object* v_res_1201_; 
v_i_boxed_1199_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
v_stop_boxed_1200_ = lean_unbox_usize(v_stop_1194_);
lean_dec(v_stop_1194_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_withoutExposeFromCtorsAll_spec__0(v_00_u03b1_1191_, v_as_1192_, v_i_boxed_1199_, v_stop_boxed_1200_, v_b_1195_, v___y_1196_, v___y_1197_);
v_res_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1201_, 0, _res.v0);
}
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec_ref(v_as_1192_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1(size_t v_sz_1202_, size_t v_i_1203_, lean_object* v_bs_1204_){
_start:
{
uint8_t v___x_1205_; 
v___x_1205_ = lean_usize_dec_lt(v_i_1203_, v_sz_1202_);
if (v___x_1205_ == 0)
{
return v_bs_1204_;
}
else
{
lean_object* v_v_1206_; lean_object* v___x_1207_; lean_object* v_bs_x27_1208_; size_t v___x_1209_; size_t v___x_1210_; lean_object* v___x_1211_; 
v_v_1206_ = lean_array_uget(v_bs_1204_, v_i_1203_);
v___x_1207_ = lean_unsigned_to_nat(0u);
v_bs_x27_1208_ = lean_array_uset(v_bs_1204_, v_i_1203_, v___x_1207_);
v___x_1209_ = ((size_t)1ULL);
v___x_1210_ = lean_usize_add(v_i_1203_, v___x_1209_);
v___x_1211_ = lean_array_uset(v_bs_x27_1208_, v_i_1203_, v_v_1206_);
v_i_1203_ = v___x_1210_;
v_bs_1204_ = v___x_1211_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1___boxed(lean_object* v_sz_1213_, lean_object* v_i_1214_, lean_object* v_bs_1215_){
_start:
{
size_t v_sz_boxed_1216_; size_t v_i_boxed_1217_; lean_object* v_res_1218_; 
v_sz_boxed_1216_ = lean_unbox_usize(v_sz_1213_);
lean_dec(v_sz_1213_);
v_i_boxed_1217_ = lean_unbox_usize(v_i_1214_);
lean_dec(v_i_1214_);
v_res_1218_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1(v_sz_boxed_1216_, v_i_boxed_1217_, v_bs_1215_);
return v_res_1218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1(lean_object* v_msgData_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_){
_start:
{
lean_object* v___x_1225_; lean_object* v_env_1226_; uint8_t v___x_1227_; lean_object* v_env_1228_; lean_object* v___x_1229_; lean_object* v_toCold_1230_; lean_object* v_mctx_1231_; lean_object* v_lctx_1232_; lean_object* v_options_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; uint8_t v_tag_1236_; 
v___x_1225_ = lean_st_ref_get(v___y_1223_);
v_env_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc_ref(v_env_1226_);
lean_dec(v___x_1225_);
v___x_1227_ = 0;
v_env_1228_ = l_Lean_Environment_setRecordingDeps(v_env_1226_, v___x_1227_);
v___x_1229_ = lean_st_ref_get(v___y_1221_);
v_toCold_1230_ = lean_ctor_get(v___y_1222_, 0);
v_mctx_1231_ = lean_ctor_get(v___x_1229_, 0);
lean_inc_ref(v_mctx_1231_);
lean_dec(v___x_1229_);
v_lctx_1232_ = lean_ctor_get(v___y_1220_, 2);
v_options_1233_ = lean_ctor_get(v_toCold_1230_, 2);
lean_inc_ref(v_options_1233_);
lean_inc_ref(v_lctx_1232_);
v___x_1234_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1234_, 0, v_env_1228_);
lean_ctor_set(v___x_1234_, 1, v_mctx_1231_);
lean_ctor_set(v___x_1234_, 2, v_lctx_1232_);
lean_ctor_set(v___x_1234_, 3, v_options_1233_);
v___x_1235_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1235_, 0, v___x_1234_);
lean_ctor_set(v___x_1235_, 1, v_msgData_1219_);
v_tag_1236_ = 0;
struct lean_results_1 _res = {v___x_1235_, v_tag_1236_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
lean_object* v_res_1243_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1(v_msgData_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
v_res_1243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1243_, 0, _res.v0);
}
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
return v_res_1243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg(lean_object* v_msgData_1244_, lean_object* v_macroStack_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1248_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1246_);
v___x_1249_ = l_Lean_Elab_pp_macroStack;
v___x_1250_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__8(v___x_1248_, v___x_1249_);
lean_dec_ref(v___x_1248_);
if (v___x_1250_ == 0)
{
uint8_t v_tag_1251_; 
lean_dec(v_macroStack_1245_);
v_tag_1251_ = 0;
struct lean_results_1 _res = {v_msgData_1244_, v_tag_1251_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1245_))
{
lean_object* v_head_1253_; lean_object* v_after_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1269_; 
v_head_1253_ = lean_ctor_get(v_macroStack_1245_, 0);
lean_inc(v_head_1253_);
v_after_1254_ = lean_ctor_get(v_head_1253_, 1);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_head_1253_);
if (v_isSharedCheck_1269_ == 0)
{
lean_object* v_unused_1270_; 
v_unused_1270_ = lean_ctor_get(v_head_1253_, 0);
lean_dec(v_unused_1270_);
v___x_1256_ = v_head_1253_;
v_isShared_1257_ = v_isSharedCheck_1269_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_after_1254_);
lean_dec(v_head_1253_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1269_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1258_; lean_object* v___x_1260_; 
v___x_1258_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9___closed__0));
if (v_isShared_1257_ == 0)
{
lean_ctor_set_tag(v___x_1256_, 8);
lean_ctor_set(v___x_1256_, 1, v___x_1258_);
lean_ctor_set(v___x_1256_, 0, v_msgData_1244_);
v___x_1260_ = v___x_1256_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v_msgData_1244_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v___x_1258_);
v___x_1260_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v_msgData_1265_; lean_object* v___x_1266_; uint8_t v_tag_1267_; 
v___x_1261_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7___redArg___closed__2));
v___x_1262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = l_Lean_MessageData_ofSyntax(v_after_1254_);
v___x_1264_ = l_Lean_indentD(v___x_1263_);
v_msgData_1265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1265_, 0, v___x_1262_);
lean_ctor_set(v_msgData_1265_, 1, v___x_1264_);
v___x_1266_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__7_spec__9(v_msgData_1265_, v_macroStack_1245_);
v_tag_1267_ = 0;
struct lean_results_1 _res = {v___x_1266_, v_tag_1267_};
return _res;
}
}
}
else
{
uint8_t v_tag_1252_; 
v_tag_1252_ = 0;
struct lean_results_1 _res = {v_msgData_1244_, v_tag_1252_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msgData_1271_, lean_object* v_macroStack_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v_res_1275_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg(v_msgData_1271_, v_macroStack_1272_, v___y_1273_);
v_res_1275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1275_, 0, _res.v0);
}
lean_dec_ref(v___y_1273_);
return v_res_1275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg(lean_object* v_msg_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_ref_1284_; lean_object* v_macroStack_1285_; lean_object* v___x_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; lean_object* v___y_1289_; uint8_t v___y_1290_; lean_object* v___x_1291_; uint8_t v_tag_1292_; 
v_ref_1284_ = lean_ctor_get(v___y_1281_, 2);
v_macroStack_1285_ = lean_ctor_get(v___y_1277_, 1);
v___x_1286_ = l_Lean_Elab_getBetterRef(v_ref_1284_, v_macroStack_1285_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1(v_msg_1276_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
lean_inc(v_macroStack_1285_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg(v___y_1287_, v_macroStack_1285_, v___y_1281_);
v___y_1289_ = _res.v0;
v___y_1290_ = _res.v1;
}
v___x_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1291_, 0, v___x_1286_);
lean_ctor_set(v___x_1291_, 1, v___y_1289_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___x_1291_, v_tag_1292_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v_res_1301_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg(v_msg_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v_res_1301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1301_, 0, _res.v0);
}
lean_dec(v___y_1299_);
lean_dec_ref(v___y_1298_);
lean_dec(v___y_1297_);
lean_dec_ref(v___y_1296_);
lean_dec(v___y_1295_);
lean_dec_ref(v___y_1294_);
return v_res_1301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(lean_object* v_constName_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
lean_object* v___x_1310_; lean_object* v_env_1311_; lean_object* v___x_1312_; 
v___x_1310_ = lean_st_ref_get(v___y_1308_);
v_env_1311_ = lean_ctor_get(v___x_1310_, 0);
lean_inc_ref(v_env_1311_);
lean_dec(v___x_1310_);
v___x_1312_ = l_Lean_isInductiveCore_x3f(v_env_1311_, v_constName_1302_);
lean_dec_ref(v_env_1311_);
if (!lean_is_scalar(v___x_1312_))
{
lean_object* v_val_1321_; uint8_t v_tag_1322_; 
lean_dec(v_constName_1302_);
v_val_1321_ = lean_ctor_get(v___x_1312_, 0);
lean_inc(v_val_1321_);
lean_dec_ref_known(v___x_1312_, 1);
v_tag_1322_ = 0;
struct lean_results_1 _res = {v_val_1321_, v_tag_1322_};
return _res;
}
else
{
lean_object* v___x_1313_; uint8_t v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1313_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1);
v___x_1314_ = 0;
v___x_1315_ = l_Lean_MessageData_ofConstName(v_constName_1302_, v___x_1314_);
v___x_1316_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1313_);
lean_ctor_set(v___x_1316_, 1, v___x_1315_);
v___x_1317_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3);
v___x_1318_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1318_, 0, v___x_1316_);
lean_ctor_set(v___x_1318_, 1, v___x_1317_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg(v___x_1318_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0___boxed(lean_object* v_constName_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(v_constName_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstName(lean_object* v_className_1333_, lean_object* v_indName_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_){
_start:
{
lean_object* v___y_1342_; uint8_t v___y_1343_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(v_indName_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
lean_object* v___y_1344_; uint8_t v___y_1345_; 
lean_inc(v___y_1342_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames(v___y_1342_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
v___y_1344_ = _res.v0;
v___y_1345_ = _res.v1;
}
if (v___y_1345_ == 0)
{
lean_object* v___y_1346_; uint8_t v___y_1347_; 
lean_inc(v___y_1344_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkImplicitBinders(v___y_1344_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
if (v___y_1347_ == 0)
{
lean_object* v___y_1348_; uint8_t v___y_1349_; lean_object* v_ref_1350_; uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; size_t v_sz_1359_; size_t v___x_1360_; lean_object* v___x_1361_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp___redArg(v___y_1342_, v___y_1344_, v_a_1339_);
v___y_1348_ = _res.v0;
v___y_1349_ = _res.v1;
}
v_ref_1350_ = lean_ctor_get(v_a_1339_, 2);
v___x_1351_ = 0;
v___x_1352_ = l_Lean_SourceInfo_fromRef(v_ref_1350_, v___x_1351_);
v___x_1353_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4));
v___x_1354_ = l_Lean_mkCIdent(v_className_1333_);
v___x_1355_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
lean_inc(v___x_1352_);
v___x_1356_ = l_Lean_Syntax_node1(v___x_1352_, v___x_1355_, v___y_1348_);
v___x_1357_ = l_Lean_Syntax_node2(v___x_1352_, v___x_1353_, v___x_1354_, v___x_1356_);
v___x_1358_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstName___closed__0));
v_sz_1359_ = lean_array_size(v___y_1346_);
v___x_1360_ = ((size_t)0ULL);
v___x_1361_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkInstName_spec__1(v_sz_1359_, v___x_1360_, v___y_1346_);
return l_Lean_Elab_Command_NameGen_mkBaseNameWithSuffix_x27(v___x_1358_, v___x_1361_, v___x_1357_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_);
}
else
{
uint8_t v_tag_1364_; 
lean_dec(v___y_1344_);
lean_dec(v___y_1342_);
lean_dec(v_className_1333_);
v_tag_1364_ = 1;
struct lean_results_1 _res = {v___y_1346_, v_tag_1364_};
return _res;
}
}
else
{
uint8_t v_tag_1365_; 
lean_dec(v___y_1342_);
lean_dec(v_className_1333_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1344_, v_tag_1365_};
return _res;
}
}
else
{
uint8_t v_tag_1366_; 
lean_dec(v_className_1333_);
v_tag_1366_ = 1;
struct lean_results_1 _res = {v___y_1342_, v_tag_1366_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstName___boxed(lean_object* v_className_1367_, lean_object* v_indName_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_){
_start:
{
lean_object* v_res_1376_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstName(v_className_1367_, v_indName_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec(v_a_1374_);
lean_dec_ref(v_a_1373_);
lean_dec(v_a_1372_);
lean_dec_ref(v_a_1371_);
lean_dec(v_a_1370_);
lean_dec_ref(v_a_1369_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0(lean_object* v_00_u03b1_1377_, lean_object* v_msg_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___redArg(v_msg_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1388_, lean_object* v_msg_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v_res_1397_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0(v_00_u03b1_1388_, v_msg_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
return v_res_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2(lean_object* v_msgData_1398_, lean_object* v_macroStack_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___redArg(v_msgData_1398_, v_macroStack_1399_, v___y_1404_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_1409_, lean_object* v_macroStack_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__2(v_msgData_1409_, v_macroStack_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
return v_res_1418_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg(lean_object* v_as_x27_1419_, lean_object* v_b_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
if (!lean_is_scalar(v_as_x27_1419_))
{
lean_object* v_head_1429_; lean_object* v_tail_1430_; lean_object* v___y_1431_; uint8_t v___y_1432_; 
v_head_1429_ = lean_ctor_get(v_as_x27_1419_, 0);
v_tail_1430_ = lean_ctor_get(v_as_x27_1419_, 1);
lean_inc(v_head_1429_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(v_head_1429_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_);
v___y_1431_ = _res.v0;
v___y_1432_ = _res.v1;
}
if (v___y_1432_ == 0)
{
lean_object* v___x_1433_; 
v___x_1433_ = lean_array_push(v_b_1420_, v___y_1431_);
v_as_x27_1419_ = v_tail_1430_;
v_b_1420_ = v___x_1433_;
goto _start;
}
else
{
uint8_t v_tag_1436_; 
lean_dec_ref(v_b_1420_);
v_tag_1436_ = 1;
struct lean_results_1 _res = {v___y_1431_, v_tag_1436_};
return _res;
}
}
else
{
uint8_t v_tag_1428_; 
v_tag_1428_ = 0;
struct lean_results_1 _res = {v_b_1420_, v_tag_1428_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg___boxed(lean_object* v_as_x27_1437_, lean_object* v_b_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
lean_object* v_res_1446_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg(v_as_x27_1437_, v_b_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
v_res_1446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1446_, 0, _res.v0);
}
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v_as_x27_1437_);
return v_res_1446_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Deriving_mkContext_spec__1(lean_object* v_a_1447_, lean_object* v_a_1448_){
_start:
{
if (!lean_is_scalar(v_a_1447_))
{
lean_object* v_head_1450_; lean_object* v_tail_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1460_; 
v_head_1450_ = lean_ctor_get(v_a_1447_, 0);
v_tail_1451_ = lean_ctor_get(v_a_1447_, 1);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_a_1447_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1453_ = v_a_1447_;
v_isShared_1454_ = v_isSharedCheck_1460_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_tail_1451_);
lean_inc(v_head_1450_);
lean_dec(v_a_1447_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1460_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; lean_object* v___x_1457_; 
v___x_1455_ = l_Lean_MessageData_ofName(v_head_1450_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 1, v_a_1448_);
lean_ctor_set(v___x_1453_, 0, v___x_1455_);
v___x_1457_ = v___x_1453_;
goto v_reusejp_1456_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v___x_1455_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v_a_1448_);
v___x_1457_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1456_;
}
v_reusejp_1456_:
{
v_a_1447_ = v_tail_1451_;
v_a_1448_ = v___x_1457_;
goto _start;
}
}
}
else
{
lean_object* v___x_1449_; 
v___x_1449_ = l_List_reverse___redArg(v_a_1448_);
return v___x_1449_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg(lean_object* v_cls_1464_, lean_object* v_msg_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v_ref_1471_; lean_object* v___y_1472_; uint8_t v___y_1473_; lean_object* v___x_1474_; lean_object* v_traceState_1475_; lean_object* v_env_1476_; lean_object* v_nextMacroScope_1477_; lean_object* v_ngen_1478_; lean_object* v_auxDeclNGen_1479_; lean_object* v_cache_1480_; lean_object* v_recordedDeps_1481_; lean_object* v_messages_1482_; lean_object* v_infoState_1483_; lean_object* v_snapshotTasks_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1512_; 
v_ref_1471_ = lean_ctor_get(v___y_1468_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0_spec__0_spec__1(v_msg_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v___y_1472_ = _res.v0;
v___y_1473_ = _res.v1;
}
v___x_1474_ = lean_st_ref_take(v___y_1469_);
v_traceState_1475_ = lean_ctor_get(v___x_1474_, 4);
v_env_1476_ = lean_ctor_get(v___x_1474_, 0);
v_nextMacroScope_1477_ = lean_ctor_get(v___x_1474_, 1);
v_ngen_1478_ = lean_ctor_get(v___x_1474_, 2);
v_auxDeclNGen_1479_ = lean_ctor_get(v___x_1474_, 3);
v_cache_1480_ = lean_ctor_get(v___x_1474_, 5);
v_recordedDeps_1481_ = lean_ctor_get(v___x_1474_, 6);
v_messages_1482_ = lean_ctor_get(v___x_1474_, 7);
v_infoState_1483_ = lean_ctor_get(v___x_1474_, 8);
v_snapshotTasks_1484_ = lean_ctor_get(v___x_1474_, 9);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1474_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1486_ = v___x_1474_;
v_isShared_1487_ = v_isSharedCheck_1512_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_snapshotTasks_1484_);
lean_inc(v_infoState_1483_);
lean_inc(v_messages_1482_);
lean_inc(v_recordedDeps_1481_);
lean_inc(v_cache_1480_);
lean_inc(v_traceState_1475_);
lean_inc(v_auxDeclNGen_1479_);
lean_inc(v_ngen_1478_);
lean_inc(v_nextMacroScope_1477_);
lean_inc(v_env_1476_);
lean_dec(v___x_1474_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1512_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
uint64_t v_tid_1488_; lean_object* v_traces_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1511_; 
v_tid_1488_ = lean_ctor_get_uint64(v_traceState_1475_, sizeof(void*)*1);
v_traces_1489_ = lean_ctor_get(v_traceState_1475_, 0);
v_isSharedCheck_1511_ = !lean_is_exclusive(v_traceState_1475_);
if (v_isSharedCheck_1511_ == 0)
{
v___x_1491_ = v_traceState_1475_;
v_isShared_1492_ = v_isSharedCheck_1511_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_traces_1489_);
lean_dec(v_traceState_1475_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1511_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; double v___x_1495_; uint8_t v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1493_ = lean_box(0);
v___x_1494_ = lean_box(0);
v___x_1495_ = lean_float_of_bits(0ULL);
v___x_1496_ = 0;
v___x_1497_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__0));
v___x_1498_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1498_, 0, v_cls_1464_);
lean_ctor_set(v___x_1498_, 1, v___x_1494_);
lean_ctor_set(v___x_1498_, 2, v___x_1497_);
lean_ctor_set_float(v___x_1498_, sizeof(void*)*3, v___x_1495_);
lean_ctor_set_float(v___x_1498_, sizeof(void*)*3 + 8, v___x_1495_);
lean_ctor_set_uint8(v___x_1498_, sizeof(void*)*3 + 16, v___x_1496_);
v___x_1499_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___closed__1));
v___x_1500_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1498_);
lean_ctor_set(v___x_1500_, 1, v___y_1472_);
lean_ctor_set(v___x_1500_, 2, v___x_1499_);
lean_inc(v_ref_1471_);
v___x_1501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1501_, 0, v_ref_1471_);
lean_ctor_set(v___x_1501_, 1, v___x_1500_);
v___x_1502_ = l_Lean_PersistentArray_push___redArg(v_traces_1489_, v___x_1501_);
if (v_isShared_1492_ == 0)
{
lean_ctor_set(v___x_1491_, 0, v___x_1502_);
v___x_1504_ = v___x_1491_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1502_);
lean_ctor_set_uint64(v_reuseFailAlloc_1510_, sizeof(void*)*1, v_tid_1488_);
v___x_1504_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 4, v___x_1504_);
v___x_1506_ = v___x_1486_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v_env_1476_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_nextMacroScope_1477_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v_ngen_1478_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_auxDeclNGen_1479_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v___x_1504_);
lean_ctor_set(v_reuseFailAlloc_1509_, 5, v_cache_1480_);
lean_ctor_set(v_reuseFailAlloc_1509_, 6, v_recordedDeps_1481_);
lean_ctor_set(v_reuseFailAlloc_1509_, 7, v_messages_1482_);
lean_ctor_set(v_reuseFailAlloc_1509_, 8, v_infoState_1483_);
lean_ctor_set(v_reuseFailAlloc_1509_, 9, v_snapshotTasks_1484_);
v___x_1506_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; uint8_t v_tag_1508_; 
v___x_1507_ = lean_st_ref_put(v___y_1469_, v___x_1506_);
v_tag_1508_ = 0;
struct lean_results_1 _res = {v___x_1493_, v_tag_1508_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg___boxed(lean_object* v_cls_1513_, lean_object* v_msg_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg(v_cls_1513_, v_msg_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
v_res_1520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1520_, 0, _res.v0);
}
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
return v_res_1520_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg(lean_object* v_fnPrefix_1522_, lean_object* v_a_1523_, lean_object* v_range_1524_, lean_object* v_b_1525_, lean_object* v_i_1526_){
_start:
{
lean_object* v_stop_1528_; lean_object* v_step_1529_; uint8_t v___x_1530_; 
v_stop_1528_ = lean_ctor_get(v_range_1524_, 1);
v_step_1529_ = lean_ctor_get(v_range_1524_, 2);
v___x_1530_ = lean_nat_dec_lt(v_i_1526_, v_stop_1528_);
if (v___x_1530_ == 0)
{
uint8_t v_tag_1531_; 
lean_dec(v_i_1526_);
lean_dec(v_a_1523_);
lean_dec_ref(v_fnPrefix_1522_);
v_tag_1531_ = 0;
struct lean_results_1 _res = {v_b_1525_, v_tag_1531_};
return _res;
}
else
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; 
v___x_1532_ = lean_unsigned_to_nat(1u);
v___x_1533_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___closed__0));
lean_inc_ref(v_fnPrefix_1522_);
v___x_1534_ = lean_string_append(v_fnPrefix_1522_, v___x_1533_);
v___x_1535_ = lean_nat_add(v_i_1526_, v___x_1532_);
v___x_1536_ = l_Nat_reprFast(v___x_1535_);
lean_dec(v___x_1535_);
v___x_1537_ = lean_string_append(v___x_1534_, v___x_1536_);
lean_dec_ref(v___x_1536_);
v___x_1538_ = lean_box(0);
v___x_1539_ = l_Lean_Name_str___override(v___x_1538_, v___x_1537_);
lean_inc(v_a_1523_);
v___x_1540_ = l_Lean_Name_append(v_a_1523_, v___x_1539_);
v___x_1541_ = lean_array_push(v_b_1525_, v___x_1540_);
v___x_1542_ = lean_nat_add(v_i_1526_, v_step_1529_);
lean_dec(v_i_1526_);
v_b_1525_ = v___x_1541_;
v_i_1526_ = v___x_1542_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg___boxed(lean_object* v_fnPrefix_1545_, lean_object* v_a_1546_, lean_object* v_range_1547_, lean_object* v_b_1548_, lean_object* v_i_1549_, lean_object* v___y_1550_){
_start:
{
lean_object* v_res_1551_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg(v_fnPrefix_1545_, v_a_1546_, v_range_1547_, v_b_1548_, v_i_1549_);
v_res_1551_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1551_, 0, _res.v0);
}
lean_dec_ref(v_range_1547_);
return v_res_1551_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_mkContext___closed__5(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1560_ = ((lean_object*)(l_Lean_Elab_Deriving_mkContext___closed__2));
v___x_1561_ = ((lean_object*)(l_Lean_Elab_Deriving_mkContext___closed__4));
v___x_1562_ = l_Lean_Name_append(v___x_1561_, v___x_1560_);
return v___x_1562_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_mkContext___closed__7(void){
_start:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; 
v___x_1564_ = ((lean_object*)(l_Lean_Elab_Deriving_mkContext___closed__6));
v___x_1565_ = l_Lean_stringToMessageData(v___x_1564_);
return v___x_1565_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_mkContext___closed__9(void){
_start:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = ((lean_object*)(l_Lean_Elab_Deriving_mkContext___closed__8));
v___x_1568_ = l_Lean_stringToMessageData(v___x_1567_);
return v___x_1568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkContext(lean_object* v_className_1569_, lean_object* v_fnPrefix_1570_, lean_object* v_typeName_1571_, uint8_t v_supportsRec_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_){
_start:
{
lean_object* v___y_1580_; uint8_t v___y_1581_; 
lean_inc(v_typeName_1571_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_mkInstName_spec__0(v_typeName_1571_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
lean_object* v_all_1582_; uint8_t v_isRec_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___y_1586_; uint8_t v___y_1587_; 
v_all_1582_ = lean_ctor_get(v___y_1580_, 3);
v_isRec_1583_ = lean_ctor_get_uint8(v___y_1580_, sizeof(void*)*6);
v___x_1584_ = lean_unsigned_to_nat(0u);
v___x_1585_ = ((lean_object*)(l_Lean_Elab_Deriving_withoutExposeFromCtors___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg(v_all_1582_, v___x_1585_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_);
v___y_1586_ = _res.v0;
v___y_1587_ = _res.v1;
}
if (v___y_1587_ == 0)
{
lean_object* v___y_1588_; uint8_t v___y_1589_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstName(v_className_1569_, v_typeName_1571_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_);
v___y_1588_ = _res.v0;
v___y_1589_ = _res.v1;
}
if (v___y_1589_ == 0)
{
lean_object* v___y_1591_; uint8_t v___y_1592_; lean_object* v___y_1596_; lean_object* v_auxFunNames_1602_; lean_object* v___y_1603_; lean_object* v___y_1604_; lean_object* v___y_1605_; lean_object* v___y_1606_; lean_object* v___y_1607_; lean_object* v___y_1608_; lean_object* v___x_1629_; lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1629_ = l_List_lengthTR___redArg(v_all_1582_);
v___x_1630_ = lean_unsigned_to_nat(1u);
v___x_1631_ = lean_nat_dec_eq(v___x_1629_, v___x_1630_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; lean_object* v___y_1633_; uint8_t v___y_1634_; 
v___x_1632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1632_, 0, v___x_1584_);
lean_ctor_set(v___x_1632_, 1, v___x_1629_);
lean_ctor_set(v___x_1632_, 2, v___x_1630_);
lean_inc(v___y_1588_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg(v_fnPrefix_1570_, v___y_1588_, v___x_1632_, v___x_1585_, v___x_1584_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
lean_dec_ref_known(v___x_1632_, 3);
v_auxFunNames_1602_ = v___y_1633_;
v___y_1603_ = v_a_1573_;
v___y_1604_ = v_a_1574_;
v___y_1605_ = v_a_1575_;
v___y_1606_ = v_a_1576_;
v___y_1607_ = v_a_1577_;
v___y_1608_ = v_a_1578_;
goto v___jp_1601_;
}
else
{
lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
lean_dec(v___x_1629_);
v___x_1635_ = lean_box(0);
v___x_1636_ = l_Lean_Name_str___override(v___x_1635_, v_fnPrefix_1570_);
lean_inc(v___y_1588_);
v___x_1637_ = l_Lean_Name_append(v___y_1588_, v___x_1636_);
v___x_1638_ = lean_array_push(v___x_1585_, v___x_1637_);
v_auxFunNames_1602_ = v___x_1638_;
v___y_1603_ = v_a_1573_;
v___y_1604_ = v_a_1574_;
v___y_1605_ = v_a_1575_;
v___y_1606_ = v_a_1576_;
v___y_1607_ = v_a_1577_;
v___y_1608_ = v_a_1578_;
goto v___jp_1601_;
}
v___jp_1590_:
{
lean_object* v___x_1593_; uint8_t v_tag_1594_; 
v___x_1593_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1593_, 0, v___y_1588_);
lean_ctor_set(v___x_1593_, 1, v___y_1586_);
lean_ctor_set(v___x_1593_, 2, v___y_1591_);
lean_ctor_set_uint8(v___x_1593_, sizeof(void*)*3, v___y_1592_);
v_tag_1594_ = 0;
struct lean_results_1 _res = {v___x_1593_, v_tag_1594_};
return _res;
}
v___jp_1595_:
{
uint8_t v___x_1597_; 
v___x_1597_ = l_Lean_InductiveVal_isNested(v___y_1580_);
lean_dec(v___y_1580_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v___x_1599_; uint8_t v___x_1600_; 
v___x_1598_ = lean_unsigned_to_nat(1u);
v___x_1599_ = lean_array_get_size(v___y_1586_);
v___x_1600_ = lean_nat_dec_lt(v___x_1598_, v___x_1599_);
if (v___x_1600_ == 0)
{
if (v_isRec_1583_ == 0)
{
v___y_1591_ = v___y_1596_;
v___y_1592_ = v_isRec_1583_;
goto v___jp_1590_;
}
else
{
if (v_supportsRec_1572_ == 0)
{
v___y_1591_ = v___y_1596_;
v___y_1592_ = v_isRec_1583_;
goto v___jp_1590_;
}
else
{
v___y_1591_ = v___y_1596_;
v___y_1592_ = v___x_1600_;
goto v___jp_1590_;
}
}
}
else
{
v___y_1591_ = v___y_1596_;
v___y_1592_ = v___x_1600_;
goto v___jp_1590_;
}
}
else
{
v___y_1591_ = v___y_1596_;
v___y_1592_ = v___x_1597_;
goto v___jp_1590_;
}
}
v___jp_1601_:
{
lean_object* v_toCold_1609_; lean_object* v_options_1610_; uint8_t v_hasTrace_1611_; 
v_toCold_1609_ = lean_ctor_get(v___y_1607_, 0);
v_options_1610_ = lean_ctor_get(v_toCold_1609_, 2);
v_hasTrace_1611_ = lean_ctor_get_uint8(v_options_1610_, sizeof(void*)*1);
if (v_hasTrace_1611_ == 0)
{
v___y_1596_ = v_auxFunNames_1602_;
goto v___jp_1595_;
}
else
{
lean_object* v_inheritedTraceOptions_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; uint8_t v___x_1615_; 
v_inheritedTraceOptions_1612_ = lean_ctor_get(v_toCold_1609_, 11);
v___x_1613_ = ((lean_object*)(l_Lean_Elab_Deriving_mkContext___closed__2));
v___x_1614_ = lean_obj_once(&l_Lean_Elab_Deriving_mkContext___closed__5, &l_Lean_Elab_Deriving_mkContext___closed__5_once, _init_l_Lean_Elab_Deriving_mkContext___closed__5);
v___x_1615_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1612_, v_options_1610_, v___x_1614_);
if (v___x_1615_ == 0)
{
v___y_1596_ = v_auxFunNames_1602_;
goto v___jp_1595_;
}
else
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___y_1626_; uint8_t v___y_1627_; 
v___x_1616_ = lean_obj_once(&l_Lean_Elab_Deriving_mkContext___closed__7, &l_Lean_Elab_Deriving_mkContext___closed__7_once, _init_l_Lean_Elab_Deriving_mkContext___closed__7);
lean_inc(v___y_1588_);
v___x_1617_ = l_Lean_MessageData_ofName(v___y_1588_);
v___x_1618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1616_);
lean_ctor_set(v___x_1618_, 1, v___x_1617_);
v___x_1619_ = lean_obj_once(&l_Lean_Elab_Deriving_mkContext___closed__9, &l_Lean_Elab_Deriving_mkContext___closed__9_once, _init_l_Lean_Elab_Deriving_mkContext___closed__9);
v___x_1620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
lean_inc_ref(v_auxFunNames_1602_);
v___x_1621_ = lean_array_to_list(v_auxFunNames_1602_);
v___x_1622_ = lean_box(0);
v___x_1623_ = l_List_mapTR_loop___at___00Lean_Elab_Deriving_mkContext_spec__1(v___x_1621_, v___x_1622_);
v___x_1624_ = l_Lean_MessageData_ofList(v___x_1623_);
v___x_1625_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1625_, 0, v___x_1620_);
lean_ctor_set(v___x_1625_, 1, v___x_1624_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg(v___x_1613_, v___x_1625_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_);
v___y_1626_ = _res.v0;
v___y_1627_ = _res.v1;
}
if (v___y_1627_ == 0)
{
lean_dec(v___y_1626_);
v___y_1596_ = v_auxFunNames_1602_;
goto v___jp_1595_;
}
else
{
uint8_t v_tag_1628_; 
lean_dec_ref(v_auxFunNames_1602_);
lean_dec(v___y_1588_);
lean_dec(v___y_1586_);
lean_dec(v___y_1580_);
v_tag_1628_ = 1;
struct lean_results_1 _res = {v___y_1626_, v_tag_1628_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1639_; 
lean_dec(v___y_1586_);
lean_dec(v___y_1580_);
lean_dec_ref(v_fnPrefix_1570_);
v_tag_1639_ = 1;
struct lean_results_1 _res = {v___y_1588_, v_tag_1639_};
return _res;
}
}
else
{
uint8_t v_tag_1640_; 
lean_dec(v___y_1580_);
lean_dec(v_typeName_1571_);
lean_dec_ref(v_fnPrefix_1570_);
lean_dec(v_className_1569_);
v_tag_1640_ = 1;
struct lean_results_1 _res = {v___y_1586_, v_tag_1640_};
return _res;
}
}
else
{
uint8_t v_tag_1641_; 
lean_dec(v_typeName_1571_);
lean_dec_ref(v_fnPrefix_1570_);
lean_dec(v_className_1569_);
v_tag_1641_ = 1;
struct lean_results_1 _res = {v___y_1580_, v_tag_1641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkContext___boxed(lean_object* v_className_1642_, lean_object* v_fnPrefix_1643_, lean_object* v_typeName_1644_, lean_object* v_supportsRec_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_){
_start:
{
uint8_t v_supportsRec_boxed_1653_; lean_object* v_res_1654_; 
v_supportsRec_boxed_1653_ = lean_unbox(v_supportsRec_1645_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkContext(v_className_1642_, v_fnPrefix_1643_, v_typeName_1644_, v_supportsRec_boxed_1653_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec(v_a_1651_);
lean_dec_ref(v_a_1650_);
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
lean_dec(v_a_1647_);
lean_dec_ref(v_a_1646_);
return v_res_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0(lean_object* v_as_1655_, lean_object* v_as_x27_1656_, lean_object* v_b_1657_, lean_object* v_a_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___redArg(v_as_x27_1656_, v_b_1657_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0___boxed(lean_object* v_as_1668_, lean_object* v_as_x27_1669_, lean_object* v_b_1670_, lean_object* v_a_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__0(v_as_1668_, v_as_x27_1669_, v_b_1670_, v_a_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v_as_x27_1669_);
lean_dec(v_as_1668_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2(lean_object* v_cls_1680_, lean_object* v_msg_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___redArg(v_cls_1680_, v_msg_1681_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2___boxed(lean_object* v_cls_1691_, lean_object* v_msg_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_){
_start:
{
lean_object* v_res_1700_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Deriving_mkContext_spec__2(v_cls_1691_, v_msg_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_);
v_res_1700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1700_, 0, _res.v0);
}
lean_dec(v___y_1698_);
lean_dec_ref(v___y_1697_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
return v_res_1700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3(lean_object* v_fnPrefix_1701_, lean_object* v_a_1702_, lean_object* v_range_1703_, lean_object* v_b_1704_, lean_object* v_i_1705_, lean_object* v_hs_1706_, lean_object* v_hl_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___redArg(v_fnPrefix_1701_, v_a_1702_, v_range_1703_, v_b_1704_, v_i_1705_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3___boxed(lean_object* v_fnPrefix_1717_, lean_object* v_a_1718_, lean_object* v_range_1719_, lean_object* v_b_1720_, lean_object* v_i_1721_, lean_object* v_hs_1722_, lean_object* v_hl_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v_res_1731_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00Lean_Elab_Deriving_mkContext_spec__3(v_fnPrefix_1717_, v_a_1718_, v_range_1719_, v_b_1720_, v_i_1721_, v_hs_1722_, v_hl_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_);
v_res_1731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1731_, 0, _res.v0);
}
lean_dec(v___y_1729_);
lean_dec_ref(v___y_1728_);
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec_ref(v_range_1719_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0___redArg(lean_object* v_a_1732_, lean_object* v_b_1733_){
_start:
{
lean_object* v_array_1734_; lean_object* v_start_1735_; lean_object* v_stop_1736_; lean_object* v___x_1738_; uint8_t v_isShared_1739_; uint8_t v_isSharedCheck_1749_; 
v_array_1734_ = lean_ctor_get(v_a_1732_, 0);
v_start_1735_ = lean_ctor_get(v_a_1732_, 1);
v_stop_1736_ = lean_ctor_get(v_a_1732_, 2);
v_isSharedCheck_1749_ = !lean_is_exclusive(v_a_1732_);
if (v_isSharedCheck_1749_ == 0)
{
v___x_1738_ = v_a_1732_;
v_isShared_1739_ = v_isSharedCheck_1749_;
goto v_resetjp_1737_;
}
else
{
lean_inc(v_stop_1736_);
lean_inc(v_start_1735_);
lean_inc(v_array_1734_);
lean_dec(v_a_1732_);
v___x_1738_ = lean_box(0);
v_isShared_1739_ = v_isSharedCheck_1749_;
goto v_resetjp_1737_;
}
v_resetjp_1737_:
{
uint8_t v___x_1740_; 
v___x_1740_ = lean_nat_dec_lt(v_start_1735_, v_stop_1736_);
if (v___x_1740_ == 0)
{
lean_del_object(v___x_1738_);
lean_dec(v_stop_1736_);
lean_dec(v_start_1735_);
lean_dec_ref(v_array_1734_);
return v_b_1733_;
}
else
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1744_; 
v___x_1741_ = lean_unsigned_to_nat(1u);
v___x_1742_ = lean_nat_add(v_start_1735_, v___x_1741_);
lean_inc_ref(v_array_1734_);
if (v_isShared_1739_ == 0)
{
lean_ctor_set(v___x_1738_, 1, v___x_1742_);
v___x_1744_ = v___x_1738_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v_array_1734_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v___x_1742_);
lean_ctor_set(v_reuseFailAlloc_1748_, 2, v_stop_1736_);
v___x_1744_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1745_ = lean_array_fget(v_array_1734_, v_start_1735_);
lean_dec(v_start_1735_);
lean_dec_ref(v_array_1734_);
v___x_1746_ = lean_array_push(v_b_1733_, v___x_1745_);
v_a_1732_ = v___x_1744_;
v_b_1733_ = v___x_1746_;
goto _start;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
lean_object* v_ref_1757_; uint8_t v___x_1758_; lean_object* v___x_1759_; uint8_t v_tag_1760_; 
v_ref_1757_ = lean_ctor_get(v___y_1754_, 2);
v___x_1758_ = 0;
v___x_1759_ = l_Lean_SourceInfo_fromRef(v_ref_1757_, v___x_1758_);
v_tag_1760_ = 0;
struct lean_results_1 _res = {v___x_1759_, v_tag_1760_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0___boxed(lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_res_1768_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_);
v_res_1768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1768_, 0, _res.v0);
}
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
return v_res_1768_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg(lean_object* v_upperBound_1806_, lean_object* v___x_1807_, lean_object* v_ctx_1808_, lean_object* v_argNames_1809_, lean_object* v_className_1810_, lean_object* v_a_1811_, lean_object* v_b_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_nat_dec_lt(v_a_1811_, v_upperBound_1806_);
if (v___x_1820_ == 0)
{
uint8_t v_tag_1821_; 
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1821_ = 0;
struct lean_results_1 _res = {v_b_1812_, v_tag_1821_};
return _res;
}
else
{
lean_object* v_auxFunNames_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___y_1826_; uint8_t v___y_1827_; 
v_auxFunNames_1822_ = lean_ctor_get(v_ctx_1808_, 2);
v___x_1823_ = lean_box(0);
v___x_1824_ = lean_array_fget_borrowed(v___x_1807_, v_a_1811_);
v___x_1825_ = lean_array_get_borrowed(v___x_1823_, v_auxFunNames_1822_, v_a_1811_);
lean_inc(v___x_1824_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames(v___x_1824_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v___y_1826_ = _res.v0;
v___y_1827_ = _res.v1;
}
if (v___y_1827_ == 0)
{
lean_object* v_numParams_1828_; lean_object* v_lower_1830_; lean_object* v_upper_1831_; lean_object* v___x_1896_; lean_object* v___x_1897_; uint8_t v___x_1898_; 
v_numParams_1828_ = lean_ctor_get(v___x_1824_, 1);
v___x_1896_ = lean_unsigned_to_nat(0u);
v___x_1897_ = lean_array_get_size(v___y_1826_);
v___x_1898_ = lean_nat_dec_le(v_numParams_1828_, v___x_1896_);
if (v___x_1898_ == 0)
{
lean_inc(v_numParams_1828_);
v_lower_1830_ = v_numParams_1828_;
v_upper_1831_ = v___x_1897_;
goto v___jp_1829_;
}
else
{
v_lower_1830_ = v___x_1896_;
v_upper_1831_ = v___x_1897_;
goto v___jp_1829_;
}
v___jp_1829_:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___y_1834_; uint8_t v___y_1835_; 
v___x_1832_ = l_Array_toSubarray___redArg(v___y_1826_, v_lower_1830_, v_upper_1831_);
lean_inc_ref(v___x_1832_);
v___x_1833_ = l_Subarray_copy___redArg(v___x_1832_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkImplicitBinders(v___x_1833_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
if (v___y_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v_a_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___y_1845_; uint8_t v___y_1846_; 
v___x_1836_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_1828_);
lean_inc_ref(v_argNames_1809_);
v___x_1837_ = l_Array_toSubarray___redArg(v_argNames_1809_, v___x_1836_, v_numParams_1828_);
v___x_1838_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0));
v___x_1839_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0___redArg(v___x_1837_, v___x_1838_);
v___x_1840_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0___redArg(v___x_1832_, v___x_1838_);
v_a_1841_ = l_Array_append___redArg(v___x_1839_, v___x_1840_);
lean_dec_ref(v___x_1840_);
v___x_1842_ = lean_array_get_size(v_a_1841_);
v___x_1843_ = l_Array_toSubarray___redArg(v_a_1841_, v___x_1836_, v___x_1842_);
v___x_1844_ = l_Subarray_copy___redArg(v___x_1843_);
lean_inc(v___x_1824_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp___redArg(v___x_1824_, v___x_1844_, v___y_1817_);
v___y_1845_ = _res.v0;
v___y_1846_ = _res.v1;
}
if (v___y_1846_ == 0)
{
lean_object* v_ref_1847_; uint8_t v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___y_1855_; uint8_t v___y_1856_; 
v_ref_1847_ = lean_ctor_get(v___y_1817_, 2);
v___x_1848_ = 0;
v___x_1849_ = l_Lean_SourceInfo_fromRef(v_ref_1847_, v___x_1848_);
v___x_1850_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4));
lean_inc(v_className_1810_);
v___x_1851_ = l_Lean_mkCIdent(v_className_1810_);
v___x_1852_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
lean_inc(v___x_1849_);
v___x_1853_ = l_Lean_Syntax_node1(v___x_1849_, v___x_1852_, v___y_1845_);
v___x_1854_ = l_Lean_Syntax_node2(v___x_1849_, v___x_1850_, v___x_1851_, v___x_1853_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v___y_1855_ = _res.v0;
v___y_1856_ = _res.v1;
}
if (v___y_1856_ == 0)
{
lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
v___x_1857_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1));
v___x_1858_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__2));
lean_inc_n(v___y_1855_, 3);
v___x_1859_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___y_1855_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
lean_inc(v___x_1825_);
v___x_1860_ = l_Lean_mkIdent(v___x_1825_);
v___x_1861_ = l_Lean_Syntax_node1(v___y_1855_, v___x_1852_, v___x_1860_);
v___x_1862_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__3));
v___x_1863_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___y_1855_);
lean_ctor_set(v___x_1863_, 1, v___x_1862_);
v___x_1864_ = l_Lean_Syntax_node3(v___y_1855_, v___x_1857_, v___x_1859_, v___x_1861_, v___x_1863_);
v___x_1865_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__5));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1865_, v___y_1817_, v___y_1818_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
if (v___y_1867_ == 0)
{
lean_object* v___y_1868_; uint8_t v___y_1869_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
v___y_1868_ = _res.v0;
v___y_1869_ = _res.v1;
}
if (v___y_1869_ == 0)
{
lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
v___x_1870_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__7));
v___x_1871_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__9));
v___x_1872_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__11));
v___x_1873_ = l_Lean_mkIdent(v___y_1866_);
lean_inc_n(v___y_1868_, 7);
v___x_1874_ = l_Lean_Syntax_node1(v___y_1868_, v___x_1872_, v___x_1873_);
v___x_1875_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_1876_ = l_Array_append___redArg(v___x_1875_, v___y_1834_);
lean_dec(v___y_1834_);
v___x_1877_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1877_, 0, v___y_1868_);
lean_ctor_set(v___x_1877_, 1, v___x_1852_);
lean_ctor_set(v___x_1877_, 2, v___x_1876_);
v___x_1878_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__13));
v___x_1879_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14));
v___x_1880_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1880_, 0, v___y_1868_);
lean_ctor_set(v___x_1880_, 1, v___x_1879_);
v___x_1881_ = l_Lean_Syntax_node2(v___y_1868_, v___x_1878_, v___x_1880_, v___x_1854_);
v___x_1882_ = l_Lean_Syntax_node1(v___y_1868_, v___x_1852_, v___x_1881_);
v___x_1883_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__15));
v___x_1884_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1884_, 0, v___y_1868_);
lean_ctor_set(v___x_1884_, 1, v___x_1883_);
v___x_1885_ = l_Lean_Syntax_node5(v___y_1868_, v___x_1871_, v___x_1874_, v___x_1877_, v___x_1882_, v___x_1884_, v___x_1864_);
v___x_1886_ = l_Lean_Syntax_node1(v___y_1868_, v___x_1870_, v___x_1885_);
v___x_1887_ = lean_array_push(v_b_1812_, v___x_1886_);
v___x_1888_ = lean_unsigned_to_nat(1u);
v___x_1889_ = lean_nat_add(v_a_1811_, v___x_1888_);
lean_dec(v_a_1811_);
v_a_1811_ = v___x_1889_;
v_b_1812_ = v___x_1887_;
goto _start;
}
else
{
uint8_t v_tag_1892_; 
lean_dec(v___y_1866_);
lean_dec(v___x_1864_);
lean_dec(v___x_1854_);
lean_dec(v___y_1834_);
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1868_, v_tag_1892_};
return _res;
}
}
else
{
uint8_t v_tag_1893_; 
lean_dec(v___x_1864_);
lean_dec(v___x_1854_);
lean_dec(v___y_1834_);
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1893_ = 1;
struct lean_results_1 _res = {v___y_1866_, v_tag_1893_};
return _res;
}
}
else
{
uint8_t v_tag_1894_; 
lean_dec(v___x_1854_);
lean_dec(v___y_1834_);
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1894_ = 1;
struct lean_results_1 _res = {v___y_1855_, v_tag_1894_};
return _res;
}
}
else
{
uint8_t v_tag_1895_; 
lean_dec(v___y_1834_);
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1895_ = 1;
struct lean_results_1 _res = {v___y_1845_, v_tag_1895_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1832_);
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
struct lean_results_1 _res = {v___y_1834_, v___y_1835_};
return _res;
}
}
}
else
{
uint8_t v_tag_1899_; 
lean_dec_ref(v_b_1812_);
lean_dec(v_a_1811_);
lean_dec(v_className_1810_);
lean_dec_ref(v_argNames_1809_);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v___y_1826_, v_tag_1899_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___boxed(lean_object* v_upperBound_1900_, lean_object* v___x_1901_, lean_object* v_ctx_1902_, lean_object* v_argNames_1903_, lean_object* v_className_1904_, lean_object* v_a_1905_, lean_object* v_b_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
lean_object* v_res_1914_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg(v_upperBound_1900_, v___x_1901_, v_ctx_1902_, v_argNames_1903_, v_className_1904_, v_a_1905_, v_b_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_);
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec_ref(v_ctx_1902_);
lean_dec_ref(v___x_1901_);
lean_dec(v_upperBound_1900_);
return v_res_1914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkLocalInstanceLetDecls(lean_object* v_ctx_1915_, lean_object* v_className_1916_, lean_object* v_argNames_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_){
_start:
{
lean_object* v_typeInfos_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v_letDecls_1928_; 
v_typeInfos_1925_ = lean_ctor_get(v_ctx_1915_, 1);
v___x_1926_ = lean_array_get_size(v_typeInfos_1925_);
v___x_1927_ = lean_unsigned_to_nat(0u);
v_letDecls_1928_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0));
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg(v___x_1926_, v_typeInfos_1925_, v_ctx_1915_, v_argNames_1917_, v_className_1916_, v___x_1927_, v_letDecls_1928_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkLocalInstanceLetDecls___boxed(lean_object* v_ctx_1931_, lean_object* v_className_1932_, lean_object* v_argNames_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v_res_1941_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkLocalInstanceLetDecls(v_ctx_1931_, v_className_1932_, v_argNames_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v_res_1941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1941_, 0, _res.v0);
}
lean_dec(v_a_1939_);
lean_dec_ref(v_a_1938_);
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec_ref(v_a_1934_);
lean_dec_ref(v_ctx_1931_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0(lean_object* v_inst_1942_, lean_object* v_R_1943_, lean_object* v_a_1944_, lean_object* v_b_1945_){
_start:
{
lean_object* v___x_1946_; 
v___x_1946_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__0___redArg(v_a_1944_, v_b_1945_);
return v___x_1946_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1(lean_object* v_upperBound_1947_, lean_object* v___x_1948_, lean_object* v_ctx_1949_, lean_object* v_argNames_1950_, lean_object* v_className_1951_, lean_object* v_inst_1952_, lean_object* v_R_1953_, lean_object* v_a_1954_, lean_object* v_b_1955_, lean_object* v_c_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg(v_upperBound_1947_, v___x_1948_, v_ctx_1949_, v_argNames_1950_, v_className_1951_, v_a_1954_, v_b_1955_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_1966_ = _args[0];
lean_object* v___x_1967_ = _args[1];
lean_object* v_ctx_1968_ = _args[2];
lean_object* v_argNames_1969_ = _args[3];
lean_object* v_className_1970_ = _args[4];
lean_object* v_inst_1971_ = _args[5];
lean_object* v_R_1972_ = _args[6];
lean_object* v_a_1973_ = _args[7];
lean_object* v_b_1974_ = _args[8];
lean_object* v_c_1975_ = _args[9];
lean_object* v___y_1976_ = _args[10];
lean_object* v___y_1977_ = _args[11];
lean_object* v___y_1978_ = _args[12];
lean_object* v___y_1979_ = _args[13];
lean_object* v___y_1980_ = _args[14];
lean_object* v___y_1981_ = _args[15];
lean_object* v___y_1982_ = _args[16];
_start:
{
lean_object* v_res_1983_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1(v_upperBound_1966_, v___x_1967_, v_ctx_1968_, v_argNames_1969_, v_className_1970_, v_inst_1971_, v_R_1972_, v_a_1973_, v_b_1974_, v_c_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_);
v_res_1983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1983_, 0, _res.v0);
}
lean_dec(v___y_1981_);
lean_dec_ref(v___y_1980_);
lean_dec(v___y_1979_);
lean_dec_ref(v___y_1978_);
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
lean_dec_ref(v_ctx_1968_);
lean_dec_ref(v___x_1967_);
lean_dec(v_upperBound_1966_);
return v_res_1983_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg(lean_object* v_as_1997_, size_t v_i_1998_, size_t v_stop_1999_, lean_object* v_b_2000_, lean_object* v___y_2001_){
_start:
{
uint8_t v___x_2003_; 
v___x_2003_ = lean_usize_dec_eq(v_i_1998_, v_stop_1999_);
if (v___x_2003_ == 0)
{
lean_object* v_ref_2004_; size_t v___x_2005_; size_t v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v_ref_2004_ = lean_ctor_get(v___y_2001_, 2);
v___x_2005_ = ((size_t)1ULL);
v___x_2006_ = lean_usize_sub(v_i_1998_, v___x_2005_);
v___x_2007_ = lean_array_uget_borrowed(v_as_1997_, v___x_2006_);
v___x_2008_ = l_Lean_SourceInfo_fromRef(v_ref_2004_, v___x_2003_);
v___x_2009_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__0));
v___x_2010_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__1));
lean_inc_n(v___x_2008_, 4);
v___x_2011_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2008_);
lean_ctor_set(v___x_2011_, 1, v___x_2009_);
v___x_2012_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__3));
v___x_2013_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_2014_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_2015_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2008_);
lean_ctor_set(v___x_2015_, 1, v___x_2013_);
lean_ctor_set(v___x_2015_, 2, v___x_2014_);
v___x_2016_ = l_Lean_Syntax_node1(v___x_2008_, v___x_2012_, v___x_2015_);
v___x_2017_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___closed__4));
v___x_2018_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2018_, 0, v___x_2008_);
lean_ctor_set(v___x_2018_, 1, v___x_2017_);
lean_inc(v___x_2007_);
v___x_2019_ = l_Lean_Syntax_node5(v___x_2008_, v___x_2010_, v___x_2011_, v___x_2016_, v___x_2007_, v___x_2018_, v_b_2000_);
v_i_1998_ = v___x_2006_;
v_b_2000_ = v___x_2019_;
goto _start;
}
else
{
uint8_t v_tag_2022_; 
v_tag_2022_ = 0;
struct lean_results_1 _res = {v_b_2000_, v_tag_2022_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg___boxed(lean_object* v_as_2023_, lean_object* v_i_2024_, lean_object* v_stop_2025_, lean_object* v_b_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_){
_start:
{
size_t v_i_boxed_2029_; size_t v_stop_boxed_2030_; lean_object* v_res_2031_; 
v_i_boxed_2029_ = lean_unbox_usize(v_i_2024_);
lean_dec(v_i_2024_);
v_stop_boxed_2030_ = lean_unbox_usize(v_stop_2025_);
lean_dec(v_stop_2025_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg(v_as_2023_, v_i_boxed_2029_, v_stop_boxed_2030_, v_b_2026_, v___y_2027_);
v_res_2031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2031_, 0, _res.v0);
}
lean_dec_ref(v___y_2027_);
lean_dec_ref(v_as_2023_);
return v_res_2031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkLet(lean_object* v_letDecls_2032_, lean_object* v_body_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_){
_start:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; uint8_t v___x_2043_; 
v___x_2041_ = lean_array_get_size(v_letDecls_2032_);
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2043_ = lean_nat_dec_lt(v___x_2042_, v___x_2041_);
if (v___x_2043_ == 0)
{
uint8_t v_tag_2044_; 
v_tag_2044_ = 0;
struct lean_results_1 _res = {v_body_2033_, v_tag_2044_};
return _res;
}
else
{
size_t v___x_2045_; size_t v___x_2046_; 
v___x_2045_ = lean_usize_of_nat(v___x_2041_);
v___x_2046_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg(v_letDecls_2032_, v___x_2045_, v___x_2046_, v_body_2033_, v_a_2038_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkLet___boxed(lean_object* v_letDecls_2049_, lean_object* v_body_2050_, lean_object* v_a_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkLet(v_letDecls_2049_, v_body_2050_, v_a_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_, v_a_2056_);
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
lean_dec(v_a_2056_);
lean_dec_ref(v_a_2055_);
lean_dec(v_a_2054_);
lean_dec_ref(v_a_2053_);
lean_dec(v_a_2052_);
lean_dec_ref(v_a_2051_);
lean_dec_ref(v_letDecls_2049_);
return v_res_2058_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0(lean_object* v_as_2059_, size_t v_i_2060_, size_t v_stop_2061_, lean_object* v_b_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___redArg(v_as_2059_, v_i_2060_, v_stop_2061_, v_b_2062_, v___y_2067_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0___boxed(lean_object* v_as_2072_, lean_object* v_i_2073_, lean_object* v_stop_2074_, lean_object* v_b_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
size_t v_i_boxed_2083_; size_t v_stop_boxed_2084_; lean_object* v_res_2085_; 
v_i_boxed_2083_ = lean_unbox_usize(v_i_2073_);
lean_dec(v_i_2073_);
v_stop_boxed_2084_ = lean_unbox_usize(v_stop_2074_);
lean_dec(v_stop_2074_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Deriving_mkLet_spec__0(v_as_2072_, v_i_boxed_2083_, v_stop_boxed_2084_, v_b_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_);
v_res_2085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2085_, 0, _res.v0);
}
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2076_);
lean_dec_ref(v_as_2072_);
return v_res_2085_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1(lean_object* v_className_2097_, lean_object* v_name_2098_, lean_object* v___f_2099_, lean_object* v___x_2100_, lean_object* v___x_2101_, lean_object* v___x_2102_, lean_object* v___x_2103_, lean_object* v___x_2104_, lean_object* v___x_2105_, lean_object* v_b_2106_, lean_object* v_attrs_x3f_2107_, lean_object* v_____r_2108_, lean_object* v_val_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
lean_object* v___y_2117_; uint8_t v___y_2118_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstName(v_className_2097_, v_name_2098_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_);
v___y_2117_ = _res.v0;
v___y_2118_ = _res.v1;
}
if (v___y_2118_ == 0)
{
lean_object* v___x_2119_; 
lean_inc(v___y_2115_);
lean_inc_ref(v___y_2114_);
lean_inc(v___y_2113_);
lean_inc_ref(v___y_2112_);
lean_inc(v___y_2111_);
lean_inc_ref(v___y_2110_);
v___x_2119_ = lean_apply_7(v___f_2099_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, lean_box(0));
if (lean_ptr_tag(v___x_2119_) == 0)
{
lean_object* v_a_2120_; lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2176_; 
v_a_2120_ = lean_ctor_get(v___x_2119_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v___x_2119_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2122_ = v___x_2119_;
v_isShared_2123_ = v_isSharedCheck_2176_;
goto v_resetjp_2121_;
}
else
{
lean_inc(v_a_2120_);
lean_dec(v___x_2119_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2176_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___y_2132_; 
v___x_2124_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__0));
v___x_2125_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__1));
lean_inc_ref_n(v___x_2101_, 2);
lean_inc_ref_n(v___x_2100_, 2);
v___x_2126_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2125_);
v___x_2127_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__2));
v___x_2128_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2127_);
v___x_2129_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
lean_inc(v___x_2102_);
lean_inc(v_a_2120_);
v___x_2130_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2130_, 0, v_a_2120_);
lean_ctor_set(v___x_2130_, 1, v___x_2102_);
lean_ctor_set(v___x_2130_, 2, v___x_2129_);
if (lean_obj_tag(v_attrs_x3f_2107_) == 1)
{
lean_object* v_val_2173_; lean_object* v___x_2174_; 
v_val_2173_ = lean_ctor_get(v_attrs_x3f_2107_, 0);
lean_inc(v_val_2173_);
lean_dec_ref_known(v_attrs_x3f_2107_, 1);
v___x_2174_ = l_Array_mkArray1___redArg(v_val_2173_);
v___y_2132_ = v___x_2174_;
goto v___jp_2131_;
}
else
{
lean_object* v___x_2175_; 
lean_dec(v_attrs_x3f_2107_);
v___x_2175_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__9));
v___y_2132_ = v___x_2175_;
goto v___jp_2131_;
}
v___jp_2131_:
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2133_ = l_Array_append___redArg(v___x_2129_, v___y_2132_);
lean_dec_ref(v___y_2132_);
lean_inc_n(v___x_2102_, 2);
lean_inc_n(v_a_2120_, 14);
v___x_2134_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2134_, 0, v_a_2120_);
lean_ctor_set(v___x_2134_, 1, v___x_2102_);
lean_ctor_set(v___x_2134_, 2, v___x_2133_);
lean_inc_ref_n(v___x_2130_, 11);
v___x_2135_ = l_Lean_Syntax_node7(v_a_2120_, v___x_2128_, v___x_2130_, v___x_2134_, v___x_2130_, v___x_2130_, v___x_2130_, v___x_2130_, v___x_2130_);
v___x_2136_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__3));
lean_inc_ref_n(v___x_2101_, 6);
lean_inc_ref_n(v___x_2100_, 6);
v___x_2137_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2136_);
v___x_2138_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__2));
lean_inc_ref(v___x_2103_);
v___x_2139_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2103_, v___x_2138_);
v___x_2140_ = l_Lean_Syntax_node1(v_a_2120_, v___x_2139_, v___x_2130_);
v___x_2141_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2141_, 0, v_a_2120_);
lean_ctor_set(v___x_2141_, 1, v___x_2136_);
v___x_2142_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__4));
v___x_2143_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2142_);
v___x_2144_ = l_Lean_mkIdent(v___y_2117_);
v___x_2145_ = l_Lean_Syntax_node2(v_a_2120_, v___x_2143_, v___x_2144_, v___x_2130_);
v___x_2146_ = l_Lean_Syntax_node1(v_a_2120_, v___x_2102_, v___x_2145_);
v___x_2147_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__5));
v___x_2148_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2147_);
v___x_2149_ = l_Array_append___redArg(v___x_2129_, v___x_2104_);
v___x_2150_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2150_, 0, v_a_2120_);
lean_ctor_set(v___x_2150_, 1, v___x_2102_);
lean_ctor_set(v___x_2150_, 2, v___x_2149_);
v___x_2151_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__12));
v___x_2152_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2103_, v___x_2151_);
v___x_2153_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14));
v___x_2154_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2154_, 0, v_a_2120_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
v___x_2155_ = l_Lean_Syntax_node2(v_a_2120_, v___x_2152_, v___x_2154_, v___x_2105_);
v___x_2156_ = l_Lean_Syntax_node2(v_a_2120_, v___x_2148_, v___x_2150_, v___x_2155_);
v___x_2157_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__6));
v___x_2158_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2124_, v___x_2157_);
v___x_2159_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__15));
v___x_2160_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2160_, 0, v_a_2120_);
lean_ctor_set(v___x_2160_, 1, v___x_2159_);
v___x_2161_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__7));
v___x_2162_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___closed__8));
v___x_2163_ = l_Lean_Name_mkStr4(v___x_2100_, v___x_2101_, v___x_2161_, v___x_2162_);
v___x_2164_ = l_Lean_Syntax_node2(v_a_2120_, v___x_2163_, v___x_2130_, v___x_2130_);
v___x_2165_ = l_Lean_Syntax_node4(v_a_2120_, v___x_2158_, v___x_2160_, v_val_2109_, v___x_2164_, v___x_2130_);
v___x_2166_ = l_Lean_Syntax_node6(v_a_2120_, v___x_2137_, v___x_2140_, v___x_2141_, v___x_2130_, v___x_2146_, v___x_2156_, v___x_2165_);
v___x_2167_ = l_Lean_Syntax_node2(v_a_2120_, v___x_2126_, v___x_2135_, v___x_2166_);
v___x_2168_ = lean_array_push(v_b_2106_, v___x_2167_);
if (v_isShared_2123_ == 0)
{
lean_ctor_set_tag(v___x_2122_, 1);
lean_ctor_set(v___x_2122_, 0, v___x_2168_);
v___x_2170_ = v___x_2122_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2172_; 
v_reuseFailAlloc_2172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2172_, 0, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2172_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
uint8_t v_tag_2171_; 
v_tag_2171_ = 0;
struct lean_results_1 _res = {v___x_2170_, v_tag_2171_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2177_; uint8_t v_tag_2178_; 
lean_dec(v___y_2117_);
lean_dec(v_val_2109_);
lean_dec(v_attrs_x3f_2107_);
lean_dec_ref(v_b_2106_);
lean_dec(v___x_2105_);
lean_dec_ref(v___x_2103_);
lean_dec(v___x_2102_);
lean_dec_ref(v___x_2101_);
lean_dec_ref(v___x_2100_);
v_a_2177_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_a_2177_);
lean_dec_ref_known(v___x_2119_, 1);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v_a_2177_, v_tag_2178_};
return _res;
}
}
else
{
uint8_t v_tag_2179_; 
lean_dec(v_val_2109_);
lean_dec(v_attrs_x3f_2107_);
lean_dec_ref(v_b_2106_);
lean_dec(v___x_2105_);
lean_dec_ref(v___x_2103_);
lean_dec(v___x_2102_);
lean_dec_ref(v___x_2101_);
lean_dec_ref(v___x_2100_);
lean_dec_ref(v___f_2099_);
v_tag_2179_ = 1;
struct lean_results_1 _res = {v___y_2117_, v_tag_2179_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_className_2180_ = _args[0];
lean_object* v_name_2181_ = _args[1];
lean_object* v___f_2182_ = _args[2];
lean_object* v___x_2183_ = _args[3];
lean_object* v___x_2184_ = _args[4];
lean_object* v___x_2185_ = _args[5];
lean_object* v___x_2186_ = _args[6];
lean_object* v___x_2187_ = _args[7];
lean_object* v___x_2188_ = _args[8];
lean_object* v_b_2189_ = _args[9];
lean_object* v_attrs_x3f_2190_ = _args[10];
lean_object* v_____r_2191_ = _args[11];
lean_object* v_val_2192_ = _args[12];
lean_object* v___y_2193_ = _args[13];
lean_object* v___y_2194_ = _args[14];
lean_object* v___y_2195_ = _args[15];
lean_object* v___y_2196_ = _args[16];
lean_object* v___y_2197_ = _args[17];
lean_object* v___y_2198_ = _args[18];
lean_object* v___y_2199_ = _args[19];
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1(v_className_2180_, v_name_2181_, v___f_2182_, v___x_2183_, v___x_2184_, v___x_2185_, v___x_2186_, v___x_2187_, v___x_2188_, v_b_2189_, v_attrs_x3f_2190_, v_____r_2191_, v_val_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec_ref(v___x_2187_);
return v_res_2200_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0(lean_object* v_a_2201_, lean_object* v_as_2202_, size_t v_i_2203_, size_t v_stop_2204_){
_start:
{
uint8_t v___x_2205_; 
v___x_2205_ = lean_usize_dec_eq(v_i_2203_, v_stop_2204_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; uint8_t v___x_2207_; 
v___x_2206_ = lean_array_uget_borrowed(v_as_2202_, v_i_2203_);
v___x_2207_ = lean_name_eq(v_a_2201_, v___x_2206_);
if (v___x_2207_ == 0)
{
size_t v___x_2208_; size_t v___x_2209_; 
v___x_2208_ = ((size_t)1ULL);
v___x_2209_ = lean_usize_add(v_i_2203_, v___x_2208_);
v_i_2203_ = v___x_2209_;
goto _start;
}
else
{
return v___x_2207_;
}
}
else
{
uint8_t v___x_2211_; 
v___x_2211_ = 0;
return v___x_2211_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0___boxed(lean_object* v_a_2212_, lean_object* v_as_2213_, lean_object* v_i_2214_, lean_object* v_stop_2215_){
_start:
{
size_t v_i_boxed_2216_; size_t v_stop_boxed_2217_; uint8_t v_res_2218_; lean_object* v_r_2219_; 
v_i_boxed_2216_ = lean_unbox_usize(v_i_2214_);
lean_dec(v_i_2214_);
v_stop_boxed_2217_ = lean_unbox_usize(v_stop_2215_);
lean_dec(v_stop_2215_);
v_res_2218_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0(v_a_2212_, v_as_2213_, v_i_boxed_2216_, v_stop_boxed_2217_);
lean_dec_ref(v_as_2213_);
lean_dec(v_a_2212_);
v_r_2219_ = lean_box(v_res_2218_);
return v_r_2219_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0(lean_object* v_as_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2222_ = lean_unsigned_to_nat(0u);
v___x_2223_ = lean_array_get_size(v_as_2220_);
v___x_2224_ = lean_nat_dec_lt(v___x_2222_, v___x_2223_);
if (v___x_2224_ == 0)
{
return v___x_2224_;
}
else
{
size_t v___x_2225_; size_t v___x_2226_; uint8_t v___x_2227_; 
v___x_2225_ = ((size_t)0ULL);
v___x_2226_ = lean_usize_of_nat(v___x_2223_);
v___x_2227_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0_spec__0(v_a_2221_, v_as_2220_, v___x_2225_, v___x_2226_);
return v___x_2227_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0___boxed(lean_object* v_as_2228_, lean_object* v_a_2229_){
_start:
{
uint8_t v_res_2230_; lean_object* v_r_2231_; 
v_res_2230_ = l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0(v_as_2228_, v_a_2229_);
lean_dec(v_a_2229_);
lean_dec_ref(v_as_2228_);
v_r_2231_ = lean_box(v_res_2230_);
return v_r_2231_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg(lean_object* v_upperBound_2233_, lean_object* v___x_2234_, lean_object* v_typeNames_2235_, lean_object* v_ctx_2236_, lean_object* v_className_2237_, lean_object* v_attrs_x3f_2238_, uint8_t v_useAnonCtor_2239_, lean_object* v_a_2240_, lean_object* v_b_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_, lean_object* v___y_2247_){
_start:
{
lean_object* v_a_2250_; lean_object* v___y_2256_; uint8_t v___x_2263_; 
v___x_2263_ = lean_nat_dec_lt(v_a_2240_, v_upperBound_2233_);
if (v___x_2263_ == 0)
{
uint8_t v_tag_2264_; 
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_tag_2264_ = 0;
struct lean_results_1 _res = {v_b_2241_, v_tag_2264_};
return _res;
}
else
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v_toConstantVal_2267_; lean_object* v_name_2268_; uint8_t v___x_2269_; 
v___x_2265_ = l_Lean_instInhabitedInductiveVal_default;
v___x_2266_ = lean_array_get_borrowed(v___x_2265_, v___x_2234_, v_a_2240_);
v_toConstantVal_2267_ = lean_ctor_get(v___x_2266_, 0);
v_name_2268_ = lean_ctor_get(v_toConstantVal_2267_, 0);
v___x_2269_ = l_Array_contains___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__0(v_typeNames_2235_, v_name_2268_);
if (v___x_2269_ == 0)
{
v_a_2250_ = v_b_2241_;
goto v___jp_2249_;
}
else
{
lean_object* v_auxFunNames_2270_; lean_object* v___f_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___y_2274_; uint8_t v___y_2275_; 
v_auxFunNames_2270_ = lean_ctor_get(v_ctx_2236_, 2);
v___f_2271_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___closed__0));
v___x_2272_ = lean_box(0);
v___x_2273_ = lean_array_get_borrowed(v___x_2272_, v_auxFunNames_2270_, v_a_2240_);
lean_inc(v___x_2266_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames(v___x_2266_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___y_2274_ = _res.v0;
v___y_2275_ = _res.v1;
}
if (v___y_2275_ == 0)
{
lean_object* v___y_2276_; uint8_t v___y_2277_; 
lean_inc(v___y_2274_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkImplicitBinders(v___y_2274_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___y_2276_ = _res.v0;
v___y_2277_ = _res.v1;
}
if (v___y_2277_ == 0)
{
lean_object* v___y_2278_; uint8_t v___y_2279_; 
lean_inc(v___y_2274_);
lean_inc(v___x_2266_);
lean_inc(v_className_2237_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstImplicitBinders(v_className_2237_, v___x_2266_, v___y_2274_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___y_2278_ = _res.v0;
v___y_2279_ = _res.v1;
}
if (v___y_2279_ == 0)
{
lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___y_2284_; uint8_t v___y_2285_; 
v___x_2280_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__0));
v___x_2281_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__1));
v___x_2282_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__2));
v___x_2283_ = l_Array_append___redArg(v___y_2276_, v___y_2278_);
lean_dec(v___y_2278_);
lean_inc(v___x_2266_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp___redArg(v___x_2266_, v___y_2274_, v___y_2246_);
v___y_2284_ = _res.v0;
v___y_2285_ = _res.v1;
}
if (v___y_2285_ == 0)
{
lean_object* v_ref_2286_; uint8_t v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; 
v_ref_2286_ = lean_ctor_get(v___y_2246_, 2);
v___x_2287_ = 0;
v___x_2288_ = l_Lean_SourceInfo_fromRef(v_ref_2286_, v___x_2287_);
v___x_2289_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__4));
lean_inc(v_className_2237_);
v___x_2290_ = l_Lean_mkCIdent(v_className_2237_);
v___x_2291_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
lean_inc(v___x_2288_);
v___x_2292_ = l_Lean_Syntax_node1(v___x_2288_, v___x_2291_, v___y_2284_);
v___x_2293_ = l_Lean_Syntax_node2(v___x_2288_, v___x_2289_, v___x_2290_, v___x_2292_);
lean_inc(v___x_2273_);
v___x_2294_ = l_Lean_mkIdent(v___x_2273_);
if (v_useAnonCtor_2239_ == 0)
{
lean_object* v___x_2295_; lean_object* v___x_2296_; 
v___x_2295_ = lean_box(0);
lean_inc(v_attrs_x3f_2238_);
lean_inc(v_name_2268_);
lean_inc(v_className_2237_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1(v_className_2237_, v_name_2268_, v___f_2271_, v___x_2280_, v___x_2281_, v___x_2291_, v___x_2282_, v___x_2283_, v___x_2293_, v_b_2241_, v_attrs_x3f_2238_, v___x_2295_, v___x_2294_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___x_2296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2296_, 0, _res.v0);
}
lean_dec_ref(v___x_2283_);
v___y_2256_ = v___x_2296_;
goto v___jp_2255_;
}
else
{
lean_object* v___y_2297_; uint8_t v___y_2298_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___lam__0(v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___y_2297_ = _res.v0;
v___y_2298_ = _res.v1;
}
if (v___y_2298_ == 0)
{
lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; 
v___x_2299_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__1));
v___x_2300_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__2));
lean_inc_n(v___y_2297_, 3);
v___x_2301_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2301_, 0, v___y_2297_);
lean_ctor_set(v___x_2301_, 1, v___x_2300_);
v___x_2302_ = l_Lean_Syntax_node1(v___y_2297_, v___x_2291_, v___x_2294_);
v___x_2303_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__3));
v___x_2304_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2304_, 0, v___y_2297_);
lean_ctor_set(v___x_2304_, 1, v___x_2303_);
v___x_2305_ = l_Lean_Syntax_node3(v___y_2297_, v___x_2299_, v___x_2301_, v___x_2302_, v___x_2304_);
v___x_2306_ = lean_box(0);
lean_inc(v_attrs_x3f_2238_);
lean_inc(v_name_2268_);
lean_inc(v_className_2237_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___lam__1(v_className_2237_, v_name_2268_, v___f_2271_, v___x_2280_, v___x_2281_, v___x_2291_, v___x_2282_, v___x_2283_, v___x_2293_, v_b_2241_, v_attrs_x3f_2238_, v___x_2306_, v___x_2305_, v___y_2242_, v___y_2243_, v___y_2244_, v___y_2245_, v___y_2246_, v___y_2247_);
v___x_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2307_, 0, _res.v0);
}
lean_dec_ref(v___x_2283_);
v___y_2256_ = v___x_2307_;
goto v___jp_2255_;
}
else
{
uint8_t v_tag_2308_; 
lean_dec(v___x_2294_);
lean_dec(v___x_2293_);
lean_dec_ref(v___x_2283_);
lean_dec_ref(v_b_2241_);
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2297_, v_tag_2308_};
return _res;
}
}
}
else
{
uint8_t v_tag_2309_; 
lean_dec_ref(v___x_2283_);
lean_dec_ref(v_b_2241_);
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v___y_2284_, v_tag_2309_};
return _res;
}
}
else
{
uint8_t v_tag_2310_; 
lean_dec(v___y_2276_);
lean_dec(v___y_2274_);
lean_dec_ref(v_b_2241_);
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_tag_2310_ = 1;
struct lean_results_1 _res = {v___y_2278_, v_tag_2310_};
return _res;
}
}
else
{
lean_dec(v___y_2274_);
lean_dec_ref(v_b_2241_);
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
struct lean_results_1 _res = {v___y_2276_, v___y_2277_};
return _res;
}
}
else
{
uint8_t v_tag_2311_; 
lean_dec_ref(v_b_2241_);
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_tag_2311_ = 1;
struct lean_results_1 _res = {v___y_2274_, v_tag_2311_};
return _res;
}
}
}
v___jp_2249_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; 
v___x_2251_ = lean_unsigned_to_nat(1u);
v___x_2252_ = lean_nat_add(v_a_2240_, v___x_2251_);
lean_dec(v_a_2240_);
v_a_2240_ = v___x_2252_;
v_b_2241_ = v_a_2250_;
goto _start;
}
v___jp_2255_:
{
if (lean_ptr_tag(v___y_2256_) == 0)
{
lean_object* v_a_2257_; 
v_a_2257_ = lean_ctor_get(v___y_2256_, 0);
lean_inc(v_a_2257_);
lean_dec_ref_known(v___y_2256_, 1);
if (lean_obj_tag(v_a_2257_) == 0)
{
lean_object* v_a_2258_; uint8_t v_tag_2259_; 
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_a_2258_ = lean_ctor_get(v_a_2257_, 0);
lean_inc(v_a_2258_);
lean_dec_ref_known(v_a_2257_, 1);
v_tag_2259_ = 0;
struct lean_results_1 _res = {v_a_2258_, v_tag_2259_};
return _res;
}
else
{
lean_object* v_a_2260_; 
v_a_2260_ = lean_ctor_get(v_a_2257_, 0);
lean_inc(v_a_2260_);
lean_dec_ref_known(v_a_2257_, 1);
v_a_2250_ = v_a_2260_;
goto v___jp_2249_;
}
}
else
{
lean_object* v_a_2261_; uint8_t v_tag_2262_; 
lean_dec(v_a_2240_);
lean_dec(v_attrs_x3f_2238_);
lean_dec(v_className_2237_);
v_a_2261_ = lean_ctor_get(v___y_2256_, 0);
lean_inc(v_a_2261_);
lean_dec_ref_known(v___y_2256_, 1);
v_tag_2262_ = 1;
struct lean_results_1 _res = {v_a_2261_, v_tag_2262_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg___boxed(lean_object* v_upperBound_2312_, lean_object* v___x_2313_, lean_object* v_typeNames_2314_, lean_object* v_ctx_2315_, lean_object* v_className_2316_, lean_object* v_attrs_x3f_2317_, lean_object* v_useAnonCtor_2318_, lean_object* v_a_2319_, lean_object* v_b_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
uint8_t v_useAnonCtor_boxed_2328_; lean_object* v_res_2329_; 
v_useAnonCtor_boxed_2328_ = lean_unbox(v_useAnonCtor_2318_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg(v_upperBound_2312_, v___x_2313_, v_typeNames_2314_, v_ctx_2315_, v_className_2316_, v_attrs_x3f_2317_, v_useAnonCtor_boxed_2328_, v_a_2319_, v_b_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_);
v_res_2329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2329_, 0, _res.v0);
}
lean_dec(v___y_2326_);
lean_dec_ref(v___y_2325_);
lean_dec(v___y_2324_);
lean_dec_ref(v___y_2323_);
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
lean_dec_ref(v_ctx_2315_);
lean_dec_ref(v_typeNames_2314_);
lean_dec_ref(v___x_2313_);
lean_dec(v_upperBound_2312_);
return v_res_2329_;
}
}
static lean_object* _init_l_Lean_Elab_Deriving_mkInstanceCmds___closed__4(void){
_start:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstanceCmds___closed__3));
v___x_2339_ = l_String_toRawSubstring_x27(v___x_2338_);
return v___x_2339_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkInstanceCmds(lean_object* v_ctx_2342_, lean_object* v_className_2343_, lean_object* v_typeNames_2344_, uint8_t v_useAnonCtor_2345_, uint8_t v_methodSpecs_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_){
_start:
{
lean_object* v_attrs_x3f_2355_; lean_object* v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; 
if (v_methodSpecs_2346_ == 0)
{
goto v___jp_2368_;
}
else
{
uint8_t v_usePartial_2370_; 
v_usePartial_2370_ = lean_ctor_get_uint8(v_ctx_2342_, sizeof(void*)*3);
if (v_usePartial_2370_ == 0)
{
lean_object* v_toCold_2371_; lean_object* v_ref_2372_; lean_object* v_quotContext_2373_; lean_object* v_currMacroScope_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; 
v_toCold_2371_ = lean_ctor_get(v_a_2351_, 0);
v_ref_2372_ = lean_ctor_get(v_a_2351_, 2);
v_quotContext_2373_ = lean_ctor_get(v_toCold_2371_, 8);
v_currMacroScope_2374_ = lean_ctor_get(v_toCold_2371_, 9);
v___x_2375_ = l_Lean_SourceInfo_fromRef(v_ref_2372_, v_usePartial_2370_);
v___x_2376_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstanceCmds___closed__1));
v___x_2377_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstanceCmds___closed__2));
lean_inc_n(v___x_2375_, 8);
v___x_2378_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2378_, 0, v___x_2375_);
lean_ctor_set(v___x_2378_, 1, v___x_2377_);
v___x_2379_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_2380_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__1));
v___x_2381_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__3));
v___x_2382_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_2383_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2383_, 0, v___x_2375_);
lean_ctor_set(v___x_2383_, 1, v___x_2379_);
lean_ctor_set(v___x_2383_, 2, v___x_2382_);
lean_inc_ref(v___x_2383_);
v___x_2384_ = l_Lean_Syntax_node1(v___x_2375_, v___x_2381_, v___x_2383_);
v___x_2385_ = ((lean_object*)(l_List_filterTR_loop___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__4___closed__6));
v___x_2386_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInstanceCmds___closed__4, &l_Lean_Elab_Deriving_mkInstanceCmds___closed__4_once, _init_l_Lean_Elab_Deriving_mkInstanceCmds___closed__4);
v___x_2387_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstanceCmds___closed__5));
lean_inc(v_currMacroScope_2374_);
lean_inc(v_quotContext_2373_);
v___x_2388_ = l_Lean_addMacroScope(v_quotContext_2373_, v___x_2387_, v_currMacroScope_2374_);
v___x_2389_ = lean_box(0);
v___x_2390_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_2390_, 0, v___x_2375_);
lean_ctor_set(v___x_2390_, 1, v___x_2386_);
lean_ctor_set(v___x_2390_, 2, v___x_2388_);
lean_ctor_set(v___x_2390_, 3, v___x_2389_);
v___x_2391_ = l_Lean_Syntax_node2(v___x_2375_, v___x_2385_, v___x_2390_, v___x_2383_);
v___x_2392_ = l_Lean_Syntax_node2(v___x_2375_, v___x_2380_, v___x_2384_, v___x_2391_);
v___x_2393_ = l_Lean_Syntax_node1(v___x_2375_, v___x_2379_, v___x_2392_);
v___x_2394_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstImplicitBinders_spec__0___redArg___closed__3));
v___x_2395_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2395_, 0, v___x_2375_);
lean_ctor_set(v___x_2395_, 1, v___x_2394_);
v___x_2396_ = l_Lean_Syntax_node3(v___x_2375_, v___x_2376_, v___x_2378_, v___x_2393_, v___x_2395_);
v___x_2397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
v_attrs_x3f_2355_ = v___x_2397_;
v___y_2356_ = v_a_2347_;
v___y_2357_ = v_a_2348_;
v___y_2358_ = v_a_2349_;
v___y_2359_ = v_a_2350_;
v___y_2360_ = v_a_2351_;
v___y_2361_ = v_a_2352_;
goto v___jp_2354_;
}
else
{
goto v___jp_2368_;
}
}
v___jp_2354_:
{
lean_object* v_typeInfos_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v_instances_2365_; 
v_typeInfos_2362_ = lean_ctor_get(v_ctx_2342_, 1);
v___x_2363_ = lean_array_get_size(v_typeInfos_2362_);
v___x_2364_ = lean_unsigned_to_nat(0u);
v_instances_2365_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0));
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg(v___x_2363_, v_typeInfos_2362_, v_typeNames_2344_, v_ctx_2342_, v_className_2343_, v_attrs_x3f_2355_, v_useAnonCtor_2345_, v___x_2364_, v_instances_2365_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
}
v___jp_2368_:
{
lean_object* v___x_2369_; 
v___x_2369_ = lean_box(0);
v_attrs_x3f_2355_ = v___x_2369_;
v___y_2356_ = v_a_2347_;
v___y_2357_ = v_a_2348_;
v___y_2358_ = v_a_2349_;
v___y_2359_ = v_a_2350_;
v___y_2360_ = v_a_2351_;
v___y_2361_ = v_a_2352_;
goto v___jp_2354_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkInstanceCmds___boxed(lean_object* v_ctx_2398_, lean_object* v_className_2399_, lean_object* v_typeNames_2400_, lean_object* v_useAnonCtor_2401_, lean_object* v_methodSpecs_2402_, lean_object* v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
uint8_t v_useAnonCtor_boxed_2410_; uint8_t v_methodSpecs_boxed_2411_; lean_object* v_res_2412_; 
v_useAnonCtor_boxed_2410_ = lean_unbox(v_useAnonCtor_2401_);
v_methodSpecs_boxed_2411_ = lean_unbox(v_methodSpecs_2402_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstanceCmds(v_ctx_2398_, v_className_2399_, v_typeNames_2400_, v_useAnonCtor_boxed_2410_, v_methodSpecs_boxed_2411_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_);
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
lean_dec(v_a_2408_);
lean_dec_ref(v_a_2407_);
lean_dec(v_a_2406_);
lean_dec_ref(v_a_2405_);
lean_dec(v_a_2404_);
lean_dec_ref(v_a_2403_);
lean_dec_ref(v_typeNames_2400_);
lean_dec_ref(v_ctx_2398_);
return v_res_2412_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1(lean_object* v_upperBound_2413_, lean_object* v___x_2414_, lean_object* v_typeNames_2415_, lean_object* v_ctx_2416_, lean_object* v_className_2417_, lean_object* v_attrs_x3f_2418_, uint8_t v_useAnonCtor_2419_, lean_object* v_inst_2420_, lean_object* v_R_2421_, lean_object* v_a_2422_, lean_object* v_b_2423_, lean_object* v_c_2424_, lean_object* v___y_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___redArg(v_upperBound_2413_, v___x_2414_, v_typeNames_2415_, v_ctx_2416_, v_className_2417_, v_attrs_x3f_2418_, v_useAnonCtor_2419_, v_a_2422_, v_b_2423_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1___boxed(lean_object** _args){
lean_object* v_upperBound_2434_ = _args[0];
lean_object* v___x_2435_ = _args[1];
lean_object* v_typeNames_2436_ = _args[2];
lean_object* v_ctx_2437_ = _args[3];
lean_object* v_className_2438_ = _args[4];
lean_object* v_attrs_x3f_2439_ = _args[5];
lean_object* v_useAnonCtor_2440_ = _args[6];
lean_object* v_inst_2441_ = _args[7];
lean_object* v_R_2442_ = _args[8];
lean_object* v_a_2443_ = _args[9];
lean_object* v_b_2444_ = _args[10];
lean_object* v_c_2445_ = _args[11];
lean_object* v___y_2446_ = _args[12];
lean_object* v___y_2447_ = _args[13];
lean_object* v___y_2448_ = _args[14];
lean_object* v___y_2449_ = _args[15];
lean_object* v___y_2450_ = _args[16];
lean_object* v___y_2451_ = _args[17];
lean_object* v___y_2452_ = _args[18];
_start:
{
uint8_t v_useAnonCtor_boxed_2453_; lean_object* v_res_2454_; 
v_useAnonCtor_boxed_2453_ = lean_unbox(v_useAnonCtor_2440_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkInstanceCmds_spec__1(v_upperBound_2434_, v___x_2435_, v_typeNames_2436_, v_ctx_2437_, v_className_2438_, v_attrs_x3f_2439_, v_useAnonCtor_boxed_2453_, v_inst_2441_, v_R_2442_, v_a_2443_, v_b_2444_, v_c_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_);
v_res_2454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2454_, 0, _res.v0);
}
lean_dec(v___y_2451_);
lean_dec_ref(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec_ref(v___y_2448_);
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec_ref(v_ctx_2437_);
lean_dec_ref(v_typeNames_2436_);
lean_dec_ref(v___x_2435_);
lean_dec(v_upperBound_2434_);
return v_res_2454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1(lean_object* v_msgData_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_){
_start:
{
lean_object* v___x_2459_; lean_object* v_toCold_2460_; lean_object* v_env_2461_; lean_object* v_options_2462_; uint8_t v___x_2463_; lean_object* v_env_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2470_; uint8_t v_tag_2471_; 
v___x_2459_ = lean_st_ref_get(v___y_2457_);
v_toCold_2460_ = lean_ctor_get(v___y_2456_, 0);
v_env_2461_ = lean_ctor_get(v___x_2459_, 0);
lean_inc_ref(v_env_2461_);
lean_dec(v___x_2459_);
v_options_2462_ = lean_ctor_get(v_toCold_2460_, 2);
v___x_2463_ = 0;
v_env_2464_ = l_Lean_Environment_setRecordingDeps(v_env_2461_, v___x_2463_);
v___x_2465_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__2);
v___x_2466_ = lean_unsigned_to_nat(32u);
v___x_2467_ = lean_mk_empty_array_with_capacity(v___x_2466_);
lean_dec_ref(v___x_2467_);
v___x_2468_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__6_spec__6___redArg___closed__5);
lean_inc_ref(v_options_2462_);
v___x_2469_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2469_, 0, v_env_2464_);
lean_ctor_set(v___x_2469_, 1, v___x_2465_);
lean_ctor_set(v___x_2469_, 2, v___x_2468_);
lean_ctor_set(v___x_2469_, 3, v_options_2462_);
v___x_2470_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2470_, 0, v___x_2469_);
lean_ctor_set(v___x_2470_, 1, v_msgData_2455_);
v_tag_2471_ = 0;
struct lean_results_1 _res = {v___x_2470_, v_tag_2471_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_){
_start:
{
lean_object* v_res_2476_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1(v_msgData_2472_, v___y_2473_, v___y_2474_);
v_res_2476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2476_, 0, _res.v0);
}
lean_dec(v___y_2474_);
lean_dec_ref(v___y_2473_);
return v_res_2476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg(lean_object* v_msg_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_){
_start:
{
lean_object* v_ref_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; lean_object* v___x_2484_; uint8_t v_tag_2485_; 
v_ref_2481_ = lean_ctor_get(v___y_2478_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0_spec__1(v_msg_2477_, v___y_2478_, v___y_2479_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
lean_inc(v_ref_2481_);
v___x_2484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2484_, 0, v_ref_2481_);
lean_ctor_set(v___x_2484_, 1, v___y_2482_);
v_tag_2485_ = 1;
struct lean_results_1 _res = {v___x_2484_, v_tag_2485_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg___boxed(lean_object* v_msg_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
lean_object* v_res_2490_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg(v_msg_2486_, v___y_2487_, v___y_2488_);
v_res_2490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2490_, 0, _res.v0);
}
lean_dec(v___y_2488_);
lean_dec_ref(v___y_2487_);
return v_res_2490_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0(lean_object* v_constName_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v___x_2495_; lean_object* v_env_2496_; lean_object* v___x_2497_; 
v___x_2495_ = lean_st_ref_get(v___y_2493_);
v_env_2496_ = lean_ctor_get(v___x_2495_, 0);
lean_inc_ref(v_env_2496_);
lean_dec(v___x_2495_);
v___x_2497_ = l_Lean_isInductiveCore_x3f(v_env_2496_, v_constName_2491_);
lean_dec_ref(v_env_2496_);
if (!lean_is_scalar(v___x_2497_))
{
lean_object* v_val_2506_; uint8_t v_tag_2507_; 
lean_dec(v_constName_2491_);
v_val_2506_ = lean_ctor_get(v___x_2497_, 0);
lean_inc(v_val_2506_);
lean_dec_ref_known(v___x_2497_, 1);
v_tag_2507_ = 0;
struct lean_results_1 _res = {v_val_2506_, v_tag_2507_};
return _res;
}
else
{
lean_object* v___x_2498_; uint8_t v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2498_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__1);
v___x_2499_ = 0;
v___x_2500_ = l_Lean_MessageData_ofConstName(v_constName_2491_, v___x_2499_);
v___x_2501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2501_, 0, v___x_2498_);
lean_ctor_set(v___x_2501_, 1, v___x_2500_);
v___x_2502_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_withoutExposeFromCtors_spec__1___closed__3);
v___x_2503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2501_);
lean_ctor_set(v___x_2503_, 1, v___x_2502_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg(v___x_2503_, v___y_2492_, v___y_2493_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0___boxed(lean_object* v_constName_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_){
_start:
{
lean_object* v_res_2512_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0(v_constName_2508_, v___y_2509_, v___y_2510_);
v_res_2512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2512_, 0, _res.v0);
}
lean_dec(v___y_2510_);
lean_dec_ref(v___y_2509_);
return v_res_2512_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1(lean_object* v_as_2513_, size_t v_sz_2514_, size_t v_i_2515_, lean_object* v_b_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_a_2521_; uint8_t v___x_2526_; 
v___x_2526_ = lean_usize_dec_lt(v_i_2515_, v_sz_2514_);
if (v___x_2526_ == 0)
{
uint8_t v_tag_2527_; 
v_tag_2527_ = 0;
struct lean_results_1 _res = {v_b_2516_, v_tag_2527_};
return _res;
}
else
{
lean_object* v_fst_2528_; lean_object* v_snd_2529_; lean_object* v___x_2531_; uint8_t v_isShared_2532_; uint8_t v_isSharedCheck_2562_; 
v_fst_2528_ = lean_ctor_get(v_b_2516_, 0);
v_snd_2529_ = lean_ctor_get(v_b_2516_, 1);
v_isSharedCheck_2562_ = !lean_is_exclusive(v_b_2516_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2531_ = v_b_2516_;
v_isShared_2532_ = v_isSharedCheck_2562_;
goto v_resetjp_2530_;
}
else
{
lean_inc(v_snd_2529_);
lean_inc(v_fst_2528_);
lean_dec(v_b_2516_);
v___x_2531_ = lean_box(0);
v_isShared_2532_ = v_isSharedCheck_2562_;
goto v_resetjp_2530_;
}
v_resetjp_2530_:
{
lean_object* v___x_2533_; lean_object* v_a_2534_; lean_object* v___y_2535_; uint8_t v___y_2536_; 
v___x_2533_ = lean_box(0);
v_a_2534_ = lean_array_uget_borrowed(v_as_2513_, v_i_2515_);
lean_inc(v_a_2534_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0(v_a_2534_, v___y_2517_, v___y_2518_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
lean_object* v___y_2538_; lean_object* v_all_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; 
v_all_2542_ = lean_ctor_get(v___y_2535_, 3);
lean_inc(v_all_2542_);
lean_dec(v___y_2535_);
v___x_2543_ = l_List_head_x21___redArg(v___x_2533_, v_all_2542_);
lean_dec(v_all_2542_);
v___x_2544_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_snd_2529_, v___x_2543_);
if (lean_obj_tag(v___x_2544_) == 1)
{
lean_object* v_val_2545_; lean_object* v___x_2546_; uint8_t v___x_2547_; 
lean_dec(v___x_2543_);
v_val_2545_ = lean_ctor_get(v___x_2544_, 0);
lean_inc(v_val_2545_);
lean_dec_ref_known(v___x_2544_, 1);
v___x_2546_ = lean_array_get_size(v_fst_2528_);
v___x_2547_ = lean_nat_dec_lt(v_val_2545_, v___x_2546_);
if (v___x_2547_ == 0)
{
lean_dec(v_val_2545_);
v___y_2538_ = v_fst_2528_;
goto v___jp_2537_;
}
else
{
lean_object* v_xs_2548_; lean_object* v_v_2549_; lean_object* v___x_2550_; lean_object* v_xs_x27_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; 
v_xs_2548_ = lean_ensure_exclusive_array(v_fst_2528_);
v_v_2549_ = lean_array_fget_borrowed(v_xs_2548_, v_val_2545_);
v___x_2550_ = lean_box(0);
v_xs_x27_2551_ = lean_array_fset_exclusive_no_dec(v_xs_2548_, v_val_2545_, v___x_2550_);
lean_inc(v_a_2534_);
v___x_2552_ = lean_array_push(v_v_2549_, v_a_2534_);
v___x_2553_ = lean_array_fset(v_xs_x27_2551_, v_val_2545_, v___x_2552_);
lean_dec(v_val_2545_);
v___y_2538_ = v___x_2553_;
goto v___jp_2537_;
}
}
else
{
lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; 
lean_dec(v___x_2544_);
lean_del_object(v___x_2531_);
v___x_2554_ = lean_array_get_size(v_fst_2528_);
v___x_2555_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v___x_2543_, v___x_2554_, v_snd_2529_);
v___x_2556_ = lean_unsigned_to_nat(1u);
v___x_2557_ = lean_mk_empty_array_with_capacity(v___x_2556_);
lean_inc(v_a_2534_);
v___x_2558_ = lean_array_push(v___x_2557_, v_a_2534_);
v___x_2559_ = lean_array_push(v_fst_2528_, v___x_2558_);
v___x_2560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
lean_ctor_set(v___x_2560_, 1, v___x_2555_);
v_a_2521_ = v___x_2560_;
goto v___jp_2520_;
}
v___jp_2537_:
{
lean_object* v___x_2540_; 
if (v_isShared_2532_ == 0)
{
lean_ctor_set(v___x_2531_, 0, v___y_2538_);
v___x_2540_ = v___x_2531_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v___y_2538_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_snd_2529_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
v_a_2521_ = v___x_2540_;
goto v___jp_2520_;
}
}
}
else
{
uint8_t v_tag_2561_; 
lean_del_object(v___x_2531_);
lean_dec(v_snd_2529_);
lean_dec(v_fst_2528_);
v_tag_2561_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2561_};
return _res;
}
}
}
v___jp_2520_:
{
size_t v___x_2522_; size_t v___x_2523_; 
v___x_2522_ = ((size_t)1ULL);
v___x_2523_ = lean_usize_add(v_i_2515_, v___x_2522_);
v_i_2515_ = v___x_2523_;
v_b_2516_ = v_a_2521_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1___boxed(lean_object* v_as_2563_, lean_object* v_sz_2564_, lean_object* v_i_2565_, lean_object* v_b_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_){
_start:
{
size_t v_sz_boxed_2570_; size_t v_i_boxed_2571_; lean_object* v_res_2572_; 
v_sz_boxed_2570_ = lean_unbox_usize(v_sz_2564_);
lean_dec(v_sz_2564_);
v_i_boxed_2571_ = lean_unbox_usize(v_i_2565_);
lean_dec(v_i_2565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1(v_as_2563_, v_sz_boxed_2570_, v_i_boxed_2571_, v_b_2566_, v___y_2567_, v___y_2568_);
v_res_2572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2572_, 0, _res.v0);
}
lean_dec(v___y_2568_);
lean_dec_ref(v___y_2567_);
lean_dec_ref(v_as_2563_);
return v_res_2572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_groupByMutualBlock(lean_object* v_declNames_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_){
_start:
{
lean_object* v___x_2582_; size_t v_sz_2583_; size_t v___x_2584_; lean_object* v___y_2585_; uint8_t v___y_2586_; 
v___x_2582_ = ((lean_object*)(l_Lean_Elab_Deriving_groupByMutualBlock___closed__1));
v_sz_2583_ = lean_array_size(v_declNames_2578_);
v___x_2584_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__1(v_declNames_2578_, v_sz_2583_, v___x_2584_, v___x_2582_, v_a_2579_, v_a_2580_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v_fst_2587_; uint8_t v_tag_2588_; 
v_fst_2587_ = lean_ctor_get(v___y_2585_, 0);
lean_inc(v_fst_2587_);
lean_dec(v___y_2585_);
v_tag_2588_ = 0;
struct lean_results_1 _res = {v_fst_2587_, v_tag_2588_};
return _res;
}
else
{
uint8_t v_tag_2589_; 
v_tag_2589_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2589_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_groupByMutualBlock___boxed(lean_object* v_declNames_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_){
_start:
{
lean_object* v_res_2594_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_groupByMutualBlock(v_declNames_2590_, v_a_2591_, v_a_2592_);
v_res_2594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2594_, 0, _res.v0);
}
lean_dec(v_a_2592_);
lean_dec_ref(v_a_2591_);
lean_dec_ref(v_declNames_2590_);
return v_res_2594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0(lean_object* v_00_u03b1_2595_, lean_object* v_msg_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___redArg(v_msg_2596_, v___y_2597_, v___y_2598_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2602_, lean_object* v_msg_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_){
_start:
{
lean_object* v_res_2607_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00Lean_Elab_Deriving_groupByMutualBlock_spec__0_spec__0(v_00_u03b1_2602_, v_msg_2603_, v___y_2604_, v___y_2605_);
v_res_2607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2607_, 0, _res.v0);
}
lean_dec(v___y_2605_);
lean_dec_ref(v___y_2604_);
return v_res_2607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscr___redArg(lean_object* v_varName_2614_, lean_object* v_a_2615_){
_start:
{
lean_object* v_ref_2617_; uint8_t v___x_2618_; lean_object* v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; uint8_t v_tag_2626_; 
v_ref_2617_ = lean_ctor_get(v_a_2615_, 2);
v___x_2618_ = 0;
v___x_2619_ = l_Lean_SourceInfo_fromRef(v_ref_2617_, v___x_2618_);
v___x_2620_ = ((lean_object*)(l_Lean_Elab_Deriving_mkDiscr___redArg___closed__1));
v___x_2621_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_2622_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
lean_inc(v___x_2619_);
v___x_2623_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2623_, 0, v___x_2619_);
lean_ctor_set(v___x_2623_, 1, v___x_2621_);
lean_ctor_set(v___x_2623_, 2, v___x_2622_);
v___x_2624_ = l_Lean_mkIdent(v_varName_2614_);
v___x_2625_ = l_Lean_Syntax_node2(v___x_2619_, v___x_2620_, v___x_2623_, v___x_2624_);
v_tag_2626_ = 0;
struct lean_results_1 _res = {v___x_2625_, v_tag_2626_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscr___redArg___boxed(lean_object* v_varName_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_){
_start:
{
lean_object* v_res_2630_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkDiscr___redArg(v_varName_2627_, v_a_2628_);
v_res_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2630_, 0, _res.v0);
}
lean_dec_ref(v_a_2628_);
return v_res_2630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscr(lean_object* v_varName_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
return l_Lean_Elab_Deriving_mkDiscr___redArg(v_varName_2631_, v_a_2636_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscr___boxed(lean_object* v_varName_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_){
_start:
{
lean_object* v_res_2649_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkDiscr(v_varName_2641_, v_a_2642_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_, v_a_2647_);
v_res_2649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2649_, 0, _res.v0);
}
lean_dec(v_a_2647_);
lean_dec_ref(v_a_2646_);
lean_dec(v_a_2645_);
lean_dec_ref(v_a_2644_);
lean_dec(v_a_2643_);
lean_dec_ref(v_a_2642_);
return v_res_2649_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg(lean_object* v_upperBound_2653_, lean_object* v_a_2654_, lean_object* v_b_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_){
_start:
{
uint8_t v___x_2659_; 
v___x_2659_ = lean_nat_dec_lt(v_a_2654_, v_upperBound_2653_);
if (v___x_2659_ == 0)
{
uint8_t v_tag_2660_; 
lean_dec(v_a_2654_);
v_tag_2660_ = 0;
struct lean_results_1 _res = {v_b_2655_, v_tag_2660_};
return _res;
}
else
{
lean_object* v___x_2661_; lean_object* v___y_2662_; uint8_t v___y_2663_; 
v___x_2661_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___closed__1));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_2661_, v___y_2656_, v___y_2657_);
v___y_2662_ = _res.v0;
v___y_2663_ = _res.v1;
}
if (v___y_2663_ == 0)
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; 
v___x_2664_ = lean_array_push(v_b_2655_, v___y_2662_);
v___x_2665_ = lean_unsigned_to_nat(1u);
v___x_2666_ = lean_nat_add(v_a_2654_, v___x_2665_);
lean_dec(v_a_2654_);
v_a_2654_ = v___x_2666_;
v_b_2655_ = v___x_2664_;
goto _start;
}
else
{
uint8_t v_tag_2669_; 
lean_dec_ref(v_b_2655_);
lean_dec(v_a_2654_);
v_tag_2669_ = 1;
struct lean_results_1 _res = {v___y_2662_, v_tag_2669_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg___boxed(lean_object* v_upperBound_2670_, lean_object* v_a_2671_, lean_object* v_b_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_){
_start:
{
lean_object* v_res_2676_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg(v_upperBound_2670_, v_a_2671_, v_b_2672_, v___y_2673_, v___y_2674_);
v_res_2676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2676_, 0, _res.v0);
}
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2673_);
lean_dec(v_upperBound_2670_);
return v_res_2676_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg(lean_object* v_a_2685_, size_t v_sz_2686_, size_t v_i_2687_, lean_object* v_bs_2688_, lean_object* v___y_2689_){
_start:
{
uint8_t v___x_2691_; 
v___x_2691_ = lean_usize_dec_lt(v_i_2687_, v_sz_2686_);
if (v___x_2691_ == 0)
{
uint8_t v_tag_2692_; 
lean_dec(v_a_2685_);
v_tag_2692_ = 0;
struct lean_results_1 _res = {v_bs_2688_, v_tag_2692_};
return _res;
}
else
{
lean_object* v_ref_2693_; lean_object* v_v_2694_; lean_object* v___x_2695_; lean_object* v_bs_x27_2696_; uint8_t v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; size_t v___x_2713_; size_t v___x_2714_; lean_object* v___x_2715_; 
v_ref_2693_ = lean_ctor_get(v___y_2689_, 2);
v_v_2694_ = lean_array_uget(v_bs_2688_, v_i_2687_);
v___x_2695_ = lean_unsigned_to_nat(0u);
v_bs_x27_2696_ = lean_array_uset(v_bs_2688_, v_i_2687_, v___x_2695_);
v___x_2697_ = 0;
v___x_2698_ = l_Lean_SourceInfo_fromRef(v_ref_2693_, v___x_2697_);
v___x_2699_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__1));
v___x_2700_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__2));
lean_inc_n(v___x_2698_, 6);
v___x_2701_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2698_);
lean_ctor_set(v___x_2701_, 1, v___x_2700_);
v___x_2702_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__9));
v___x_2703_ = l_Lean_mkIdent(v_v_2694_);
v___x_2704_ = l_Lean_Syntax_node1(v___x_2698_, v___x_2702_, v___x_2703_);
v___x_2705_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkLocalInstanceLetDecls_spec__1___redArg___closed__14));
v___x_2706_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2698_);
lean_ctor_set(v___x_2706_, 1, v___x_2705_);
lean_inc(v_a_2685_);
v___x_2707_ = l_Lean_Syntax_node2(v___x_2698_, v___x_2702_, v___x_2706_, v_a_2685_);
v___x_2708_ = lean_obj_once(&l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10, &l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10_once, _init_l_Lean_Elab_Deriving_mkInductiveApp___redArg___closed__10);
v___x_2709_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2698_);
lean_ctor_set(v___x_2709_, 1, v___x_2702_);
lean_ctor_set(v___x_2709_, 2, v___x_2708_);
v___x_2710_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___closed__3));
v___x_2711_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2698_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
v___x_2712_ = l_Lean_Syntax_node5(v___x_2698_, v___x_2699_, v___x_2701_, v___x_2704_, v___x_2707_, v___x_2709_, v___x_2711_);
v___x_2713_ = ((size_t)1ULL);
v___x_2714_ = lean_usize_add(v_i_2687_, v___x_2713_);
v___x_2715_ = lean_array_uset(v_bs_x27_2696_, v_i_2687_, v___x_2712_);
v_i_2687_ = v___x_2714_;
v_bs_2688_ = v___x_2715_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg___boxed(lean_object* v_a_2718_, lean_object* v_sz_2719_, lean_object* v_i_2720_, lean_object* v_bs_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
size_t v_sz_boxed_2724_; size_t v_i_boxed_2725_; lean_object* v_res_2726_; 
v_sz_boxed_2724_ = lean_unbox_usize(v_sz_2719_);
lean_dec(v_sz_2719_);
v_i_boxed_2725_ = lean_unbox_usize(v_i_2720_);
lean_dec(v_i_2720_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg(v_a_2718_, v_sz_boxed_2724_, v_i_boxed_2725_, v_bs_2721_, v___y_2722_);
v_res_2726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2726_, 0, _res.v0);
}
lean_dec_ref(v___y_2722_);
return v_res_2726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkHeader(lean_object* v_className_2727_, lean_object* v_arity_2728_, lean_object* v_indVal_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_){
_start:
{
lean_object* v___y_2737_; uint8_t v___y_2738_; 
lean_inc_ref(v_indVal_2729_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductArgNames(v_indVal_2729_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
v___y_2737_ = _res.v0;
v___y_2738_ = _res.v1;
}
if (v___y_2738_ == 0)
{
lean_object* v___y_2739_; uint8_t v___y_2740_; 
lean_inc(v___y_2737_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkImplicitBinders(v___y_2737_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
v___y_2739_ = _res.v0;
v___y_2740_ = _res.v1;
}
if (v___y_2740_ == 0)
{
lean_object* v___y_2741_; uint8_t v___y_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___y_2745_; uint8_t v___y_2746_; 
lean_inc(v___y_2737_);
lean_inc_ref(v_indVal_2729_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInductiveApp___redArg(v_indVal_2729_, v___y_2737_, v_a_2734_);
v___y_2741_ = _res.v0;
v___y_2742_ = _res.v1;
}
v___x_2743_ = lean_unsigned_to_nat(0u);
v___x_2744_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInductArgNames___lam__0___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg(v_arity_2728_, v___x_2743_, v___x_2744_, v_a_2734_, v_a_2735_);
v___y_2745_ = _res.v0;
v___y_2746_ = _res.v1;
}
if (v___y_2746_ == 0)
{
lean_object* v___y_2747_; uint8_t v___y_2748_; 
lean_inc(v___y_2737_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkInstImplicitBinders(v_className_2727_, v_indVal_2729_, v___y_2737_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
v___y_2747_ = _res.v0;
v___y_2748_ = _res.v1;
}
if (v___y_2748_ == 0)
{
lean_object* v___x_2749_; size_t v_sz_2750_; size_t v___x_2751_; lean_object* v___y_2752_; uint8_t v___y_2753_; 
v___x_2749_ = l_Array_append___redArg(v___y_2739_, v___y_2747_);
lean_dec(v___y_2747_);
v_sz_2750_ = lean_array_size(v___y_2745_);
v___x_2751_ = ((size_t)0ULL);
lean_inc(v___y_2745_);
lean_inc(v___y_2741_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg(v___y_2741_, v_sz_2750_, v___x_2751_, v___y_2745_, v_a_2734_);
v___y_2752_ = _res.v0;
v___y_2753_ = _res.v1;
}
if (v___y_2753_ == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2755_; uint8_t v_tag_2756_; 
v___x_2754_ = l_Array_append___redArg(v___x_2749_, v___y_2752_);
lean_dec(v___y_2752_);
v___x_2755_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2754_);
lean_ctor_set(v___x_2755_, 1, v___y_2737_);
lean_ctor_set(v___x_2755_, 2, v___y_2745_);
lean_ctor_set(v___x_2755_, 3, v___y_2741_);
v_tag_2756_ = 0;
struct lean_results_1 _res = {v___x_2755_, v_tag_2756_};
return _res;
}
else
{
uint8_t v_tag_2757_; 
lean_dec_ref(v___x_2749_);
lean_dec(v___y_2745_);
lean_dec(v___y_2741_);
lean_dec(v___y_2737_);
v_tag_2757_ = 1;
struct lean_results_1 _res = {v___y_2752_, v_tag_2757_};
return _res;
}
}
else
{
uint8_t v_tag_2758_; 
lean_dec(v___y_2745_);
lean_dec(v___y_2741_);
lean_dec(v___y_2739_);
lean_dec(v___y_2737_);
v_tag_2758_ = 1;
struct lean_results_1 _res = {v___y_2747_, v_tag_2758_};
return _res;
}
}
else
{
uint8_t v_tag_2759_; 
lean_dec(v___y_2741_);
lean_dec(v___y_2739_);
lean_dec(v___y_2737_);
lean_dec_ref(v_indVal_2729_);
lean_dec(v_className_2727_);
v_tag_2759_ = 1;
struct lean_results_1 _res = {v___y_2745_, v_tag_2759_};
return _res;
}
}
else
{
uint8_t v_tag_2760_; 
lean_dec(v___y_2737_);
lean_dec_ref(v_indVal_2729_);
lean_dec(v_className_2727_);
v_tag_2760_ = 1;
struct lean_results_1 _res = {v___y_2739_, v_tag_2760_};
return _res;
}
}
else
{
uint8_t v_tag_2761_; 
lean_dec_ref(v_indVal_2729_);
lean_dec(v_className_2727_);
v_tag_2761_ = 1;
struct lean_results_1 _res = {v___y_2737_, v_tag_2761_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkHeader___boxed(lean_object* v_className_2762_, lean_object* v_arity_2763_, lean_object* v_indVal_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_){
_start:
{
lean_object* v_res_2772_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkHeader(v_className_2762_, v_arity_2763_, v_indVal_2764_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_, v_a_2770_);
v_res_2772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2772_, 0, _res.v0);
}
lean_dec(v_a_2770_);
lean_dec_ref(v_a_2769_);
lean_dec(v_a_2768_);
lean_dec_ref(v_a_2767_);
lean_dec(v_a_2766_);
lean_dec_ref(v_a_2765_);
lean_dec(v_arity_2763_);
return v_res_2772_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0(lean_object* v_a_2773_, size_t v_sz_2774_, size_t v_i_2775_, lean_object* v_bs_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___redArg(v_a_2773_, v_sz_2774_, v_i_2775_, v_bs_2776_, v___y_2781_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0___boxed(lean_object* v_a_2786_, lean_object* v_sz_2787_, lean_object* v_i_2788_, lean_object* v_bs_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
size_t v_sz_boxed_2797_; size_t v_i_boxed_2798_; lean_object* v_res_2799_; 
v_sz_boxed_2797_ = lean_unbox_usize(v_sz_2787_);
lean_dec(v_sz_2787_);
v_i_boxed_2798_ = lean_unbox_usize(v_i_2788_);
lean_dec(v_i_2788_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkHeader_spec__0(v_a_2786_, v_sz_boxed_2797_, v_i_boxed_2798_, v_bs_2789_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_);
v_res_2799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2799_, 0, _res.v0);
}
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v___y_2793_);
lean_dec_ref(v___y_2792_);
lean_dec(v___y_2791_);
lean_dec_ref(v___y_2790_);
return v_res_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1(lean_object* v_upperBound_2800_, lean_object* v_inst_2801_, lean_object* v_R_2802_, lean_object* v_a_2803_, lean_object* v_b_2804_, lean_object* v_c_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___redArg(v_upperBound_2800_, v_a_2803_, v_b_2804_, v___y_2810_, v___y_2811_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1___boxed(lean_object* v_upperBound_2815_, lean_object* v_inst_2816_, lean_object* v_R_2817_, lean_object* v_a_2818_, lean_object* v_b_2819_, lean_object* v_c_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
lean_object* v_res_2828_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkHeader_spec__1(v_upperBound_2815_, v_inst_2816_, v_R_2817_, v_a_2818_, v_b_2819_, v_c_2820_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_);
v_res_2828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2828_, 0, _res.v0);
}
lean_dec(v___y_2826_);
lean_dec_ref(v___y_2825_);
lean_dec(v___y_2824_);
lean_dec_ref(v___y_2823_);
lean_dec(v___y_2822_);
lean_dec_ref(v___y_2821_);
lean_dec(v_upperBound_2815_);
return v_res_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg(lean_object* v_a_2829_, lean_object* v_b_2830_, lean_object* v___y_2831_){
_start:
{
lean_object* v_array_2833_; lean_object* v_start_2834_; lean_object* v_stop_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2853_; 
v_array_2833_ = lean_ctor_get(v_a_2829_, 0);
v_start_2834_ = lean_ctor_get(v_a_2829_, 1);
v_stop_2835_ = lean_ctor_get(v_a_2829_, 2);
v_isSharedCheck_2853_ = !lean_is_exclusive(v_a_2829_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2837_ = v_a_2829_;
v_isShared_2838_ = v_isSharedCheck_2853_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_stop_2835_);
lean_inc(v_start_2834_);
lean_inc(v_array_2833_);
lean_dec(v_a_2829_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2853_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
uint8_t v___x_2839_; 
v___x_2839_ = lean_nat_dec_lt(v_start_2834_, v_stop_2835_);
if (v___x_2839_ == 0)
{
uint8_t v_tag_2840_; 
lean_del_object(v___x_2837_);
lean_dec(v_stop_2835_);
lean_dec(v_start_2834_);
lean_dec_ref(v_array_2833_);
v_tag_2840_ = 0;
struct lean_results_1 _res = {v_b_2830_, v_tag_2840_};
return _res;
}
else
{
lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2844_; 
v___x_2841_ = lean_unsigned_to_nat(1u);
v___x_2842_ = lean_nat_add(v_start_2834_, v___x_2841_);
lean_inc_ref(v_array_2833_);
if (v_isShared_2838_ == 0)
{
lean_ctor_set(v___x_2837_, 1, v___x_2842_);
v___x_2844_ = v___x_2837_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_array_2833_);
lean_ctor_set(v_reuseFailAlloc_2852_, 1, v___x_2842_);
lean_ctor_set(v_reuseFailAlloc_2852_, 2, v_stop_2835_);
v___x_2844_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
lean_object* v___x_2845_; lean_object* v___y_2846_; uint8_t v___y_2847_; 
v___x_2845_ = lean_array_fget(v_array_2833_, v_start_2834_);
lean_dec(v_start_2834_);
lean_dec_ref(v_array_2833_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkDiscr___redArg(v___x_2845_, v___y_2831_);
v___y_2846_ = _res.v0;
v___y_2847_ = _res.v1;
}
if (v___y_2847_ == 0)
{
lean_object* v___x_2848_; 
v___x_2848_ = lean_array_push(v_b_2830_, v___y_2846_);
v_a_2829_ = v___x_2844_;
v_b_2830_ = v___x_2848_;
goto _start;
}
else
{
uint8_t v_tag_2851_; 
lean_dec_ref(v___x_2844_);
lean_dec_ref(v_b_2830_);
v_tag_2851_ = 1;
struct lean_results_1 _res = {v___y_2846_, v_tag_2851_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg___boxed(lean_object* v_a_2854_, lean_object* v_b_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_){
_start:
{
lean_object* v_res_2858_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg(v_a_2854_, v_b_2855_, v___y_2856_);
v_res_2858_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2858_, 0, _res.v0);
}
lean_dec_ref(v___y_2856_);
return v_res_2858_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg(size_t v_sz_2859_, size_t v_i_2860_, lean_object* v_bs_2861_, lean_object* v___y_2862_){
_start:
{
uint8_t v___x_2864_; 
v___x_2864_ = lean_usize_dec_lt(v_i_2860_, v_sz_2859_);
if (v___x_2864_ == 0)
{
uint8_t v_tag_2865_; 
v_tag_2865_ = 0;
struct lean_results_1 _res = {v_bs_2861_, v_tag_2865_};
return _res;
}
else
{
lean_object* v_v_2866_; lean_object* v___x_2867_; lean_object* v_bs_x27_2868_; lean_object* v___y_2869_; uint8_t v___y_2870_; 
v_v_2866_ = lean_array_uget(v_bs_2861_, v_i_2860_);
v___x_2867_ = lean_unsigned_to_nat(0u);
v_bs_x27_2868_ = lean_array_uset(v_bs_2861_, v_i_2860_, v___x_2867_);
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkDiscr___redArg(v_v_2866_, v___y_2862_);
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
if (v___y_2870_ == 0)
{
size_t v___x_2871_; size_t v___x_2872_; lean_object* v___x_2873_; 
v___x_2871_ = ((size_t)1ULL);
v___x_2872_ = lean_usize_add(v_i_2860_, v___x_2871_);
v___x_2873_ = lean_array_uset(v_bs_x27_2868_, v_i_2860_, v___y_2869_);
v_i_2860_ = v___x_2872_;
v_bs_2861_ = v___x_2873_;
goto _start;
}
else
{
uint8_t v_tag_2876_; 
lean_dec_ref(v_bs_x27_2868_);
v_tag_2876_ = 1;
struct lean_results_1 _res = {v___y_2869_, v_tag_2876_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg___boxed(lean_object* v_sz_2877_, lean_object* v_i_2878_, lean_object* v_bs_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_){
_start:
{
size_t v_sz_boxed_2882_; size_t v_i_boxed_2883_; lean_object* v_res_2884_; 
v_sz_boxed_2882_ = lean_unbox_usize(v_sz_2877_);
lean_dec(v_sz_2877_);
v_i_boxed_2883_ = lean_unbox_usize(v_i_2878_);
lean_dec(v_i_2878_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg(v_sz_boxed_2882_, v_i_boxed_2883_, v_bs_2879_, v___y_2880_);
v_res_2884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2884_, 0, _res.v0);
}
lean_dec_ref(v___y_2880_);
return v_res_2884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Deriving_mkDiscrs(lean_object* v_header_2885_, lean_object* v_indVal_2886_, lean_object* v_a_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_){
_start:
{
lean_object* v_argNames_2894_; lean_object* v_targetNames_2895_; lean_object* v_numParams_2896_; lean_object* v___x_2897_; lean_object* v_discrs_2898_; lean_object* v_lower_2900_; lean_object* v_upper_2901_; lean_object* v___x_2911_; uint8_t v___x_2912_; 
v_argNames_2894_ = lean_ctor_get(v_header_2885_, 1);
lean_inc_ref(v_argNames_2894_);
v_targetNames_2895_ = lean_ctor_get(v_header_2885_, 2);
lean_inc_ref(v_targetNames_2895_);
lean_dec_ref(v_header_2885_);
v_numParams_2896_ = lean_ctor_get(v_indVal_2886_, 1);
lean_inc(v_numParams_2896_);
lean_dec_ref(v_indVal_2886_);
v___x_2897_ = lean_unsigned_to_nat(0u);
v_discrs_2898_ = ((lean_object*)(l_Lean_Elab_Deriving_mkInstImplicitBinders___lam__0___closed__0));
v___x_2911_ = lean_array_get_size(v_argNames_2894_);
v___x_2912_ = lean_nat_dec_le(v_numParams_2896_, v___x_2897_);
if (v___x_2912_ == 0)
{
v_lower_2900_ = v_numParams_2896_;
v_upper_2901_ = v___x_2911_;
goto v___jp_2899_;
}
else
{
lean_dec(v_numParams_2896_);
v_lower_2900_ = v___x_2897_;
v_upper_2901_ = v___x_2911_;
goto v___jp_2899_;
}
v___jp_2899_:
{
lean_object* v___x_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; 
v___x_2902_ = l_Array_toSubarray___redArg(v_argNames_2894_, v_lower_2900_, v_upper_2901_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg(v___x_2902_, v_discrs_2898_, v_a_2891_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
size_t v_sz_2905_; size_t v___x_2906_; lean_object* v___y_2907_; uint8_t v___y_2908_; 
v_sz_2905_ = lean_array_size(v_targetNames_2895_);
v___x_2906_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg(v_sz_2905_, v___x_2906_, v_targetNames_2895_, v_a_2891_);
v___y_2907_ = _res.v0;
v___y_2908_ = _res.v1;
}
if (v___y_2908_ == 0)
{
lean_object* v___x_2909_; uint8_t v_tag_2910_; 
v___x_2909_ = l_Array_append___redArg(v___y_2903_, v___y_2907_);
lean_dec(v___y_2907_);
v_tag_2910_ = 0;
struct lean_results_1 _res = {v___x_2909_, v_tag_2910_};
return _res;
}
else
{
lean_dec(v___y_2903_);
struct lean_results_1 _res = {v___y_2907_, v___y_2908_};
return _res;
}
}
else
{
lean_dec_ref(v_targetNames_2895_);
struct lean_results_1 _res = {v___y_2903_, v___y_2904_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Deriving_mkDiscrs___boxed(lean_object* v_header_2913_, lean_object* v_indVal_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_, lean_object* v_a_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v_res_2922_; 
{
struct lean_results_1 _res = l_Lean_Elab_Deriving_mkDiscrs(v_header_2913_, v_indVal_2914_, v_a_2915_, v_a_2916_, v_a_2917_, v_a_2918_, v_a_2919_, v_a_2920_);
v_res_2922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2922_, 0, _res.v0);
}
lean_dec(v_a_2920_);
lean_dec_ref(v_a_2919_);
lean_dec(v_a_2918_);
lean_dec_ref(v_a_2917_);
lean_dec(v_a_2916_);
lean_dec_ref(v_a_2915_);
return v_res_2922_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0(lean_object* v_inst_2923_, lean_object* v_R_2924_, lean_object* v_a_2925_, lean_object* v_b_2926_, lean_object* v_c_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___redArg(v_a_2925_, v_b_2926_, v___y_2932_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0___boxed(lean_object* v_inst_2937_, lean_object* v_R_2938_, lean_object* v_a_2939_, lean_object* v_b_2940_, lean_object* v_c_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_){
_start:
{
lean_object* v_res_2949_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Deriving_mkDiscrs_spec__0(v_inst_2937_, v_R_2938_, v_a_2939_, v_b_2940_, v_c_2941_, v___y_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_);
v_res_2949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2949_, 0, _res.v0);
}
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
return v_res_2949_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1(size_t v_sz_2950_, size_t v_i_2951_, lean_object* v_bs_2952_, lean_object* v___y_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___redArg(v_sz_2950_, v_i_2951_, v_bs_2952_, v___y_2957_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1___boxed(lean_object* v_sz_2962_, lean_object* v_i_2963_, lean_object* v_bs_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
size_t v_sz_boxed_2972_; size_t v_i_boxed_2973_; lean_object* v_res_2974_; 
v_sz_boxed_2972_ = lean_unbox_usize(v_sz_2962_);
lean_dec(v_sz_2962_);
v_i_boxed_2973_ = lean_unbox_usize(v_i_2963_);
lean_dec(v_i_2963_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Deriving_mkDiscrs_spec__1(v_sz_boxed_2972_, v_i_boxed_2973_, v_bs_2964_, v___y_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_, v___y_2970_);
v_res_2974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2974_, 0, _res.v0);
}
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec(v___y_2968_);
lean_dec_ref(v___y_2967_);
lean_dec(v___y_2966_);
lean_dec_ref(v___y_2965_);
return v_res_2974_;
}
}
lean_object* runtime_initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_DeclNameGen(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Deriving_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_DeclNameGen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Deriving_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Elab_Deriving_implicitBinderF = _init_l_Lean_Elab_Deriving_implicitBinderF();
lean_mark_persistent(l_Lean_Elab_Deriving_implicitBinderF);
l_Lean_Elab_Deriving_instBinderF = _init_l_Lean_Elab_Deriving_instBinderF();
lean_mark_persistent(l_Lean_Elab_Deriving_instBinderF);
l_Lean_Elab_Deriving_explicitBinderF = _init_l_Lean_Elab_Deriving_explicitBinderF();
lean_mark_persistent(l_Lean_Elab_Deriving_explicitBinderF);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Command(uint8_t builtin);
lean_object* initialize_Lean_Elab_DeclNameGen(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Deriving_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Command(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_DeclNameGen(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Deriving_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Deriving_Util(builtin);
}
#ifdef __cplusplus
}
#endif
