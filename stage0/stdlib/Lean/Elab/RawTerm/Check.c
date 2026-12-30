// Lean compiler output
// Module: Lean.Elab.RawTerm.Check
// Imports: public import Lean.Meta.Basic import Lean.Meta.Check import Lean.Elab.RawTerm.Subst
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_ofRange(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Meta_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "smartUnfolding"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(178, 154, 209, 48, 22, 138, 220, 7)}};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_checkTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "raw: this term is not type correct:"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "This term comes from the meta-let `$"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` defined at line "};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", column "};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__6 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__8 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "type expected, got"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nof type"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__1_value;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "` is a raw `Nat` literal (`Expr.lit`), not a numeral of type"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__4 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "\nNumerals are written `(@OfNat.ofNat.{u} T "};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__6 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 129, .m_capacity = 129, .m_length = 128, .m_data = " inst)`, typically through a meta-let such as `raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.{u} T k (\?[] : (@OfNat.{u} T k)));`"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__8 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__8_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "application type mismatch"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nargument"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__2 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nhas type"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__4 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "\nbut is expected to have type"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__6 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7;
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "function expected"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__8 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__8_value;
static lean_once_cell_t l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "let value"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_locateError___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_RawTerm_locateError___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_locateError___closed__0;
static lean_once_cell_t l_Lean_Elab_RawTerm_locateError___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_locateError___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_locateError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(lean_object* v_opts_1_, lean_object* v_opt_2_){
_start:
{
lean_object* v_name_3_; lean_object* v_defValue_4_; lean_object* v_map_5_; lean_object* v___x_6_; 
v_name_3_ = lean_ctor_get(v_opt_2_, 0);
v_defValue_4_ = lean_ctor_get(v_opt_2_, 1);
v_map_5_ = lean_ctor_get(v_opts_1_, 0);
v___x_6_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5_, v_name_3_);
if (!lean_is_scalar(v___x_6_))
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
else
{
lean_inc(v_defValue_4_);
return v_defValue_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0___boxed(lean_object* v_opts_9_, lean_object* v_opt_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(v_opts_9_, v_opt_10_);
lean_dec_ref(v_opt_10_);
lean_dec_ref(v_opts_9_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1(lean_object* v_o_15_, lean_object* v_k_16_, uint8_t v_v_17_){
_start:
{
lean_object* v_map_18_; uint8_t v_hasTrace_19_; lean_object* v___x_21_; uint8_t v_isShared_22_; uint8_t v_isSharedCheck_33_; 
v_map_18_ = lean_ctor_get(v_o_15_, 0);
v_hasTrace_19_ = lean_ctor_get_uint8(v_o_15_, sizeof(void*)*1);
v_isSharedCheck_33_ = !lean_is_exclusive(v_o_15_);
if (v_isSharedCheck_33_ == 0)
{
v___x_21_ = v_o_15_;
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
else
{
lean_inc(v_map_18_);
lean_dec(v_o_15_);
v___x_21_ = lean_box(0);
v_isShared_22_ = v_isSharedCheck_33_;
goto v_resetjp_20_;
}
v_resetjp_20_:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_23_, 0, v_v_17_);
lean_inc(v_k_16_);
v___x_24_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_16_, v___x_23_, v_map_18_);
if (v_hasTrace_19_ == 0)
{
lean_object* v___x_25_; uint8_t v___x_26_; lean_object* v___x_28_; 
v___x_25_ = ((lean_object*)(l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___closed__1));
v___x_26_ = l_Lean_Name_isPrefixOf(v___x_25_, v_k_16_);
lean_dec(v_k_16_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 0, v___x_24_);
v___x_28_ = v___x_21_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v___x_24_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
lean_ctor_set_uint8(v___x_28_, sizeof(void*)*1, v___x_26_);
return v___x_28_;
}
}
else
{
lean_object* v___x_31_; 
lean_dec(v_k_16_);
if (v_isShared_22_ == 0)
{
lean_ctor_set(v___x_21_, 0, v___x_24_);
v___x_31_ = v___x_21_;
goto v_reusejp_30_;
}
else
{
lean_object* v_reuseFailAlloc_32_; 
v_reuseFailAlloc_32_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_32_, 0, v___x_24_);
lean_ctor_set_uint8(v_reuseFailAlloc_32_, sizeof(void*)*1, v_hasTrace_19_);
v___x_31_ = v_reuseFailAlloc_32_;
goto v_reusejp_30_;
}
v_reusejp_30_:
{
return v___x_31_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1___boxed(lean_object* v_o_34_, lean_object* v_k_35_, lean_object* v_v_36_){
_start:
{
uint8_t v_v_boxed_37_; lean_object* v_res_38_; 
v_v_boxed_37_ = lean_unbox(v_v_36_);
v_res_38_ = l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1(v_o_34_, v_k_35_, v_v_boxed_37_);
return v_res_38_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_39_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_40_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__0);
v___x_41_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
return v___x_41_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__1);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(lean_object* v_x_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
uint16_t v___y_54_; lean_object* v___y_55_; lean_object* v_fileName_56_; lean_object* v_fileMap_57_; lean_object* v_currNamespace_58_; lean_object* v_openDecls_59_; lean_object* v_initHeartbeats_60_; lean_object* v_maxHeartbeats_61_; lean_object* v_quotContext_62_; lean_object* v_currMacroScope_63_; lean_object* v_cancelTk_x3f_64_; lean_object* v_inheritedTraceOptions_65_; lean_object* v_currRecDepth_66_; lean_object* v_ref_67_; uint8_t v_suppressElabErrors_68_; uint8_t v_checkDeprecated_69_; uint8_t v_isRecordingDeps_70_; lean_object* v___y_71_; lean_object* v_toCold_77_; lean_object* v_currRecDepth_78_; lean_object* v_ref_79_; uint8_t v_suppressElabErrors_80_; uint8_t v_checkDeprecated_81_; uint8_t v_isRecordingDeps_82_; lean_object* v_fileName_83_; lean_object* v_fileMap_84_; lean_object* v_options_85_; lean_object* v_currNamespace_86_; lean_object* v_openDecls_87_; lean_object* v_initHeartbeats_88_; lean_object* v_maxHeartbeats_89_; lean_object* v_quotContext_90_; lean_object* v_currMacroScope_91_; lean_object* v_cancelTk_x3f_92_; lean_object* v_inheritedTraceOptions_93_; uint8_t v___y_95_; uint16_t v___y_96_; lean_object* v___y_97_; lean_object* v___y_120_; 
v_toCold_77_ = lean_ctor_get(v___y_50_, 0);
v_currRecDepth_78_ = lean_ctor_get(v___y_50_, 1);
v_ref_79_ = lean_ctor_get(v___y_50_, 2);
v_suppressElabErrors_80_ = lean_ctor_get_uint8(v___y_50_, sizeof(void*)*3 + 2);
v_checkDeprecated_81_ = lean_ctor_get_uint8(v___y_50_, sizeof(void*)*3 + 3);
v_isRecordingDeps_82_ = lean_ctor_get_uint8(v___y_50_, sizeof(void*)*3 + 4);
v_fileName_83_ = lean_ctor_get(v_toCold_77_, 0);
v_fileMap_84_ = lean_ctor_get(v_toCold_77_, 1);
v_options_85_ = lean_ctor_get(v_toCold_77_, 2);
v_currNamespace_86_ = lean_ctor_get(v_toCold_77_, 4);
v_openDecls_87_ = lean_ctor_get(v_toCold_77_, 5);
v_initHeartbeats_88_ = lean_ctor_get(v_toCold_77_, 6);
v_maxHeartbeats_89_ = lean_ctor_get(v_toCold_77_, 7);
v_quotContext_90_ = lean_ctor_get(v_toCold_77_, 8);
v_currMacroScope_91_ = lean_ctor_get(v_toCold_77_, 9);
v_cancelTk_x3f_92_ = lean_ctor_get(v_toCold_77_, 10);
v_inheritedTraceOptions_93_ = lean_ctor_get(v_toCold_77_, 11);
if (v_isRecordingDeps_82_ == 0)
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__4));
lean_inc_ref(v_options_85_);
v___x_132_ = l_Lean_Options_set___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__1(v_options_85_, v___x_131_, v_isRecordingDeps_82_);
v___y_120_ = v___x_132_;
goto v___jp_119_;
}
else
{
lean_object* v___x_133_; 
lean_inc_ref(v_options_85_);
v___x_133_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_85_);
v___y_120_ = v___x_133_;
goto v___jp_119_;
}
v___jp_53_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_72_ = l_Lean_maxRecDepth;
v___x_73_ = l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(v___y_55_, v___x_72_);
v___x_74_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_74_, 0, v_fileName_56_);
lean_ctor_set(v___x_74_, 1, v_fileMap_57_);
lean_ctor_set(v___x_74_, 2, v___y_55_);
lean_ctor_set(v___x_74_, 3, v___x_73_);
lean_ctor_set(v___x_74_, 4, v_currNamespace_58_);
lean_ctor_set(v___x_74_, 5, v_openDecls_59_);
lean_ctor_set(v___x_74_, 6, v_initHeartbeats_60_);
lean_ctor_set(v___x_74_, 7, v_maxHeartbeats_61_);
lean_ctor_set(v___x_74_, 8, v_quotContext_62_);
lean_ctor_set(v___x_74_, 9, v_currMacroScope_63_);
lean_ctor_set(v___x_74_, 10, v_cancelTk_x3f_64_);
lean_ctor_set(v___x_74_, 11, v_inheritedTraceOptions_65_);
lean_inc(v_ref_67_);
lean_inc(v_currRecDepth_66_);
v___x_75_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v_currRecDepth_66_);
lean_ctor_set(v___x_75_, 2, v_ref_67_);
lean_ctor_set_uint16(v___x_75_, sizeof(void*)*3, v___y_54_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 2, v_suppressElabErrors_68_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 3, v_checkDeprecated_69_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 4, v_isRecordingDeps_70_);
lean_inc(v___y_71_);
lean_inc(v___y_49_);
v___x_76_ = lean_apply_5(v_x_47_, v___y_48_, v___y_49_, v___x_75_, v___y_71_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_76_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_76_);
lean_dec_ref(v___x_76_);
return _res;
}
v___jp_94_:
{
lean_object* v___x_98_; lean_object* v_env_99_; lean_object* v_nextMacroScope_100_; lean_object* v_ngen_101_; lean_object* v_auxDeclNGen_102_; lean_object* v_traceState_103_; lean_object* v_recordedDeps_104_; lean_object* v_messages_105_; lean_object* v_infoState_106_; lean_object* v_snapshotTasks_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_117_; 
v___x_98_ = lean_st_ref_take(v___y_51_);
v_env_99_ = lean_ctor_get(v___x_98_, 0);
v_nextMacroScope_100_ = lean_ctor_get(v___x_98_, 1);
v_ngen_101_ = lean_ctor_get(v___x_98_, 2);
v_auxDeclNGen_102_ = lean_ctor_get(v___x_98_, 3);
v_traceState_103_ = lean_ctor_get(v___x_98_, 4);
v_recordedDeps_104_ = lean_ctor_get(v___x_98_, 6);
v_messages_105_ = lean_ctor_get(v___x_98_, 7);
v_infoState_106_ = lean_ctor_get(v___x_98_, 8);
v_snapshotTasks_107_ = lean_ctor_get(v___x_98_, 9);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_117_ == 0)
{
lean_object* v_unused_118_; 
v_unused_118_ = lean_ctor_get(v___x_98_, 5);
lean_dec(v_unused_118_);
v___x_109_ = v___x_98_;
v_isShared_110_ = v_isSharedCheck_117_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_snapshotTasks_107_);
lean_inc(v_infoState_106_);
lean_inc(v_messages_105_);
lean_inc(v_recordedDeps_104_);
lean_inc(v_traceState_103_);
lean_inc(v_auxDeclNGen_102_);
lean_inc(v_ngen_101_);
lean_inc(v_nextMacroScope_100_);
lean_inc(v_env_99_);
lean_dec(v___x_98_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_117_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_111_ = l_Lean_Kernel_enableDiag(v_env_99_, v___y_95_);
v___x_112_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___closed__2);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 5, v___x_112_);
lean_ctor_set(v___x_109_, 0, v___x_111_);
v___x_114_ = v___x_109_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___x_111_);
lean_ctor_set(v_reuseFailAlloc_116_, 1, v_nextMacroScope_100_);
lean_ctor_set(v_reuseFailAlloc_116_, 2, v_ngen_101_);
lean_ctor_set(v_reuseFailAlloc_116_, 3, v_auxDeclNGen_102_);
lean_ctor_set(v_reuseFailAlloc_116_, 4, v_traceState_103_);
lean_ctor_set(v_reuseFailAlloc_116_, 5, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_116_, 6, v_recordedDeps_104_);
lean_ctor_set(v_reuseFailAlloc_116_, 7, v_messages_105_);
lean_ctor_set(v_reuseFailAlloc_116_, 8, v_infoState_106_);
lean_ctor_set(v_reuseFailAlloc_116_, 9, v_snapshotTasks_107_);
v___x_114_ = v_reuseFailAlloc_116_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_115_; 
v___x_115_ = lean_st_ref_put(v___y_51_, v___x_114_);
lean_inc_ref(v_inheritedTraceOptions_93_);
lean_inc(v_cancelTk_x3f_92_);
lean_inc(v_currMacroScope_91_);
lean_inc(v_quotContext_90_);
lean_inc(v_maxHeartbeats_89_);
lean_inc(v_initHeartbeats_88_);
lean_inc(v_openDecls_87_);
lean_inc(v_currNamespace_86_);
lean_inc_ref(v_fileMap_84_);
lean_inc_ref(v_fileName_83_);
v___y_54_ = v___y_96_;
v___y_55_ = v___y_97_;
v_fileName_56_ = v_fileName_83_;
v_fileMap_57_ = v_fileMap_84_;
v_currNamespace_58_ = v_currNamespace_86_;
v_openDecls_59_ = v_openDecls_87_;
v_initHeartbeats_60_ = v_initHeartbeats_88_;
v_maxHeartbeats_61_ = v_maxHeartbeats_89_;
v_quotContext_62_ = v_quotContext_90_;
v_currMacroScope_63_ = v_currMacroScope_91_;
v_cancelTk_x3f_64_ = v_cancelTk_x3f_92_;
v_inheritedTraceOptions_65_ = v_inheritedTraceOptions_93_;
v_currRecDepth_66_ = v_currRecDepth_78_;
v_ref_67_ = v_ref_79_;
v_suppressElabErrors_68_ = v_suppressElabErrors_80_;
v_checkDeprecated_69_ = v_checkDeprecated_81_;
v_isRecordingDeps_70_ = v_isRecordingDeps_82_;
v___y_71_ = v___y_51_;
goto v___jp_53_;
}
}
}
v___jp_119_:
{
uint16_t v___x_121_; lean_object* v___x_122_; lean_object* v_env_123_; uint8_t v___x_124_; uint16_t v___x_125_; uint16_t v___x_126_; uint16_t v___x_127_; uint8_t v___x_128_; 
v___x_121_ = l_Lean_OptionFlags_ofOptions(v___y_120_);
v___x_122_ = lean_st_ref_get(v___y_51_);
v_env_123_ = lean_ctor_get(v___x_122_, 0);
lean_inc_ref(v_env_123_);
lean_dec(v___x_122_);
v___x_124_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_123_);
lean_dec_ref(v_env_123_);
v___x_125_ = 512;
v___x_126_ = lean_uint16_land(v___x_121_, v___x_125_);
v___x_127_ = 0;
v___x_128_ = lean_uint16_dec_eq(v___x_126_, v___x_127_);
if (v___x_128_ == 0)
{
if (v___x_124_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = 1;
v___y_95_ = v___x_129_;
v___y_96_ = v___x_121_;
v___y_97_ = v___y_120_;
goto v___jp_94_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_93_);
lean_inc(v_cancelTk_x3f_92_);
lean_inc(v_currMacroScope_91_);
lean_inc(v_quotContext_90_);
lean_inc(v_maxHeartbeats_89_);
lean_inc(v_initHeartbeats_88_);
lean_inc(v_openDecls_87_);
lean_inc(v_currNamespace_86_);
lean_inc_ref(v_fileMap_84_);
lean_inc_ref(v_fileName_83_);
v___y_54_ = v___x_121_;
v___y_55_ = v___y_120_;
v_fileName_56_ = v_fileName_83_;
v_fileMap_57_ = v_fileMap_84_;
v_currNamespace_58_ = v_currNamespace_86_;
v_openDecls_59_ = v_openDecls_87_;
v_initHeartbeats_60_ = v_initHeartbeats_88_;
v_maxHeartbeats_61_ = v_maxHeartbeats_89_;
v_quotContext_62_ = v_quotContext_90_;
v_currMacroScope_63_ = v_currMacroScope_91_;
v_cancelTk_x3f_64_ = v_cancelTk_x3f_92_;
v_inheritedTraceOptions_65_ = v_inheritedTraceOptions_93_;
v_currRecDepth_66_ = v_currRecDepth_78_;
v_ref_67_ = v_ref_79_;
v_suppressElabErrors_68_ = v_suppressElabErrors_80_;
v_checkDeprecated_69_ = v_checkDeprecated_81_;
v_isRecordingDeps_70_ = v_isRecordingDeps_82_;
v___y_71_ = v___y_51_;
goto v___jp_53_;
}
}
else
{
if (v___x_124_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_93_);
lean_inc(v_cancelTk_x3f_92_);
lean_inc(v_currMacroScope_91_);
lean_inc(v_quotContext_90_);
lean_inc(v_maxHeartbeats_89_);
lean_inc(v_initHeartbeats_88_);
lean_inc(v_openDecls_87_);
lean_inc(v_currNamespace_86_);
lean_inc_ref(v_fileMap_84_);
lean_inc_ref(v_fileName_83_);
v___y_54_ = v___x_121_;
v___y_55_ = v___y_120_;
v_fileName_56_ = v_fileName_83_;
v_fileMap_57_ = v_fileMap_84_;
v_currNamespace_58_ = v_currNamespace_86_;
v_openDecls_59_ = v_openDecls_87_;
v_initHeartbeats_60_ = v_initHeartbeats_88_;
v_maxHeartbeats_61_ = v_maxHeartbeats_89_;
v_quotContext_62_ = v_quotContext_90_;
v_currMacroScope_63_ = v_currMacroScope_91_;
v_cancelTk_x3f_64_ = v_cancelTk_x3f_92_;
v_inheritedTraceOptions_65_ = v_inheritedTraceOptions_93_;
v_currRecDepth_66_ = v_currRecDepth_78_;
v_ref_67_ = v_ref_79_;
v_suppressElabErrors_68_ = v_suppressElabErrors_80_;
v_checkDeprecated_69_ = v_checkDeprecated_81_;
v_isRecordingDeps_70_ = v_isRecordingDeps_82_;
v___y_71_ = v___y_51_;
goto v___jp_53_;
}
else
{
uint8_t v___x_130_; 
v___x_130_ = 0;
v___y_95_ = v___x_130_;
v___y_96_ = v___x_121_;
v___y_97_ = v___y_120_;
goto v___jp_94_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___boxed(lean_object* v_x_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
return v_res_140_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(lean_object* v_x_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___y_148_; lean_object* v___x_153_; uint8_t v_transparency_154_; uint8_t v___x_155_; uint8_t v___x_156_; 
v___x_153_ = l_Lean_Meta_Context_config(v_a_142_);
v_transparency_154_ = lean_ctor_get_uint8(v___x_153_, 9);
lean_dec_ref(v___x_153_);
v___x_155_ = 0;
v___x_156_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_154_, v___x_155_);
if (v___x_156_ == 0)
{
lean_object* v_keyedConfig_157_; uint8_t v_trackZetaDelta_158_; lean_object* v_zetaDeltaSet_159_; lean_object* v_lctx_160_; lean_object* v_localInstances_161_; lean_object* v_defEqCtx_x3f_162_; lean_object* v_synthPendingDepth_163_; lean_object* v_customCanUnfoldPredicate_x3f_164_; uint8_t v_univApprox_165_; uint8_t v_inTypeClassResolution_166_; uint8_t v_cacheInferType_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v_keyedConfig_157_ = lean_ctor_get(v_a_142_, 0);
v_trackZetaDelta_158_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7);
v_zetaDeltaSet_159_ = lean_ctor_get(v_a_142_, 1);
v_lctx_160_ = lean_ctor_get(v_a_142_, 2);
v_localInstances_161_ = lean_ctor_get(v_a_142_, 3);
v_defEqCtx_x3f_162_ = lean_ctor_get(v_a_142_, 4);
v_synthPendingDepth_163_ = lean_ctor_get(v_a_142_, 5);
v_customCanUnfoldPredicate_x3f_164_ = lean_ctor_get(v_a_142_, 6);
v_univApprox_165_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_166_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 2);
v_cacheInferType_167_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_157_);
v___x_168_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_155_, v_keyedConfig_157_);
lean_inc(v_customCanUnfoldPredicate_x3f_164_);
lean_inc(v_synthPendingDepth_163_);
lean_inc(v_defEqCtx_x3f_162_);
lean_inc_ref(v_localInstances_161_);
lean_inc_ref(v_lctx_160_);
lean_inc(v_zetaDeltaSet_159_);
v___x_169_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_169_, 0, v___x_168_);
lean_ctor_set(v___x_169_, 1, v_zetaDeltaSet_159_);
lean_ctor_set(v___x_169_, 2, v_lctx_160_);
lean_ctor_set(v___x_169_, 3, v_localInstances_161_);
lean_ctor_set(v___x_169_, 4, v_defEqCtx_x3f_162_);
lean_ctor_set(v___x_169_, 5, v_synthPendingDepth_163_);
lean_ctor_set(v___x_169_, 6, v_customCanUnfoldPredicate_x3f_164_);
lean_ctor_set_uint8(v___x_169_, sizeof(void*)*7, v_trackZetaDelta_158_);
lean_ctor_set_uint8(v___x_169_, sizeof(void*)*7 + 1, v_univApprox_165_);
lean_ctor_set_uint8(v___x_169_, sizeof(void*)*7 + 2, v_inTypeClassResolution_166_);
lean_ctor_set_uint8(v___x_169_, sizeof(void*)*7 + 3, v_cacheInferType_167_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_141_, v___x_169_, v_a_143_, v_a_144_, v_a_145_);
v___x_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_170_, 0, _res.v0);
}
v___y_148_ = v___x_170_;
goto v___jp_147_;
}
else
{
lean_object* v___x_171_; 
lean_inc_ref(v_a_142_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
v___x_171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_171_, 0, _res.v0);
}
v___y_148_ = v___x_171_;
goto v___jp_147_;
}
v___jp_147_:
{
if (lean_ptr_tag(v___y_148_) == 0)
{
lean_object* v_a_149_; uint8_t v_tag_150_; 
v_a_149_ = lean_ctor_get(v___y_148_, 0);
lean_inc(v_a_149_);
lean_dec_ref_known(v___y_148_, 1);
v_tag_150_ = 0;
struct lean_results_1 _res = {v_a_149_, v_tag_150_};
return _res;
}
else
{
lean_object* v_a_151_; uint8_t v_tag_152_; 
v_a_151_ = lean_ctor_get(v___y_148_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___y_148_, 1);
v_tag_152_ = 1;
struct lean_results_1 _res = {v_a_151_, v_tag_152_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___boxed(lean_object* v_x_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v_x_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(lean_object* v_00_u03b1_179_, lean_object* v_x_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v_x_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___boxed(lean_object* v_00_u03b1_188_, lean_object* v_x_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(v_00_u03b1_188_, v_x_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
return v_res_195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_checkTerm(lean_object* v_e_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
uint8_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_202_ = 0;
v___x_203_ = lean_box(v___x_202_);
v___x_204_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_204_, 0, v_e_196_);
lean_closure_set(v___x_204_, 1, v___x_203_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v___x_204_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm___boxed(lean_object* v_e_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_checkTerm(v_e_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec(v_a_209_);
lean_dec_ref(v_a_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(lean_object* v_msgData_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
lean_object* v___x_220_; lean_object* v_env_221_; uint8_t v___x_222_; lean_object* v_env_223_; lean_object* v___x_224_; lean_object* v_toCold_225_; lean_object* v_mctx_226_; lean_object* v_lctx_227_; lean_object* v_options_228_; lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v_tag_231_; 
v___x_220_ = lean_st_ref_get(v___y_218_);
v_env_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc_ref(v_env_221_);
lean_dec(v___x_220_);
v___x_222_ = 0;
v_env_223_ = l_Lean_Environment_setRecordingDeps(v_env_221_, v___x_222_);
v___x_224_ = lean_st_ref_get(v___y_216_);
v_toCold_225_ = lean_ctor_get(v___y_217_, 0);
v_mctx_226_ = lean_ctor_get(v___x_224_, 0);
lean_inc_ref(v_mctx_226_);
lean_dec(v___x_224_);
v_lctx_227_ = lean_ctor_get(v___y_215_, 2);
v_options_228_ = lean_ctor_get(v_toCold_225_, 2);
lean_inc_ref(v_options_228_);
lean_inc_ref(v_lctx_227_);
v___x_229_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_229_, 0, v_env_223_);
lean_ctor_set(v___x_229_, 1, v_mctx_226_);
lean_ctor_set(v___x_229_, 2, v_lctx_227_);
lean_ctor_set(v___x_229_, 3, v_options_228_);
v___x_230_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_230_, 0, v___x_229_);
lean_ctor_set(v___x_230_, 1, v_msgData_214_);
v_tag_231_ = 0;
struct lean_results_1 _res = {v___x_230_, v_tag_231_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(v_msgData_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
lean_dec(v___y_234_);
lean_dec_ref(v___y_233_);
return v_res_238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(lean_object* v_msg_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_){
_start:
{
lean_object* v_ref_245_; lean_object* v___y_246_; uint8_t v___y_247_; lean_object* v___x_248_; uint8_t v_tag_249_; 
v_ref_245_ = lean_ctor_get(v___y_242_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(v_msg_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
lean_inc(v_ref_245_);
v___x_248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_248_, 0, v_ref_245_);
lean_ctor_set(v___x_248_, 1, v___y_246_);
v_tag_249_ = 1;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg___boxed(lean_object* v_msg_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_250_, v___y_251_, v___y_252_, v___y_253_, v___y_254_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
lean_dec(v___y_252_);
lean_dec_ref(v___y_251_);
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(lean_object* v_ref_257_, lean_object* v_msg_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_){
_start:
{
lean_object* v_toCold_264_; lean_object* v_currRecDepth_265_; lean_object* v_ref_266_; uint16_t v_optionFlags_267_; uint8_t v_suppressElabErrors_268_; uint8_t v_checkDeprecated_269_; uint8_t v_isRecordingDeps_270_; lean_object* v_ref_271_; lean_object* v___x_272_; lean_object* v___y_273_; uint8_t v___y_274_; 
v_toCold_264_ = lean_ctor_get(v___y_261_, 0);
v_currRecDepth_265_ = lean_ctor_get(v___y_261_, 1);
v_ref_266_ = lean_ctor_get(v___y_261_, 2);
v_optionFlags_267_ = lean_ctor_get_uint16(v___y_261_, sizeof(void*)*3);
v_suppressElabErrors_268_ = lean_ctor_get_uint8(v___y_261_, sizeof(void*)*3 + 2);
v_checkDeprecated_269_ = lean_ctor_get_uint8(v___y_261_, sizeof(void*)*3 + 3);
v_isRecordingDeps_270_ = lean_ctor_get_uint8(v___y_261_, sizeof(void*)*3 + 4);
v_ref_271_ = l_Lean_replaceRef(v_ref_257_, v_ref_266_);
lean_inc(v_currRecDepth_265_);
lean_inc_ref(v_toCold_264_);
v___x_272_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_272_, 0, v_toCold_264_);
lean_ctor_set(v___x_272_, 1, v_currRecDepth_265_);
lean_ctor_set(v___x_272_, 2, v_ref_271_);
lean_ctor_set_uint16(v___x_272_, sizeof(void*)*3, v_optionFlags_267_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*3 + 2, v_suppressElabErrors_268_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*3 + 3, v_checkDeprecated_269_);
lean_ctor_set_uint8(v___x_272_, sizeof(void*)*3 + 4, v_isRecordingDeps_270_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_258_, v___y_259_, v___y_260_, v___x_272_, v___y_262_);
v___y_273_ = _res.v0;
v___y_274_ = _res.v1;
}
lean_dec_ref_known(v___x_272_, 3);
struct lean_results_1 _res = {v___y_273_, v___y_274_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg___boxed(lean_object* v_ref_275_, lean_object* v_msg_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
lean_object* v_res_282_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v_ref_275_, v_msg_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_282_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
lean_dec(v_ref_275_);
return v_res_282_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__0));
v___x_285_ = l_Lean_stringToMessageData(v___x_284_);
return v___x_285_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__2));
v___x_288_ = l_Lean_stringToMessageData(v___x_287_);
return v___x_288_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; 
v___x_290_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__4));
v___x_291_ = l_Lean_stringToMessageData(v___x_290_);
return v___x_291_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; 
v___x_293_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__6));
v___x_294_ = l_Lean_stringToMessageData(v___x_293_);
return v___x_294_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9(void){
_start:
{
lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_296_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__8));
v___x_297_ = l_Lean_stringToMessageData(v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(lean_object* v_srcOffset_298_, lean_object* v_via_299_, lean_object* v_p_300_, lean_object* v_msg_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v_note_308_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; 
if (!lean_is_scalar(v_via_299_))
{
lean_object* v_val_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_370_; 
v_val_326_ = lean_ctor_get(v_via_299_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v_via_299_);
if (v_isSharedCheck_370_ == 0)
{
v___x_328_ = v_via_299_;
v_isShared_329_ = v_isSharedCheck_370_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_val_326_);
lean_dec(v_via_299_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_370_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v_toCold_330_; lean_object* v_fst_331_; lean_object* v_snd_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_369_; 
v_toCold_330_ = lean_ctor_get(v_a_304_, 0);
v_fst_331_ = lean_ctor_get(v_val_326_, 0);
v_snd_332_ = lean_ctor_get(v_val_326_, 1);
v_isSharedCheck_369_ = !lean_is_exclusive(v_val_326_);
if (v_isSharedCheck_369_ == 0)
{
v___x_334_ = v_val_326_;
v_isShared_335_ = v_isSharedCheck_369_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_snd_332_);
lean_inc(v_fst_331_);
lean_dec(v_val_326_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_369_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v_fileMap_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_line_339_; lean_object* v_column_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_368_; 
v_fileMap_336_ = lean_ctor_get(v_toCold_330_, 1);
v___x_337_ = lean_nat_add(v_srcOffset_298_, v_snd_332_);
lean_dec(v_snd_332_);
lean_inc_ref(v_fileMap_336_);
v___x_338_ = l_Lean_FileMap_toPosition(v_fileMap_336_, v___x_337_);
lean_dec(v___x_337_);
v_line_339_ = lean_ctor_get(v___x_338_, 0);
v_column_340_ = lean_ctor_get(v___x_338_, 1);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_338_);
if (v_isSharedCheck_368_ == 0)
{
v___x_342_ = v___x_338_;
v_isShared_343_ = v_isSharedCheck_368_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_column_340_);
lean_inc(v_line_339_);
lean_dec(v___x_338_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_368_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_347_; 
v___x_344_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3);
v___x_345_ = l_Lean_MessageData_ofName(v_fst_331_);
if (v_isShared_343_ == 0)
{
lean_ctor_set_tag(v___x_342_, 8);
lean_ctor_set(v___x_342_, 1, v___x_345_);
lean_ctor_set(v___x_342_, 0, v___x_344_);
v___x_347_ = v___x_342_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_344_);
lean_ctor_set(v_reuseFailAlloc_367_, 1, v___x_345_);
v___x_347_ = v_reuseFailAlloc_367_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_348_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5);
if (v_isShared_335_ == 0)
{
lean_ctor_set_tag(v___x_334_, 8);
lean_ctor_set(v___x_334_, 1, v___x_348_);
lean_ctor_set(v___x_334_, 0, v___x_347_);
v___x_350_ = v___x_334_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_347_);
lean_ctor_set(v_reuseFailAlloc_366_, 1, v___x_348_);
v___x_350_ = v_reuseFailAlloc_366_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_351_ = l_Nat_reprFast(v_line_339_);
lean_dec(v_line_339_);
if (v_isShared_329_ == 0)
{
lean_ctor_set_tag(v___x_328_, 3);
lean_ctor_set(v___x_328_, 0, v___x_351_);
v___x_353_ = v___x_328_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_351_);
v___x_353_ = v_reuseFailAlloc_365_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
v___x_355_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_350_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7);
v___x_357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_355_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = l_Nat_reprFast(v_column_340_);
lean_dec(v_column_340_);
v___x_359_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
v___x_360_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
v___x_361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_357_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9);
v___x_363_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_361_);
lean_ctor_set(v___x_363_, 1, v___x_362_);
v___x_364_ = l_Lean_MessageData_note(v___x_363_);
v_note_308_ = v___x_364_;
v___y_309_ = v_a_302_;
v___y_310_ = v_a_303_;
v___y_311_ = v_a_304_;
v___y_312_ = v_a_305_;
goto v___jp_307_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_MessageData_nil;
v_note_308_ = v___x_325_;
v___y_309_ = v_a_302_;
v___y_310_ = v_a_303_;
v___y_311_ = v_a_304_;
v___y_312_ = v_a_305_;
goto v___jp_307_;
}
v___jp_307_:
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; uint8_t v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___y_323_; uint8_t v___y_324_; 
v___x_313_ = lean_nat_add(v_srcOffset_298_, v_p_300_);
v___x_314_ = lean_unsigned_to_nat(1u);
v___x_315_ = lean_nat_add(v___x_313_, v___x_314_);
v___x_316_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_316_, 0, v___x_313_);
lean_ctor_set(v___x_316_, 1, v___x_315_);
v___x_317_ = 1;
v___x_318_ = l_Lean_Syntax_ofRange(v___x_316_, v___x_317_);
v___x_319_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1);
v___x_320_ = l_Lean_indentD(v_msg_301_);
v___x_321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_321_, 0, v___x_319_);
lean_ctor_set(v___x_321_, 1, v___x_320_);
v___x_322_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v_note_308_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v___x_318_, v___x_322_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
lean_dec(v___x_318_);
struct lean_results_1 _res = {v___y_323_, v___y_324_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___boxed(lean_object* v_srcOffset_371_, lean_object* v_via_372_, lean_object* v_p_373_, lean_object* v_msg_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
lean_object* v_res_380_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_371_, v_via_372_, v_p_373_, v_msg_374_, v_a_375_, v_a_376_, v_a_377_, v_a_378_);
v_res_380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_380_, 0, _res.v0);
}
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
lean_dec(v_p_373_);
lean_dec(v_srcOffset_371_);
return v_res_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(lean_object* v_00_u03b1_381_, lean_object* v_ref_382_, lean_object* v_msg_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
return l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v_ref_382_, v_msg_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___boxed(lean_object* v_00_u03b1_391_, lean_object* v_ref_392_, lean_object* v_msg_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(v_00_u03b1_391_, v_ref_392_, v_msg_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v_ref_392_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(lean_object* v_00_u03b1_400_, lean_object* v_msg_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___boxed(lean_object* v_00_u03b1_409_, lean_object* v_msg_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_){
_start:
{
lean_object* v_res_416_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(v_00_u03b1_409_, v_msg_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v_res_416_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_416_, 0, _res.v0);
}
lean_dec(v___y_414_);
lean_dec_ref(v___y_413_);
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
return v_res_416_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0));
v___x_419_ = l_Lean_stringToMessageData(v___x_418_);
return v___x_419_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2));
v___x_422_ = l_Lean_stringToMessageData(v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(lean_object* v_srcOffset_423_, lean_object* v_via_424_, lean_object* v_p_425_, lean_object* v_t_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_){
_start:
{
lean_object* v___x_432_; 
lean_inc_ref(v_t_426_);
v___x_432_ = lean_infer_type(v_t_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_);
if (lean_ptr_tag(v___x_432_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_434_; 
v_a_433_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_a_433_);
lean_dec_ref_known(v___x_432_, 1);
v___x_434_ = lean_whnf(v_a_433_, v_a_427_, v_a_428_, v_a_429_, v_a_430_);
if (lean_ptr_tag(v___x_434_) == 0)
{
lean_object* v_a_435_; uint8_t v___x_436_; 
v_a_435_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_a_435_);
lean_dec_ref_known(v___x_434_, 1);
v___x_436_ = l_Lean_Expr_isSort(v_a_435_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_437_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1);
v___x_438_ = l_Lean_indentExpr(v_t_426_);
v___x_439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_439_, 0, v___x_437_);
lean_ctor_set(v___x_439_, 1, v___x_438_);
v___x_440_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3);
v___x_441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_441_, 0, v___x_439_);
lean_ctor_set(v___x_441_, 1, v___x_440_);
v___x_442_ = l_Lean_indentExpr(v_a_435_);
v___x_443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_443_, 0, v___x_441_);
lean_ctor_set(v___x_443_, 1, v___x_442_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_423_, v_via_424_, v_p_425_, v___x_443_, v_a_427_, v_a_428_, v_a_429_, v_a_430_);
}
else
{
lean_object* v___x_446_; uint8_t v_tag_447_; 
lean_dec(v_a_435_);
lean_dec_ref(v_t_426_);
lean_dec(v_via_424_);
v___x_446_ = lean_box(0);
v_tag_447_ = 0;
struct lean_results_1 _res = {v___x_446_, v_tag_447_};
return _res;
}
}
else
{
lean_object* v_a_448_; uint8_t v_tag_449_; 
lean_dec_ref(v_t_426_);
lean_dec(v_via_424_);
v_a_448_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v___x_434_, 1);
v_tag_449_ = 1;
struct lean_results_1 _res = {v_a_448_, v_tag_449_};
return _res;
}
}
else
{
lean_object* v_a_450_; uint8_t v_tag_451_; 
lean_dec_ref(v_t_426_);
lean_dec(v_via_424_);
v_a_450_ = lean_ctor_get(v___x_432_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_432_, 1);
v_tag_451_ = 1;
struct lean_results_1 _res = {v_a_450_, v_tag_451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___boxed(lean_object* v_srcOffset_452_, lean_object* v_via_453_, lean_object* v_p_454_, lean_object* v_t_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_452_, v_via_453_, v_p_454_, v_t_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_p_454_);
lean_dec(v_srcOffset_452_);
return v_res_461_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3(void){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_466_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__2));
v___x_467_ = l_Lean_stringToMessageData(v___x_466_);
return v___x_467_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; 
v___x_469_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__4));
v___x_470_ = l_Lean_stringToMessageData(v___x_469_);
return v___x_470_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__6));
v___x_473_ = l_Lean_stringToMessageData(v___x_472_);
return v___x_473_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_475_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__8));
v___x_476_ = l_Lean_stringToMessageData(v___x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(lean_object* v_a_477_, lean_object* v_ty_478_){
_start:
{
if (lean_ptr_tag(v_a_477_) == 9)
{
lean_object* v_a_479_; 
v_a_479_ = lean_ctor_get(v_a_477_, 0);
lean_inc_ref(v_a_479_);
lean_dec_ref_known(v_a_477_, 1);
if (lean_ptr_tag(v_a_479_) == 0)
{
lean_object* v_val_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_504_; 
v_val_480_ = lean_ctor_get(v_a_479_, 0);
v_isSharedCheck_504_ = !lean_is_exclusive(v_a_479_);
if (v_isSharedCheck_504_ == 0)
{
v___x_482_ = v_a_479_;
v_isShared_483_ = v_isSharedCheck_504_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_val_480_);
lean_dec(v_a_479_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_504_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__1));
v___x_485_ = l_Lean_Expr_isConstOf(v_ty_478_, v___x_484_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_486_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3);
v___x_487_ = l_Nat_reprFast(v_val_480_);
lean_dec(v_val_480_);
if (v_isShared_483_ == 0)
{
lean_ctor_set_tag(v___x_482_, 3);
lean_ctor_set(v___x_482_, 0, v___x_487_);
v___x_489_ = v___x_482_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_502_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_490_, 0, v___x_489_);
lean_inc_ref(v___x_490_);
v___x_491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_486_);
lean_ctor_set(v___x_491_, 1, v___x_490_);
v___x_492_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5);
v___x_493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_491_);
lean_ctor_set(v___x_493_, 1, v___x_492_);
v___x_494_ = l_Lean_indentExpr(v_ty_478_);
v___x_495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_493_);
lean_ctor_set(v___x_495_, 1, v___x_494_);
v___x_496_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7);
v___x_497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_495_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
v___x_498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v___x_490_);
v___x_499_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9);
v___x_500_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_500_, 0, v___x_498_);
lean_ctor_set(v___x_500_, 1, v___x_499_);
v___x_501_ = l_Lean_MessageData_hint_x27(v___x_500_);
return v___x_501_;
}
}
else
{
lean_object* v___x_503_; 
lean_del_object(v___x_482_);
lean_dec(v_val_480_);
lean_dec_ref(v_ty_478_);
v___x_503_ = l_Lean_MessageData_nil;
return v___x_503_;
}
}
}
else
{
lean_object* v___x_505_; 
lean_dec_ref(v_a_479_);
lean_dec_ref(v_ty_478_);
v___x_505_ = l_Lean_MessageData_nil;
return v___x_505_;
}
}
else
{
lean_object* v___x_506_; 
lean_dec_ref(v_ty_478_);
lean_dec_ref(v_a_477_);
v___x_506_ = l_Lean_MessageData_nil;
return v___x_506_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(lean_object* v_k_507_, lean_object* v_b_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v___x_514_; 
lean_inc(v___y_512_);
lean_inc_ref(v___y_511_);
lean_inc(v___y_510_);
lean_inc_ref(v___y_509_);
v___x_514_ = lean_apply_6(v_k_507_, v_b_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_514_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_514_);
lean_dec_ref(v___x_514_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_515_, lean_object* v_b_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_res_522_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(v_k_515_, v_b_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(lean_object* v_name_523_, uint8_t v_bi_524_, lean_object* v_type_525_, lean_object* v_k_526_, uint8_t v_kind_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
lean_object* v___f_533_; lean_object* v___y_534_; uint8_t v___y_535_; 
v___f_533_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_533_, 0, v_k_526_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_523_, v_bi_524_, v_type_525_, v___f_533_, v_kind_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_);
v___y_534_ = _res.v0;
v___y_535_ = _res.v1;
}
if (v___y_535_ == 0)
{
uint8_t v_tag_536_; 
v_tag_536_ = 0;
struct lean_results_1 _res = {v___y_534_, v_tag_536_};
return _res;
}
else
{
uint8_t v_tag_537_; 
v_tag_537_ = 1;
struct lean_results_1 _res = {v___y_534_, v_tag_537_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___boxed(lean_object* v_name_538_, lean_object* v_bi_539_, lean_object* v_type_540_, lean_object* v_k_541_, lean_object* v_kind_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
uint8_t v_bi_boxed_548_; uint8_t v_kind_boxed_549_; lean_object* v_res_550_; 
v_bi_boxed_548_ = lean_unbox(v_bi_539_);
v_kind_boxed_549_ = lean_unbox(v_kind_542_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_name_538_, v_bi_boxed_548_, v_type_540_, v_k_541_, v_kind_boxed_549_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(lean_object* v_00_u03b1_551_, lean_object* v_name_552_, uint8_t v_bi_553_, lean_object* v_type_554_, lean_object* v_k_555_, uint8_t v_kind_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_name_552_, v_bi_553_, v_type_554_, v_k_555_, v_kind_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___boxed(lean_object* v_00_u03b1_564_, lean_object* v_name_565_, lean_object* v_bi_566_, lean_object* v_type_567_, lean_object* v_k_568_, lean_object* v_kind_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
uint8_t v_bi_boxed_575_; uint8_t v_kind_boxed_576_; lean_object* v_res_577_; 
v_bi_boxed_575_ = lean_unbox(v_bi_566_);
v_kind_boxed_576_ = lean_unbox(v_kind_569_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(v_00_u03b1_564_, v_name_565_, v_bi_boxed_575_, v_type_567_, v_k_568_, v_kind_boxed_576_, v___y_570_, v___y_571_, v___y_572_, v___y_573_);
v_res_577_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_577_, 0, _res.v0);
}
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec_ref(v___y_570_);
return v_res_577_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(lean_object* v_name_578_, lean_object* v_type_579_, lean_object* v_val_580_, lean_object* v_k_581_, uint8_t v_nondep_582_, uint8_t v_kind_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v___f_589_; lean_object* v___y_590_; uint8_t v___y_591_; 
v___f_589_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_589_, 0, v_k_581_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_578_, v_type_579_, v_val_580_, v___f_589_, v_nondep_582_, v_kind_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_590_ = _res.v0;
v___y_591_ = _res.v1;
}
if (v___y_591_ == 0)
{
uint8_t v_tag_592_; 
v_tag_592_ = 0;
struct lean_results_1 _res = {v___y_590_, v_tag_592_};
return _res;
}
else
{
uint8_t v_tag_593_; 
v_tag_593_ = 1;
struct lean_results_1 _res = {v___y_590_, v_tag_593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg___boxed(lean_object* v_name_594_, lean_object* v_type_595_, lean_object* v_val_596_, lean_object* v_k_597_, lean_object* v_nondep_598_, lean_object* v_kind_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
uint8_t v_nondep_boxed_605_; uint8_t v_kind_boxed_606_; lean_object* v_res_607_; 
v_nondep_boxed_605_ = lean_unbox(v_nondep_598_);
v_kind_boxed_606_ = lean_unbox(v_kind_599_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v_name_594_, v_type_595_, v_val_596_, v_k_597_, v_nondep_boxed_605_, v_kind_boxed_606_, v___y_600_, v___y_601_, v___y_602_, v___y_603_);
v_res_607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_607_, 0, _res.v0);
}
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
return v_res_607_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(lean_object* v_00_u03b1_608_, lean_object* v_name_609_, lean_object* v_type_610_, lean_object* v_val_611_, lean_object* v_k_612_, uint8_t v_nondep_613_, uint8_t v_kind_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v_name_609_, v_type_610_, v_val_611_, v_k_612_, v_nondep_613_, v_kind_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___boxed(lean_object* v_00_u03b1_622_, lean_object* v_name_623_, lean_object* v_type_624_, lean_object* v_val_625_, lean_object* v_k_626_, lean_object* v_nondep_627_, lean_object* v_kind_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
uint8_t v_nondep_boxed_634_; uint8_t v_kind_boxed_635_; lean_object* v_res_636_; 
v_nondep_boxed_634_ = lean_unbox(v_nondep_627_);
v_kind_boxed_635_ = lean_unbox(v_kind_628_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(v_00_u03b1_622_, v_name_623_, v_type_624_, v_val_625_, v_k_626_, v_nondep_boxed_634_, v_kind_boxed_635_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
v_res_636_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_636_, 0, _res.v0);
}
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
return v_res_636_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(size_t v_a_637_, lean_object* v_x_638_){
_start:
{
if (!lean_is_scalar(v_x_638_))
{
lean_object* v_key_640_; lean_object* v_tail_641_; size_t v___x_642_; uint8_t v___x_643_; 
v_key_640_ = lean_ctor_get(v_x_638_, 0);
v_tail_641_ = lean_ctor_get(v_x_638_, 2);
v___x_642_ = lean_unbox_usize(v_key_640_);
v___x_643_ = lean_usize_dec_eq(v___x_642_, v_a_637_);
if (v___x_643_ == 0)
{
v_x_638_ = v_tail_641_;
goto _start;
}
else
{
return v___x_643_;
}
}
else
{
uint8_t v___x_639_; 
v___x_639_ = 0;
return v___x_639_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_645_, lean_object* v_x_646_){
_start:
{
size_t v_a_boxed_647_; uint8_t v_res_648_; lean_object* v_r_649_; 
v_a_boxed_647_ = lean_unbox_usize(v_a_645_);
lean_dec(v_a_645_);
v_res_648_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_boxed_647_, v_x_646_);
lean_dec(v_x_646_);
v_r_649_ = lean_box(v_res_648_);
return v_r_649_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(lean_object* v_x_650_, lean_object* v_x_651_){
_start:
{
if (!lean_is_scalar(v_x_651_))
{
lean_object* v_key_652_; lean_object* v_value_653_; lean_object* v_tail_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_678_; 
v_key_652_ = lean_ctor_get(v_x_651_, 0);
v_value_653_ = lean_ctor_get(v_x_651_, 1);
v_tail_654_ = lean_ctor_get(v_x_651_, 2);
v_isSharedCheck_678_ = !lean_is_exclusive(v_x_651_);
if (v_isSharedCheck_678_ == 0)
{
v___x_656_ = v_x_651_;
v_isShared_657_ = v_isSharedCheck_678_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_tail_654_);
lean_inc(v_value_653_);
lean_inc(v_key_652_);
lean_dec(v_x_651_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_678_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_658_; size_t v___x_659_; uint64_t v___x_660_; uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v_fold_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; size_t v___x_667_; size_t v___x_668_; size_t v___x_669_; size_t v___x_670_; size_t v___x_671_; lean_object* v___x_672_; lean_object* v___x_674_; 
v___x_658_ = lean_array_get_size(v_x_650_);
v___x_659_ = lean_unbox_usize(v_key_652_);
v___x_660_ = lean_usize_to_uint64(v___x_659_);
v___x_661_ = 32ULL;
v___x_662_ = lean_uint64_shift_right(v___x_660_, v___x_661_);
v_fold_663_ = lean_uint64_xor(v___x_660_, v___x_662_);
v___x_664_ = 16ULL;
v___x_665_ = lean_uint64_shift_right(v_fold_663_, v___x_664_);
v___x_666_ = lean_uint64_xor(v_fold_663_, v___x_665_);
v___x_667_ = lean_uint64_to_usize(v___x_666_);
v___x_668_ = lean_usize_of_nat(v___x_658_);
v___x_669_ = ((size_t)1ULL);
v___x_670_ = lean_usize_sub(v___x_668_, v___x_669_);
v___x_671_ = lean_usize_land(v___x_667_, v___x_670_);
v___x_672_ = lean_array_uget_borrowed(v_x_650_, v___x_671_);
lean_inc(v___x_672_);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 2, v___x_672_);
v___x_674_ = v___x_656_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_key_652_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_value_653_);
lean_ctor_set(v_reuseFailAlloc_677_, 2, v___x_672_);
v___x_674_ = v_reuseFailAlloc_677_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; 
v___x_675_ = lean_array_uset(v_x_650_, v___x_671_, v___x_674_);
v_x_650_ = v___x_675_;
v_x_651_ = v_tail_654_;
goto _start;
}
}
}
else
{
return v_x_650_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(lean_object* v_i_679_, lean_object* v_source_680_, lean_object* v_target_681_){
_start:
{
lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_682_ = lean_array_get_size(v_source_680_);
v___x_683_ = lean_nat_dec_lt(v_i_679_, v___x_682_);
if (v___x_683_ == 0)
{
lean_dec_ref(v_source_680_);
lean_dec(v_i_679_);
return v_target_681_;
}
else
{
lean_object* v_xs_684_; lean_object* v_es_685_; lean_object* v___x_686_; lean_object* v_source_687_; lean_object* v_target_688_; lean_object* v___x_689_; lean_object* v___x_690_; 
v_xs_684_ = lean_ensure_exclusive_array(v_source_680_);
v_es_685_ = lean_array_fget_borrowed(v_xs_684_, v_i_679_);
v___x_686_ = lean_box(0);
v_source_687_ = lean_array_fset_exclusive_no_dec(v_xs_684_, v_i_679_, v___x_686_);
v_target_688_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(v_target_681_, v_es_685_);
v___x_689_ = lean_unsigned_to_nat(1u);
v___x_690_ = lean_nat_add(v_i_679_, v___x_689_);
lean_dec(v_i_679_);
v_i_679_ = v___x_690_;
v_source_680_ = v_source_687_;
v_target_681_ = v_target_688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(lean_object* v_data_692_){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v_nbuckets_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_693_ = lean_array_get_size(v_data_692_);
v___x_694_ = lean_unsigned_to_nat(2u);
v_nbuckets_695_ = lean_nat_mul(v___x_693_, v___x_694_);
v___x_696_ = lean_unsigned_to_nat(0u);
v___x_697_ = lean_box(0);
v___x_698_ = lean_mk_array(v_nbuckets_695_, v___x_697_);
v___x_699_ = lean_array_propagate_mark(v_data_692_, v___x_698_);
v___x_700_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(v___x_696_, v_data_692_, v___x_699_);
return v___x_700_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(lean_object* v_m_701_, size_t v_a_702_, lean_object* v_b_703_){
_start:
{
lean_object* v_size_704_; lean_object* v_buckets_705_; lean_object* v___x_706_; uint64_t v___x_707_; uint64_t v___x_708_; uint64_t v___x_709_; uint64_t v_fold_710_; uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v___x_713_; size_t v___x_714_; size_t v___x_715_; size_t v___x_716_; size_t v___x_717_; size_t v___x_718_; lean_object* v_bkt_719_; uint8_t v___x_720_; 
v_size_704_ = lean_ctor_get(v_m_701_, 0);
v_buckets_705_ = lean_ctor_get(v_m_701_, 1);
v___x_706_ = lean_array_get_size(v_buckets_705_);
v___x_707_ = lean_usize_to_uint64(v_a_702_);
v___x_708_ = 32ULL;
v___x_709_ = lean_uint64_shift_right(v___x_707_, v___x_708_);
v_fold_710_ = lean_uint64_xor(v___x_707_, v___x_709_);
v___x_711_ = 16ULL;
v___x_712_ = lean_uint64_shift_right(v_fold_710_, v___x_711_);
v___x_713_ = lean_uint64_xor(v_fold_710_, v___x_712_);
v___x_714_ = lean_uint64_to_usize(v___x_713_);
v___x_715_ = lean_usize_of_nat(v___x_706_);
v___x_716_ = ((size_t)1ULL);
v___x_717_ = lean_usize_sub(v___x_715_, v___x_716_);
v___x_718_ = lean_usize_land(v___x_714_, v___x_717_);
v_bkt_719_ = lean_array_uget_borrowed(v_buckets_705_, v___x_718_);
v___x_720_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_702_, v_bkt_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_742_; 
lean_inc_ref(v_buckets_705_);
lean_inc(v_size_704_);
v_isSharedCheck_742_ = !lean_is_exclusive(v_m_701_);
if (v_isSharedCheck_742_ == 0)
{
lean_object* v_unused_743_; lean_object* v_unused_744_; 
v_unused_743_ = lean_ctor_get(v_m_701_, 1);
lean_dec(v_unused_743_);
v_unused_744_ = lean_ctor_get(v_m_701_, 0);
lean_dec(v_unused_744_);
v___x_722_ = v_m_701_;
v_isShared_723_ = v_isSharedCheck_742_;
goto v_resetjp_721_;
}
else
{
lean_dec(v_m_701_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_742_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_724_; lean_object* v_size_x27_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v_buckets_x27_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_724_ = lean_unsigned_to_nat(1u);
v_size_x27_725_ = lean_nat_add(v_size_704_, v___x_724_);
lean_dec(v_size_704_);
v___x_726_ = lean_box_usize(v_a_702_);
lean_inc(v_bkt_719_);
v___x_727_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
lean_ctor_set(v___x_727_, 1, v_b_703_);
lean_ctor_set(v___x_727_, 2, v_bkt_719_);
v_buckets_x27_728_ = lean_array_uset(v_buckets_705_, v___x_718_, v___x_727_);
v___x_729_ = lean_unsigned_to_nat(4u);
v___x_730_ = lean_nat_mul(v_size_x27_725_, v___x_729_);
v___x_731_ = lean_unsigned_to_nat(3u);
v___x_732_ = lean_nat_div(v___x_730_, v___x_731_);
lean_dec(v___x_730_);
v___x_733_ = lean_array_get_size(v_buckets_x27_728_);
v___x_734_ = lean_nat_dec_le(v___x_732_, v___x_733_);
lean_dec(v___x_732_);
if (v___x_734_ == 0)
{
lean_object* v_val_735_; lean_object* v___x_737_; 
v_val_735_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(v_buckets_x27_728_);
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 1, v_val_735_);
lean_ctor_set(v___x_722_, 0, v_size_x27_725_);
v___x_737_ = v___x_722_;
goto v_reusejp_736_;
}
else
{
lean_object* v_reuseFailAlloc_738_; 
v_reuseFailAlloc_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_738_, 0, v_size_x27_725_);
lean_ctor_set(v_reuseFailAlloc_738_, 1, v_val_735_);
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
lean_object* v___x_740_; 
if (v_isShared_723_ == 0)
{
lean_ctor_set(v___x_722_, 1, v_buckets_x27_728_);
lean_ctor_set(v___x_722_, 0, v_size_x27_725_);
v___x_740_ = v___x_722_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_size_x27_725_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v_buckets_x27_728_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
}
else
{
lean_dec(v_b_703_);
return v_m_701_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg___boxed(lean_object* v_m_745_, lean_object* v_a_746_, lean_object* v_b_747_){
_start:
{
size_t v_a_boxed_748_; lean_object* v_res_749_; 
v_a_boxed_748_ = lean_unbox_usize(v_a_746_);
lean_dec(v_a_746_);
v_res_749_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v_m_745_, v_a_boxed_748_, v_b_747_);
return v_res_749_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(lean_object* v_m_750_, size_t v_a_751_){
_start:
{
lean_object* v_buckets_752_; lean_object* v___x_753_; uint64_t v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v_fold_757_; uint64_t v___x_758_; uint64_t v___x_759_; uint64_t v___x_760_; size_t v___x_761_; size_t v___x_762_; size_t v___x_763_; size_t v___x_764_; size_t v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_buckets_752_ = lean_ctor_get(v_m_750_, 1);
v___x_753_ = lean_array_get_size(v_buckets_752_);
v___x_754_ = lean_usize_to_uint64(v_a_751_);
v___x_755_ = 32ULL;
v___x_756_ = lean_uint64_shift_right(v___x_754_, v___x_755_);
v_fold_757_ = lean_uint64_xor(v___x_754_, v___x_756_);
v___x_758_ = 16ULL;
v___x_759_ = lean_uint64_shift_right(v_fold_757_, v___x_758_);
v___x_760_ = lean_uint64_xor(v_fold_757_, v___x_759_);
v___x_761_ = lean_uint64_to_usize(v___x_760_);
v___x_762_ = lean_usize_of_nat(v___x_753_);
v___x_763_ = ((size_t)1ULL);
v___x_764_ = lean_usize_sub(v___x_762_, v___x_763_);
v___x_765_ = lean_usize_land(v___x_761_, v___x_764_);
v___x_766_ = lean_array_uget_borrowed(v_buckets_752_, v___x_765_);
v___x_767_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_751_, v___x_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg___boxed(lean_object* v_m_768_, lean_object* v_a_769_){
_start:
{
size_t v_a_boxed_770_; uint8_t v_res_771_; lean_object* v_r_772_; 
v_a_boxed_770_ = lean_unbox_usize(v_a_769_);
lean_dec(v_a_769_);
v_res_771_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v_m_768_, v_a_boxed_770_);
lean_dec_ref(v_m_768_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(size_t v_a_773_, lean_object* v_x_774_){
_start:
{
if (!lean_is_scalar(v_x_774_))
{
lean_object* v_key_776_; lean_object* v_value_777_; lean_object* v_tail_778_; size_t v___x_779_; uint8_t v___x_780_; 
v_key_776_ = lean_ctor_get(v_x_774_, 0);
v_value_777_ = lean_ctor_get(v_x_774_, 1);
v_tail_778_ = lean_ctor_get(v_x_774_, 2);
v___x_779_ = lean_unbox_usize(v_key_776_);
v___x_780_ = lean_usize_dec_eq(v___x_779_, v_a_773_);
if (v___x_780_ == 0)
{
v_x_774_ = v_tail_778_;
goto _start;
}
else
{
lean_object* v___x_782_; 
lean_inc(v_value_777_);
v___x_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_782_, 0, v_value_777_);
return v___x_782_;
}
}
else
{
lean_object* v___x_775_; 
v___x_775_ = lean_box(0);
return v___x_775_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg___boxed(lean_object* v_a_783_, lean_object* v_x_784_){
_start:
{
size_t v_a_boxed_785_; lean_object* v_res_786_; 
v_a_boxed_785_ = lean_unbox_usize(v_a_783_);
lean_dec(v_a_783_);
v_res_786_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_boxed_785_, v_x_784_);
lean_dec(v_x_784_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(lean_object* v_m_787_, size_t v_a_788_){
_start:
{
lean_object* v_buckets_789_; lean_object* v___x_790_; uint64_t v___x_791_; uint64_t v___x_792_; uint64_t v___x_793_; uint64_t v_fold_794_; uint64_t v___x_795_; uint64_t v___x_796_; uint64_t v___x_797_; size_t v___x_798_; size_t v___x_799_; size_t v___x_800_; size_t v___x_801_; size_t v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v_buckets_789_ = lean_ctor_get(v_m_787_, 1);
v___x_790_ = lean_array_get_size(v_buckets_789_);
v___x_791_ = lean_usize_to_uint64(v_a_788_);
v___x_792_ = 32ULL;
v___x_793_ = lean_uint64_shift_right(v___x_791_, v___x_792_);
v_fold_794_ = lean_uint64_xor(v___x_791_, v___x_793_);
v___x_795_ = 16ULL;
v___x_796_ = lean_uint64_shift_right(v_fold_794_, v___x_795_);
v___x_797_ = lean_uint64_xor(v_fold_794_, v___x_796_);
v___x_798_ = lean_uint64_to_usize(v___x_797_);
v___x_799_ = lean_usize_of_nat(v___x_790_);
v___x_800_ = ((size_t)1ULL);
v___x_801_ = lean_usize_sub(v___x_799_, v___x_800_);
v___x_802_ = lean_usize_land(v___x_798_, v___x_801_);
v___x_803_ = lean_array_uget_borrowed(v_buckets_789_, v___x_802_);
v___x_804_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_788_, v___x_803_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg___boxed(lean_object* v_m_805_, lean_object* v_a_806_){
_start:
{
size_t v_a_boxed_807_; lean_object* v_res_808_; 
v_a_boxed_807_ = lean_unbox_usize(v_a_806_);
lean_dec(v_a_806_);
v_res_808_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_m_805_, v_a_boxed_807_);
lean_dec_ref(v_m_805_);
return v_res_808_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__0));
v___x_811_ = l_Lean_stringToMessageData(v___x_810_);
return v___x_811_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_813_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__2));
v___x_814_ = l_Lean_stringToMessageData(v___x_813_);
return v___x_814_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_816_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__4));
v___x_817_ = l_Lean_stringToMessageData(v___x_816_);
return v___x_817_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__6));
v___x_820_ = l_Lean_stringToMessageData(v___x_819_);
return v___x_820_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9(void){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__8));
v___x_823_ = l_Lean_stringToMessageData(v___x_822_);
return v___x_823_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(lean_object* v___y_824_, lean_object* v___x_825_, lean_object* v_srcOffset_826_, lean_object* v_snd_827_, lean_object* v_fst_828_, lean_object* v_range_829_, lean_object* v_b_830_, lean_object* v_i_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v_stop_837_; lean_object* v_step_838_; lean_object* v_a_840_; lean_object* v___y_845_; lean_object* v___y_846_; uint8_t v___x_848_; 
v_stop_837_ = lean_ctor_get(v_range_829_, 1);
v_step_838_ = lean_ctor_get(v_range_829_, 2);
v___x_848_ = lean_nat_dec_lt(v_i_831_, v_stop_837_);
if (v___x_848_ == 0)
{
uint8_t v_tag_849_; 
lean_dec(v_i_831_);
lean_dec(v_snd_827_);
lean_dec_ref(v___x_825_);
v_tag_849_ = 0;
struct lean_results_1 _res = {v_b_830_, v_tag_849_};
return _res;
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v_fty_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; uint8_t v___x_903_; 
v___x_850_ = l_Lean_instInhabitedExpr;
v___x_851_ = lean_unsigned_to_nat(1u);
v___x_852_ = lean_unsigned_to_nat(0u);
v___x_903_ = l_Lean_Expr_isForall(v_b_830_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; 
v___x_904_ = lean_whnf(v_b_830_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
if (lean_ptr_tag(v___x_904_) == 0)
{
lean_object* v_a_905_; 
v_a_905_ = lean_ctor_get(v___x_904_, 0);
lean_inc(v_a_905_);
lean_dec_ref_known(v___x_904_, 1);
v_fty_854_ = v_a_905_;
v___y_855_ = v___y_832_;
v___y_856_ = v___y_833_;
v___y_857_ = v___y_834_;
v___y_858_ = v___y_835_;
goto v___jp_853_;
}
else
{
lean_dec(v_i_831_);
lean_dec(v_snd_827_);
lean_dec_ref(v___x_825_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_904_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_904_);
lean_dec_ref(v___x_904_);
return _res;
}
}
else
{
v_fty_854_ = v_b_830_;
v___y_855_ = v___y_832_;
v___y_856_ = v___y_833_;
v___y_857_ = v___y_834_;
v___y_858_ = v___y_835_;
goto v___jp_853_;
}
v___jp_853_:
{
if (lean_ptr_tag(v_fty_854_) == 7)
{
lean_object* v_binderType_859_; lean_object* v_body_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v_binderType_859_ = lean_ctor_get(v_fty_854_, 1);
lean_inc_ref(v_binderType_859_);
v_body_860_ = lean_ctor_get(v_fty_854_, 2);
lean_inc_ref(v_body_860_);
lean_dec_ref_known(v_fty_854_, 3);
v___x_861_ = lean_array_get_borrowed(v___x_850_, v___y_824_, v_i_831_);
lean_inc(v___x_861_);
v___x_862_ = lean_infer_type(v___x_861_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
if (lean_ptr_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; lean_object* v___y_864_; uint8_t v___y_865_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc_n(v_a_863_, 2);
lean_dec_ref_known(v___x_862_, 1);
lean_inc_ref(v_binderType_859_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_859_, v_a_863_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_864_ = _res.v0;
v___y_865_ = _res.v1;
}
if (v___y_865_ == 0)
{
uint8_t v___x_866_; 
v___x_866_ = lean_unbox(v___y_864_);
lean_dec(v___y_864_);
if (v___x_866_ == 0)
{
lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___y_887_; uint8_t v___y_888_; uint8_t v_tag_889_; 
lean_dec_ref(v_body_860_);
v___x_867_ = lean_nat_add(v_i_831_, v___x_851_);
lean_dec(v_i_831_);
v___x_868_ = l_Array_extract___redArg(v___y_824_, v___x_852_, v___x_867_);
v___x_869_ = l_Lean_mkAppN(v___x_825_, v___x_868_);
lean_dec_ref(v___x_868_);
v___x_870_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1);
v___x_871_ = l_Lean_indentExpr(v___x_869_);
v___x_872_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_872_, 0, v___x_870_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
v___x_873_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3);
v___x_874_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_872_);
lean_ctor_set(v___x_874_, 1, v___x_873_);
lean_inc_n(v___x_861_, 2);
v___x_875_ = l_Lean_indentExpr(v___x_861_);
v___x_876_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_874_);
lean_ctor_set(v___x_876_, 1, v___x_875_);
v___x_877_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5);
v___x_878_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_876_);
lean_ctor_set(v___x_878_, 1, v___x_877_);
v___x_879_ = l_Lean_indentExpr(v_a_863_);
v___x_880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_878_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
v___x_881_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7);
v___x_882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_882_, 0, v___x_880_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
lean_inc_ref(v_binderType_859_);
v___x_883_ = l_Lean_indentExpr(v_binderType_859_);
v___x_884_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_884_, 0, v___x_882_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v___x_885_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(v___x_861_, v_binderType_859_);
v___x_886_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_884_);
lean_ctor_set(v___x_886_, 1, v___x_885_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_826_, v_snd_827_, v_fst_828_, v___x_886_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
v_tag_889_ = 1;
struct lean_results_1 _res = {v___y_887_, v_tag_889_};
return _res;
}
else
{
lean_dec(v_a_863_);
lean_dec_ref(v_binderType_859_);
lean_inc(v___x_861_);
v___y_845_ = v___x_861_;
v___y_846_ = v_body_860_;
goto v___jp_844_;
}
}
else
{
uint8_t v_tag_890_; 
lean_dec(v_a_863_);
lean_dec_ref(v_body_860_);
lean_dec_ref(v_binderType_859_);
lean_dec(v_i_831_);
lean_dec(v_snd_827_);
lean_dec_ref(v___x_825_);
v_tag_890_ = 1;
struct lean_results_1 _res = {v___y_864_, v_tag_890_};
return _res;
}
}
else
{
lean_dec_ref(v_body_860_);
lean_dec_ref(v_binderType_859_);
lean_dec(v_i_831_);
lean_dec(v_snd_827_);
lean_dec_ref(v___x_825_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_862_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_862_);
lean_dec_ref(v___x_862_);
return _res;
}
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___y_900_; uint8_t v___y_901_; uint8_t v_tag_902_; 
v___x_891_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9);
v___x_892_ = l_Array_extract___redArg(v___y_824_, v___x_852_, v_i_831_);
v___x_893_ = l_Lean_mkAppN(v___x_825_, v___x_892_);
lean_dec_ref(v___x_892_);
v___x_894_ = l_Lean_indentExpr(v___x_893_);
v___x_895_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_895_, 0, v___x_891_);
lean_ctor_set(v___x_895_, 1, v___x_894_);
v___x_896_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3);
v___x_897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_895_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = l_Lean_indentExpr(v_fty_854_);
v___x_899_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_897_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_826_, v_snd_827_, v_fst_828_, v___x_899_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
v_tag_902_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_902_};
return _res;
}
}
}
v___jp_839_:
{
lean_object* v___x_841_; 
v___x_841_ = lean_nat_add(v_i_831_, v_step_838_);
lean_dec(v_i_831_);
v_b_830_ = v_a_840_;
v_i_831_ = v___x_841_;
goto _start;
}
v___jp_844_:
{
lean_object* v___x_847_; 
v___x_847_ = lean_expr_instantiate1(v___y_846_, v___y_845_);
lean_dec_ref(v___y_845_);
lean_dec_ref(v___y_846_);
v_a_840_ = v___x_847_;
goto v___jp_839_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___boxed(lean_object* v___y_906_, lean_object* v___x_907_, lean_object* v_srcOffset_908_, lean_object* v_snd_909_, lean_object* v_fst_910_, lean_object* v_range_911_, lean_object* v_b_912_, lean_object* v_i_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_){
_start:
{
lean_object* v_res_919_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_906_, v___x_907_, v_srcOffset_908_, v_snd_909_, v_fst_910_, v_range_911_, v_b_912_, v_i_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
lean_dec(v___y_917_);
lean_dec_ref(v___y_916_);
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec_ref(v_range_911_);
lean_dec(v_fst_910_);
lean_dec(v_srcOffset_908_);
lean_dec_ref(v___y_906_);
return v_res_919_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v_srcOffset_922_, lean_object* v_positions_923_, lean_object* v_metaUses_924_, lean_object* v_seen_925_, lean_object* v_keep_926_, lean_object* v_snd_927_, lean_object* v_fst_928_, lean_object* v_range_929_, lean_object* v_b_930_, lean_object* v_i_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
lean_object* v_stop_937_; lean_object* v_step_938_; uint8_t v___x_939_; 
v_stop_937_ = lean_ctor_get(v_range_929_, 1);
v_step_938_ = lean_ctor_get(v_range_929_, 2);
v___x_939_ = lean_nat_dec_lt(v_i_931_, v_stop_937_);
if (v___x_939_ == 0)
{
uint8_t v_tag_940_; 
lean_dec(v_i_931_);
lean_dec(v_fst_928_);
lean_dec(v_snd_927_);
lean_dec(v_keep_926_);
lean_dec(v_seen_925_);
lean_dec_ref(v_metaUses_924_);
lean_dec_ref(v_positions_923_);
lean_dec(v_srcOffset_922_);
v_tag_940_ = 0;
struct lean_results_1 _res = {v_b_930_, v_tag_940_};
return _res;
}
else
{
lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v___x_941_ = l_Lean_instInhabitedExpr;
v___x_942_ = lean_box(0);
v___x_943_ = lean_array_get_borrowed(v___x_941_, v___y_920_, v_i_931_);
v___x_944_ = lean_array_get_borrowed(v___x_941_, v___y_921_, v_i_931_);
lean_inc(v_fst_928_);
lean_inc(v___x_944_);
lean_inc(v___x_943_);
lean_inc(v_snd_927_);
lean_inc(v_keep_926_);
lean_inc(v_seen_925_);
lean_inc_ref(v_metaUses_924_);
lean_inc_ref(v_positions_923_);
lean_inc(v_srcOffset_922_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_922_, v_positions_923_, v_metaUses_924_, v_seen_925_, v_keep_926_, v_snd_927_, v___x_943_, v___x_944_, v_fst_928_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; 
lean_dec(v___y_945_);
v___x_947_ = lean_nat_add(v_i_931_, v_step_938_);
lean_dec(v_i_931_);
v_b_930_ = v___x_942_;
v_i_931_ = v___x_947_;
goto _start;
}
else
{
lean_dec(v_i_931_);
lean_dec(v_fst_928_);
lean_dec(v_snd_927_);
lean_dec(v_keep_926_);
lean_dec(v_seen_925_);
lean_dec_ref(v_metaUses_924_);
lean_dec_ref(v_positions_923_);
lean_dec(v_srcOffset_922_);
struct lean_results_1 _res = {v___y_945_, v___y_946_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed(lean_object* v_b_u2081_952_, lean_object* v_srcOffset_953_, lean_object* v_positions_954_, lean_object* v_metaUses_955_, lean_object* v_seen_956_, lean_object* v_keep_957_, lean_object* v_snd_958_, lean_object* v_b_959_, lean_object* v_fst_960_, lean_object* v_x_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(v_b_u2081_952_, v_srcOffset_953_, v_positions_954_, v_metaUses_955_, v_seen_956_, v_keep_957_, v_snd_958_, v_b_959_, v_fst_960_, v_x_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
v_res_967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_967_, 0, _res.v0);
}
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
lean_dec_ref(v_x_961_);
lean_dec_ref(v_b_u2081_952_);
return v_res_967_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(lean_object* v_body_968_, lean_object* v_srcOffset_969_, lean_object* v_positions_970_, lean_object* v_metaUses_971_, lean_object* v_seen_972_, lean_object* v_keep_973_, lean_object* v_snd_974_, lean_object* v_body_975_, lean_object* v_fst_976_, lean_object* v_x_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v___x_983_; 
v___x_983_ = lean_expr_instantiate1(v_body_968_, v_x_977_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_969_, v_positions_970_, v_metaUses_971_, v_seen_972_, v_keep_973_, v_snd_974_, v_body_975_, v___x_983_, v_fst_976_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed(lean_object* v_body_986_, lean_object* v_srcOffset_987_, lean_object* v_positions_988_, lean_object* v_metaUses_989_, lean_object* v_seen_990_, lean_object* v_keep_991_, lean_object* v_snd_992_, lean_object* v_body_993_, lean_object* v_fst_994_, lean_object* v_x_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_){
_start:
{
lean_object* v_res_1001_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(v_body_986_, v_srcOffset_987_, v_positions_988_, v_metaUses_989_, v_seen_990_, v_keep_991_, v_snd_992_, v_body_993_, v_fst_994_, v_x_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
v_res_1001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1001_, 0, _res.v0);
}
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec_ref(v_x_995_);
lean_dec_ref(v_body_986_);
return v_res_1001_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1));
v___x_1004_ = l_Lean_stringToMessageData(v___x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(lean_object* v_srcOffset_1005_, lean_object* v_positions_1006_, lean_object* v_metaUses_1007_, lean_object* v_seen_1008_, lean_object* v_keep_1009_, lean_object* v_via_1010_, lean_object* v_e_1011_, lean_object* v_e_u2081_1012_, lean_object* v_p_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1043_; lean_object* v___y_1044_; lean_object* v___y_1045_; lean_object* v___y_1046_; lean_object* v___y_1047_; lean_object* v___y_1048_; lean_object* v___y_1069_; lean_object* v___y_1070_; lean_object* v___y_1071_; lean_object* v___y_1072_; lean_object* v___y_1073_; uint8_t v___y_1079_; lean_object* v___y_1080_; lean_object* v___y_1081_; lean_object* v___y_1082_; lean_object* v___y_1083_; lean_object* v___y_1084_; lean_object* v___y_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v_n_1094_; lean_object* v_t_1095_; lean_object* v_b_1096_; uint8_t v_bi_1097_; lean_object* v_t_u2081_1098_; lean_object* v_b_u2081_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; lean_object* v___y_1103_; lean_object* v_fst_1113_; lean_object* v_snd_1114_; size_t v___x_1205_; lean_object* v___x_1206_; 
v___x_1205_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(v_e_1011_);
v___x_1206_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_positions_1006_, v___x_1205_);
if (!lean_is_scalar(v___x_1206_))
{
lean_object* v_val_1207_; lean_object* v___x_1208_; 
lean_dec(v_p_1013_);
lean_dec(v_via_1010_);
v_val_1207_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_val_1207_);
lean_dec_ref_known(v___x_1206_, 1);
v___x_1208_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_metaUses_1007_, v___x_1205_);
v_fst_1113_ = v_val_1207_;
v_snd_1114_ = v___x_1208_;
goto v___jp_1112_;
}
else
{
v_fst_1113_ = v_p_1013_;
v_snd_1114_ = v_via_1010_;
goto v___jp_1112_;
}
v___jp_1019_:
{
lean_object* v___x_1026_; lean_object* v___x_1027_; 
v___x_1026_ = lean_box(0);
v___x_1027_ = lean_infer_type(v_e_u2081_1012_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
if (lean_ptr_tag(v___x_1027_) == 0)
{
uint8_t v_tag_1028_; 
lean_dec_ref_known(v___x_1027_, 1);
lean_dec(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec(v_srcOffset_1005_);
v_tag_1028_ = 0;
struct lean_results_1 _res = {v___x_1026_, v_tag_1028_};
return _res;
}
else
{
lean_object* v_a_1029_; lean_object* v___x_1031_; uint8_t v_isShared_1032_; uint8_t v_isSharedCheck_1041_; 
v_a_1029_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1041_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1031_ = v___x_1027_;
v_isShared_1032_ = v_isSharedCheck_1041_;
goto v_resetjp_1030_;
}
else
{
lean_inc(v_a_1029_);
lean_dec(v___x_1027_);
v___x_1031_ = lean_box(0);
v_isShared_1032_ = v_isSharedCheck_1041_;
goto v_resetjp_1030_;
}
v_resetjp_1030_:
{
lean_object* v___x_1034_; 
lean_inc(v_a_1029_);
if (v_isShared_1032_ == 0)
{
v___x_1034_ = v___x_1031_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_a_1029_);
v___x_1034_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
uint8_t v___x_1035_; 
v___x_1035_ = l_Lean_Exception_isInterrupt(v_a_1029_);
if (v___x_1035_ == 0)
{
uint8_t v___x_1036_; 
lean_inc(v_a_1029_);
v___x_1036_ = l_Lean_Exception_isRuntime(v_a_1029_);
if (v___x_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
lean_dec_ref(v___x_1034_);
v___x_1037_ = l_Lean_Exception_toMessageData(v_a_1029_);
lean_dec(v_a_1029_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1005_, v___y_1021_, v___y_1020_, v___x_1037_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
lean_dec(v___y_1020_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1038_, v___y_1039_};
return _res;
}
else
{
lean_dec(v_a_1029_);
lean_dec(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1034_);
lean_dec_ref(v___x_1034_);
return _res;
}
}
else
{
lean_dec(v_a_1029_);
lean_dec(v___y_1021_);
lean_dec(v___y_1020_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1034_);
lean_dec_ref(v___x_1034_);
return _res;
}
}
}
}
}
v___jp_1042_:
{
lean_object* v___x_1049_; lean_object* v___y_1050_; uint8_t v___y_1051_; 
v___x_1049_ = l_Lean_Expr_getAppFn(v_e_1011_);
lean_dec_ref(v_e_1011_);
lean_inc(v___y_1043_);
lean_inc_ref(v___y_1044_);
lean_inc(v___y_1046_);
lean_inc(v_keep_1009_);
lean_inc(v_seen_1008_);
lean_inc_ref(v_metaUses_1007_);
lean_inc_ref(v_positions_1006_);
lean_inc(v_srcOffset_1005_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v___y_1046_, v___x_1049_, v___y_1044_, v___y_1043_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
if (v___y_1051_ == 0)
{
lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___y_1056_; uint8_t v___y_1057_; 
lean_dec(v___y_1050_);
v___x_1052_ = lean_unsigned_to_nat(0u);
v___x_1053_ = lean_array_get_size(v___y_1045_);
v___x_1054_ = lean_unsigned_to_nat(1u);
v___x_1055_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1055_, 0, v___x_1052_);
lean_ctor_set(v___x_1055_, 1, v___x_1053_);
lean_ctor_set(v___x_1055_, 2, v___x_1054_);
lean_inc(v___y_1043_);
lean_inc(v___y_1046_);
lean_inc(v_srcOffset_1005_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1045_, v___y_1048_, v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v___y_1046_, v___y_1043_, v___x_1055_, v___y_1047_, v___x_1052_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1056_ = _res.v0;
v___y_1057_ = _res.v1;
}
lean_dec_ref_known(v___x_1055_, 3);
lean_dec_ref(v___y_1045_);
if (v___y_1057_ == 0)
{
lean_object* v___x_1058_; 
lean_dec(v___y_1056_);
lean_inc_ref(v___y_1044_);
v___x_1058_ = lean_infer_type(v___y_1044_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
if (lean_ptr_tag(v___x_1058_) == 0)
{
lean_object* v_a_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___y_1062_; uint8_t v___y_1063_; 
v_a_1059_ = lean_ctor_get(v___x_1058_, 0);
lean_inc(v_a_1059_);
lean_dec_ref_known(v___x_1058_, 1);
v___x_1060_ = lean_array_get_size(v___y_1048_);
v___x_1061_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1061_, 0, v___x_1052_);
lean_ctor_set(v___x_1061_, 1, v___x_1060_);
lean_ctor_set(v___x_1061_, 2, v___x_1054_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_1048_, v___y_1044_, v_srcOffset_1005_, v___y_1046_, v___y_1043_, v___x_1061_, v_a_1059_, v___x_1052_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1062_ = _res.v0;
v___y_1063_ = _res.v1;
}
lean_dec_ref_known(v___x_1061_, 3);
lean_dec(v___y_1043_);
lean_dec(v_srcOffset_1005_);
lean_dec_ref(v___y_1048_);
if (v___y_1063_ == 0)
{
uint8_t v_tag_1064_; 
lean_dec(v___y_1062_);
v_tag_1064_ = 0;
struct lean_results_1 _res = {v___y_1047_, v_tag_1064_};
return _res;
}
else
{
uint8_t v_tag_1065_; 
v_tag_1065_ = 1;
struct lean_results_1 _res = {v___y_1062_, v_tag_1065_};
return _res;
}
}
else
{
lean_object* v_a_1066_; uint8_t v_tag_1067_; 
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec(v_srcOffset_1005_);
v_a_1066_ = lean_ctor_get(v___x_1058_, 0);
lean_inc(v_a_1066_);
lean_dec_ref_known(v___x_1058_, 1);
v_tag_1067_ = 1;
struct lean_results_1 _res = {v_a_1066_, v_tag_1067_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1056_, v___y_1057_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1050_, v___y_1051_};
return _res;
}
}
v___jp_1068_:
{
uint8_t v___x_1074_; 
v___x_1074_ = l_Lean_Expr_isApp(v_e_u2081_1012_);
if (v___x_1074_ == 0)
{
lean_object* v___x_1075_; 
lean_dec_ref(v_e_u2081_1012_);
v___x_1075_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0));
v___y_1043_ = v___y_1070_;
v___y_1044_ = v___y_1069_;
v___y_1045_ = v___y_1073_;
v___y_1046_ = v___y_1071_;
v___y_1047_ = v___y_1072_;
v___y_1048_ = v___x_1075_;
goto v___jp_1042_;
}
else
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1076_ = l_Lean_Expr_getAppNumArgs(v_e_u2081_1012_);
v___x_1077_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1076_, v_e_u2081_1012_);
lean_dec_ref(v_e_u2081_1012_);
lean_dec(v___x_1076_);
v___y_1043_ = v___y_1070_;
v___y_1044_ = v___y_1069_;
v___y_1045_ = v___y_1073_;
v___y_1046_ = v___y_1071_;
v___y_1047_ = v___y_1072_;
v___y_1048_ = v___x_1077_;
goto v___jp_1042_;
}
}
v___jp_1078_:
{
uint8_t v___x_1088_; 
v___x_1088_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v___y_1080_, v___y_1083_, v___y_1082_, v___y_1081_, v___y_1079_, v___x_1088_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_);
}
v___jp_1091_:
{
lean_object* v___f_1104_; lean_object* v___y_1105_; uint8_t v___y_1106_; 
lean_inc_n(v___y_1092_, 2);
lean_inc_n(v___y_1093_, 2);
lean_inc(v_keep_1009_);
lean_inc(v_seen_1008_);
lean_inc_ref(v_metaUses_1007_);
lean_inc_ref(v_positions_1006_);
lean_inc_n(v_srcOffset_1005_, 2);
v___f_1104_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed), 15, 9);
lean_closure_set(v___f_1104_, 0, v_b_u2081_1099_);
lean_closure_set(v___f_1104_, 1, v_srcOffset_1005_);
lean_closure_set(v___f_1104_, 2, v_positions_1006_);
lean_closure_set(v___f_1104_, 3, v_metaUses_1007_);
lean_closure_set(v___f_1104_, 4, v_seen_1008_);
lean_closure_set(v___f_1104_, 5, v_keep_1009_);
lean_closure_set(v___f_1104_, 6, v___y_1093_);
lean_closure_set(v___f_1104_, 7, v_b_1096_);
lean_closure_set(v___f_1104_, 8, v___y_1092_);
lean_inc_ref(v_t_u2081_1098_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v___y_1093_, v_t_1095_, v_t_u2081_1098_, v___y_1092_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v___y_1107_; uint8_t v___y_1108_; 
lean_dec(v___y_1105_);
lean_inc_ref(v_t_u2081_1098_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_1005_, v___y_1093_, v___y_1092_, v_t_u2081_1098_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
lean_dec(v___y_1092_);
lean_dec(v_srcOffset_1005_);
if (v___y_1108_ == 0)
{
uint8_t v___x_1109_; 
lean_dec(v___y_1107_);
v___x_1109_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_n_1094_, v_bi_1097_, v_t_u2081_1098_, v___f_1104_, v___x_1109_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
}
else
{
lean_dec_ref(v___f_1104_);
lean_dec_ref(v_t_u2081_1098_);
lean_dec(v_n_1094_);
struct lean_results_1 _res = {v___y_1107_, v___y_1108_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1104_);
lean_dec_ref(v_t_u2081_1098_);
lean_dec(v_n_1094_);
lean_dec(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1105_, v___y_1106_};
return _res;
}
}
v___jp_1112_:
{
lean_object* v___x_1115_; size_t v___x_1116_; uint8_t v___x_1117_; 
v___x_1115_ = lean_st_ref_get(v_seen_1008_);
v___x_1116_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(v_e_u2081_1012_);
v___x_1117_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v___x_1115_, v___x_1116_);
lean_dec(v___x_1115_);
if (v___x_1117_ == 0)
{
lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1118_ = lean_st_ref_take(v_seen_1008_);
v___x_1119_ = lean_box(0);
v___x_1120_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v___x_1118_, v___x_1116_, v___x_1119_);
v___x_1121_ = lean_st_ref_put(v_seen_1008_, v___x_1120_);
v___x_1122_ = lean_st_ref_take(v_keep_1009_);
lean_inc_ref(v_e_u2081_1012_);
v___x_1123_ = lean_array_push(v___x_1122_, v_e_u2081_1012_);
v___x_1124_ = lean_st_ref_put(v_keep_1009_, v___x_1123_);
switch(lean_ptr_tag(v_e_1011_))
{
case 5:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 5)
{
lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1125_ = l_Lean_Expr_getAppFn(v_e_u2081_1012_);
v___x_1126_ = l_Lean_Expr_isApp(v_e_1011_);
if (v___x_1126_ == 0)
{
lean_object* v___x_1127_; 
v___x_1127_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0));
v___y_1069_ = v___x_1125_;
v___y_1070_ = v_fst_1113_;
v___y_1071_ = v_snd_1114_;
v___y_1072_ = v___x_1119_;
v___y_1073_ = v___x_1127_;
goto v___jp_1068_;
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1128_ = l_Lean_Expr_getAppNumArgs(v_e_1011_);
v___x_1129_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1128_, v_e_1011_);
lean_dec(v___x_1128_);
v___y_1069_ = v___x_1125_;
v___y_1070_ = v_fst_1113_;
v___y_1071_ = v_snd_1114_;
v___y_1072_ = v___x_1119_;
v___y_1073_ = v___x_1129_;
goto v___jp_1068_;
}
}
else
{
lean_dec_ref_known(v_e_1011_, 2);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
case 6:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 6)
{
lean_object* v_binderName_1130_; lean_object* v_binderType_1131_; lean_object* v_body_1132_; uint8_t v_binderInfo_1133_; lean_object* v_binderType_1134_; lean_object* v_body_1135_; 
v_binderName_1130_ = lean_ctor_get(v_e_1011_, 0);
lean_inc(v_binderName_1130_);
v_binderType_1131_ = lean_ctor_get(v_e_1011_, 1);
lean_inc_ref(v_binderType_1131_);
v_body_1132_ = lean_ctor_get(v_e_1011_, 2);
lean_inc_ref(v_body_1132_);
v_binderInfo_1133_ = lean_ctor_get_uint8(v_e_1011_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1011_, 3);
v_binderType_1134_ = lean_ctor_get(v_e_u2081_1012_, 1);
lean_inc_ref(v_binderType_1134_);
v_body_1135_ = lean_ctor_get(v_e_u2081_1012_, 2);
lean_inc_ref(v_body_1135_);
lean_dec_ref_known(v_e_u2081_1012_, 3);
v___y_1092_ = v_fst_1113_;
v___y_1093_ = v_snd_1114_;
v_n_1094_ = v_binderName_1130_;
v_t_1095_ = v_binderType_1131_;
v_b_1096_ = v_body_1132_;
v_bi_1097_ = v_binderInfo_1133_;
v_t_u2081_1098_ = v_binderType_1134_;
v_b_u2081_1099_ = v_body_1135_;
v___y_1100_ = v_a_1014_;
v___y_1101_ = v_a_1015_;
v___y_1102_ = v_a_1016_;
v___y_1103_ = v_a_1017_;
goto v___jp_1091_;
}
else
{
lean_dec_ref_known(v_e_1011_, 3);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
case 7:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 7)
{
lean_object* v_binderName_1136_; lean_object* v_binderType_1137_; lean_object* v_body_1138_; uint8_t v_binderInfo_1139_; lean_object* v_binderType_1140_; lean_object* v_body_1141_; 
v_binderName_1136_ = lean_ctor_get(v_e_1011_, 0);
lean_inc(v_binderName_1136_);
v_binderType_1137_ = lean_ctor_get(v_e_1011_, 1);
lean_inc_ref(v_binderType_1137_);
v_body_1138_ = lean_ctor_get(v_e_1011_, 2);
lean_inc_ref(v_body_1138_);
v_binderInfo_1139_ = lean_ctor_get_uint8(v_e_1011_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1011_, 3);
v_binderType_1140_ = lean_ctor_get(v_e_u2081_1012_, 1);
lean_inc_ref(v_binderType_1140_);
v_body_1141_ = lean_ctor_get(v_e_u2081_1012_, 2);
lean_inc_ref(v_body_1141_);
lean_dec_ref_known(v_e_u2081_1012_, 3);
v___y_1092_ = v_fst_1113_;
v___y_1093_ = v_snd_1114_;
v_n_1094_ = v_binderName_1136_;
v_t_1095_ = v_binderType_1137_;
v_b_1096_ = v_body_1138_;
v_bi_1097_ = v_binderInfo_1139_;
v_t_u2081_1098_ = v_binderType_1140_;
v_b_u2081_1099_ = v_body_1141_;
v___y_1100_ = v_a_1014_;
v___y_1101_ = v_a_1015_;
v___y_1102_ = v_a_1016_;
v___y_1103_ = v_a_1017_;
goto v___jp_1091_;
}
else
{
lean_dec_ref_known(v_e_1011_, 3);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
case 8:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 8)
{
lean_object* v_declName_1142_; lean_object* v_type_1143_; lean_object* v_value_1144_; lean_object* v_body_1145_; uint8_t v_nondep_1146_; lean_object* v_type_1147_; lean_object* v_value_1148_; lean_object* v_body_1149_; lean_object* v___f_1150_; lean_object* v___y_1151_; uint8_t v___y_1152_; 
v_declName_1142_ = lean_ctor_get(v_e_1011_, 0);
lean_inc(v_declName_1142_);
v_type_1143_ = lean_ctor_get(v_e_1011_, 1);
lean_inc_ref(v_type_1143_);
v_value_1144_ = lean_ctor_get(v_e_1011_, 2);
lean_inc_ref(v_value_1144_);
v_body_1145_ = lean_ctor_get(v_e_1011_, 3);
lean_inc_ref(v_body_1145_);
v_nondep_1146_ = lean_ctor_get_uint8(v_e_1011_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1011_, 4);
v_type_1147_ = lean_ctor_get(v_e_u2081_1012_, 1);
lean_inc_ref_n(v_type_1147_, 2);
v_value_1148_ = lean_ctor_get(v_e_u2081_1012_, 2);
lean_inc_ref(v_value_1148_);
v_body_1149_ = lean_ctor_get(v_e_u2081_1012_, 3);
lean_inc_ref(v_body_1149_);
lean_dec_ref_known(v_e_u2081_1012_, 4);
lean_inc_n(v_fst_1113_, 2);
lean_inc_n(v_snd_1114_, 2);
lean_inc_n(v_keep_1009_, 2);
lean_inc_n(v_seen_1008_, 2);
lean_inc_ref_n(v_metaUses_1007_, 2);
lean_inc_ref_n(v_positions_1006_, 2);
lean_inc_n(v_srcOffset_1005_, 2);
v___f_1150_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed), 15, 9);
lean_closure_set(v___f_1150_, 0, v_body_1149_);
lean_closure_set(v___f_1150_, 1, v_srcOffset_1005_);
lean_closure_set(v___f_1150_, 2, v_positions_1006_);
lean_closure_set(v___f_1150_, 3, v_metaUses_1007_);
lean_closure_set(v___f_1150_, 4, v_seen_1008_);
lean_closure_set(v___f_1150_, 5, v_keep_1009_);
lean_closure_set(v___f_1150_, 6, v_snd_1114_);
lean_closure_set(v___f_1150_, 7, v_body_1145_);
lean_closure_set(v___f_1150_, 8, v_fst_1113_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v_snd_1114_, v_type_1143_, v_type_1147_, v_fst_1113_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1151_ = _res.v0;
v___y_1152_ = _res.v1;
}
if (v___y_1152_ == 0)
{
lean_object* v___y_1153_; uint8_t v___y_1154_; 
lean_dec(v___y_1151_);
lean_inc(v_fst_1113_);
lean_inc_ref(v_value_1148_);
lean_inc(v_snd_1114_);
lean_inc(v_srcOffset_1005_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v_snd_1114_, v_value_1144_, v_value_1148_, v_fst_1113_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1153_ = _res.v0;
v___y_1154_ = _res.v1;
}
if (v___y_1154_ == 0)
{
lean_object* v___y_1155_; uint8_t v___y_1156_; 
lean_dec(v___y_1153_);
lean_inc_ref(v_type_1147_);
lean_inc(v_snd_1114_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_1005_, v_snd_1114_, v_fst_1113_, v_type_1147_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
lean_object* v___x_1157_; 
lean_dec(v___y_1155_);
lean_inc_ref(v_value_1148_);
v___x_1157_ = lean_infer_type(v_value_1148_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
if (lean_ptr_tag(v___x_1157_) == 0)
{
lean_object* v_a_1158_; lean_object* v___y_1159_; uint8_t v___y_1160_; 
v_a_1158_ = lean_ctor_get(v___x_1157_, 0);
lean_inc_n(v_a_1158_, 2);
lean_dec_ref_known(v___x_1157_, 1);
lean_inc_ref(v_type_1147_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_type_1147_, v_a_1158_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
uint8_t v___x_1161_; 
v___x_1161_ = lean_unbox(v___y_1159_);
lean_dec(v___y_1159_);
if (v___x_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___y_1175_; uint8_t v___y_1176_; 
v___x_1162_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2);
lean_inc_ref_n(v_value_1148_, 2);
v___x_1163_ = l_Lean_indentExpr(v_value_1148_);
v___x_1164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___x_1162_);
lean_ctor_set(v___x_1164_, 1, v___x_1163_);
v___x_1165_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5);
v___x_1166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1166_, 0, v___x_1164_);
lean_ctor_set(v___x_1166_, 1, v___x_1165_);
v___x_1167_ = l_Lean_indentExpr(v_a_1158_);
v___x_1168_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
v___x_1169_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7);
v___x_1170_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1168_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
lean_inc_ref_n(v_type_1147_, 2);
v___x_1171_ = l_Lean_indentExpr(v_type_1147_);
v___x_1172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
v___x_1173_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(v_value_1148_, v_type_1147_);
v___x_1174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1172_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1005_, v_snd_1114_, v_fst_1113_, v___x_1174_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1175_ = _res.v0;
v___y_1176_ = _res.v1;
}
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
if (v___y_1176_ == 0)
{
lean_dec(v___y_1175_);
v___y_1079_ = v_nondep_1146_;
v___y_1080_ = v_declName_1142_;
v___y_1081_ = v___f_1150_;
v___y_1082_ = v_value_1148_;
v___y_1083_ = v_type_1147_;
v___y_1084_ = v_a_1014_;
v___y_1085_ = v_a_1015_;
v___y_1086_ = v_a_1016_;
v___y_1087_ = v_a_1017_;
goto v___jp_1078_;
}
else
{
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec(v_declName_1142_);
struct lean_results_1 _res = {v___y_1175_, v___y_1176_};
return _res;
}
}
else
{
lean_dec(v_a_1158_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
v___y_1079_ = v_nondep_1146_;
v___y_1080_ = v_declName_1142_;
v___y_1081_ = v___f_1150_;
v___y_1082_ = v_value_1148_;
v___y_1083_ = v_type_1147_;
v___y_1084_ = v_a_1014_;
v___y_1085_ = v_a_1015_;
v___y_1086_ = v_a_1016_;
v___y_1087_ = v_a_1017_;
goto v___jp_1078_;
}
}
else
{
uint8_t v_tag_1177_; 
lean_dec(v_a_1158_);
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec(v_declName_1142_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1177_};
return _res;
}
}
else
{
lean_object* v_a_1178_; uint8_t v_tag_1179_; 
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec(v_declName_1142_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
v_a_1178_ = lean_ctor_get(v___x_1157_, 0);
lean_inc(v_a_1178_);
lean_dec_ref_known(v___x_1157_, 1);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v_a_1178_, v_tag_1179_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec(v_declName_1142_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1155_, v___y_1156_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec(v_declName_1142_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1153_, v___y_1154_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1150_);
lean_dec_ref(v_value_1148_);
lean_dec_ref(v_type_1147_);
lean_dec_ref(v_value_1144_);
lean_dec(v_declName_1142_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1151_, v___y_1152_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1011_, 4);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
case 11:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 11)
{
lean_object* v_struct_1180_; lean_object* v_struct_1181_; lean_object* v___y_1182_; uint8_t v___y_1183_; 
v_struct_1180_ = lean_ctor_get(v_e_1011_, 2);
lean_inc_ref(v_struct_1180_);
lean_dec_ref_known(v_e_1011_, 3);
v_struct_1181_ = lean_ctor_get(v_e_u2081_1012_, 2);
lean_inc(v_fst_1113_);
lean_inc_ref(v_struct_1181_);
lean_inc(v_snd_1114_);
lean_inc(v_srcOffset_1005_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1005_, v_positions_1006_, v_metaUses_1007_, v_seen_1008_, v_keep_1009_, v_snd_1114_, v_struct_1180_, v_struct_1181_, v_fst_1113_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1182_ = _res.v0;
v___y_1183_ = _res.v1;
}
if (v___y_1183_ == 0)
{
lean_object* v___x_1184_; 
lean_dec(v___y_1182_);
v___x_1184_ = lean_infer_type(v_e_u2081_1012_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
if (lean_ptr_tag(v___x_1184_) == 0)
{
uint8_t v_tag_1185_; 
lean_dec_ref_known(v___x_1184_, 1);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
v_tag_1185_ = 0;
struct lean_results_1 _res = {v___x_1119_, v_tag_1185_};
return _res;
}
else
{
lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1198_; 
v_a_1186_ = lean_ctor_get(v___x_1184_, 0);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1184_);
if (v_isSharedCheck_1198_ == 0)
{
v___x_1188_ = v___x_1184_;
v_isShared_1189_ = v_isSharedCheck_1198_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_dec(v___x_1184_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1198_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
lean_inc(v_a_1186_);
if (v_isShared_1189_ == 0)
{
v___x_1191_ = v___x_1188_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v_a_1186_);
v___x_1191_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
uint8_t v___x_1192_; 
v___x_1192_ = l_Lean_Exception_isInterrupt(v_a_1186_);
if (v___x_1192_ == 0)
{
uint8_t v___x_1193_; 
lean_inc(v_a_1186_);
v___x_1193_ = l_Lean_Exception_isRuntime(v_a_1186_);
if (v___x_1193_ == 0)
{
lean_object* v___x_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
lean_dec_ref(v___x_1191_);
v___x_1194_ = l_Lean_Exception_toMessageData(v_a_1186_);
lean_dec(v_a_1186_);
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1005_, v_snd_1114_, v_fst_1113_, v___x_1194_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1195_, v___y_1196_};
return _res;
}
else
{
lean_dec(v_a_1186_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1191_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1191_);
lean_dec_ref(v___x_1191_);
return _res;
}
}
else
{
lean_dec(v_a_1186_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1191_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1191_);
lean_dec_ref(v___x_1191_);
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_u2081_1012_, 3);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec(v_srcOffset_1005_);
struct lean_results_1 _res = {v___y_1182_, v___y_1183_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_1011_, 3);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
case 10:
{
if (lean_ptr_tag(v_e_u2081_1012_) == 10)
{
lean_object* v_expr_1199_; lean_object* v_expr_1200_; 
v_expr_1199_ = lean_ctor_get(v_e_1011_, 1);
lean_inc_ref(v_expr_1199_);
lean_dec_ref_known(v_e_1011_, 2);
v_expr_1200_ = lean_ctor_get(v_e_u2081_1012_, 1);
lean_inc_ref(v_expr_1200_);
lean_dec_ref_known(v_e_u2081_1012_, 2);
v_via_1010_ = v_snd_1114_;
v_e_1011_ = v_expr_1199_;
v_e_u2081_1012_ = v_expr_1200_;
v_p_1013_ = v_fst_1113_;
goto _start;
}
else
{
lean_dec_ref_known(v_e_1011_, 2);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
default: 
{
lean_dec_ref(v_e_1011_);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
v___y_1020_ = v_fst_1113_;
v___y_1021_ = v_snd_1114_;
v___y_1022_ = v_a_1014_;
v___y_1023_ = v_a_1015_;
v___y_1024_ = v_a_1016_;
v___y_1025_ = v_a_1017_;
goto v___jp_1019_;
}
}
}
else
{
lean_object* v___x_1203_; uint8_t v_tag_1204_; 
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_dec_ref(v_e_u2081_1012_);
lean_dec_ref(v_e_1011_);
lean_dec(v_keep_1009_);
lean_dec(v_seen_1008_);
lean_dec_ref(v_metaUses_1007_);
lean_dec_ref(v_positions_1006_);
lean_dec(v_srcOffset_1005_);
v___x_1203_ = lean_box(0);
v_tag_1204_ = 0;
struct lean_results_1 _res = {v___x_1203_, v_tag_1204_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(lean_object* v_b_u2081_1209_, lean_object* v_srcOffset_1210_, lean_object* v_positions_1211_, lean_object* v_metaUses_1212_, lean_object* v_seen_1213_, lean_object* v_keep_1214_, lean_object* v_snd_1215_, lean_object* v_b_1216_, lean_object* v_fst_1217_, lean_object* v_x_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_){
_start:
{
lean_object* v___x_1224_; 
v___x_1224_ = lean_expr_instantiate1(v_b_u2081_1209_, v_x_1218_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1210_, v_positions_1211_, v_metaUses_1212_, v_seen_1213_, v_keep_1214_, v_snd_1215_, v_b_1216_, v___x_1224_, v_fst_1217_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg___boxed(lean_object** _args){
lean_object* v___y_1227_ = _args[0];
lean_object* v___y_1228_ = _args[1];
lean_object* v_srcOffset_1229_ = _args[2];
lean_object* v_positions_1230_ = _args[3];
lean_object* v_metaUses_1231_ = _args[4];
lean_object* v_seen_1232_ = _args[5];
lean_object* v_keep_1233_ = _args[6];
lean_object* v_snd_1234_ = _args[7];
lean_object* v_fst_1235_ = _args[8];
lean_object* v_range_1236_ = _args[9];
lean_object* v_b_1237_ = _args[10];
lean_object* v_i_1238_ = _args[11];
lean_object* v___y_1239_ = _args[12];
lean_object* v___y_1240_ = _args[13];
lean_object* v___y_1241_ = _args[14];
lean_object* v___y_1242_ = _args[15];
lean_object* v___y_1243_ = _args[16];
_start:
{
lean_object* v_res_1244_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1227_, v___y_1228_, v_srcOffset_1229_, v_positions_1230_, v_metaUses_1231_, v_seen_1232_, v_keep_1233_, v_snd_1234_, v_fst_1235_, v_range_1236_, v_b_1237_, v_i_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_);
v_res_1244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1244_, 0, _res.v0);
}
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec_ref(v_range_1236_);
lean_dec_ref(v___y_1228_);
lean_dec_ref(v___y_1227_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___boxed(lean_object* v_srcOffset_1245_, lean_object* v_positions_1246_, lean_object* v_metaUses_1247_, lean_object* v_seen_1248_, lean_object* v_keep_1249_, lean_object* v_via_1250_, lean_object* v_e_1251_, lean_object* v_e_u2081_1252_, lean_object* v_p_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1245_, v_positions_1246_, v_metaUses_1247_, v_seen_1248_, v_keep_1249_, v_via_1250_, v_e_1251_, v_e_u2081_1252_, v_p_1253_, v_a_1254_, v_a_1255_, v_a_1256_, v_a_1257_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v_a_1257_);
lean_dec_ref(v_a_1256_);
lean_dec(v_a_1255_);
lean_dec_ref(v_a_1254_);
return v_res_1259_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(lean_object* v_00_u03b2_1260_, lean_object* v_m_1261_, size_t v_a_1262_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v_m_1261_, v_a_1262_);
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___boxed(lean_object* v_00_u03b2_1264_, lean_object* v_m_1265_, lean_object* v_a_1266_){
_start:
{
size_t v_a_boxed_1267_; uint8_t v_res_1268_; lean_object* v_r_1269_; 
v_a_boxed_1267_ = lean_unbox_usize(v_a_1266_);
lean_dec(v_a_1266_);
v_res_1268_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(v_00_u03b2_1264_, v_m_1265_, v_a_boxed_1267_);
lean_dec_ref(v_m_1265_);
v_r_1269_ = lean_box(v_res_1268_);
return v_r_1269_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(lean_object* v_00_u03b2_1270_, lean_object* v_m_1271_, size_t v_a_1272_, lean_object* v_b_1273_){
_start:
{
lean_object* v___x_1274_; 
v___x_1274_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v_m_1271_, v_a_1272_, v_b_1273_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___boxed(lean_object* v_00_u03b2_1275_, lean_object* v_m_1276_, lean_object* v_a_1277_, lean_object* v_b_1278_){
_start:
{
size_t v_a_boxed_1279_; lean_object* v_res_1280_; 
v_a_boxed_1279_ = lean_unbox_usize(v_a_1277_);
lean_dec(v_a_1277_);
v_res_1280_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(v_00_u03b2_1275_, v_m_1276_, v_a_boxed_1279_, v_b_1278_);
return v_res_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v_srcOffset_1283_, lean_object* v_positions_1284_, lean_object* v_metaUses_1285_, lean_object* v_seen_1286_, lean_object* v_keep_1287_, lean_object* v_snd_1288_, lean_object* v_fst_1289_, lean_object* v_range_1290_, lean_object* v_b_1291_, lean_object* v_i_1292_, lean_object* v_hs_1293_, lean_object* v_hl_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1281_, v___y_1282_, v_srcOffset_1283_, v_positions_1284_, v_metaUses_1285_, v_seen_1286_, v_keep_1287_, v_snd_1288_, v_fst_1289_, v_range_1290_, v_b_1291_, v_i_1292_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___boxed(lean_object** _args){
lean_object* v___y_1302_ = _args[0];
lean_object* v___y_1303_ = _args[1];
lean_object* v_srcOffset_1304_ = _args[2];
lean_object* v_positions_1305_ = _args[3];
lean_object* v_metaUses_1306_ = _args[4];
lean_object* v_seen_1307_ = _args[5];
lean_object* v_keep_1308_ = _args[6];
lean_object* v_snd_1309_ = _args[7];
lean_object* v_fst_1310_ = _args[8];
lean_object* v_range_1311_ = _args[9];
lean_object* v_b_1312_ = _args[10];
lean_object* v_i_1313_ = _args[11];
lean_object* v_hs_1314_ = _args[12];
lean_object* v_hl_1315_ = _args[13];
lean_object* v___y_1316_ = _args[14];
lean_object* v___y_1317_ = _args[15];
lean_object* v___y_1318_ = _args[16];
lean_object* v___y_1319_ = _args[17];
lean_object* v___y_1320_ = _args[18];
_start:
{
lean_object* v_res_1321_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(v___y_1302_, v___y_1303_, v_srcOffset_1304_, v_positions_1305_, v_metaUses_1306_, v_seen_1307_, v_keep_1308_, v_snd_1309_, v_fst_1310_, v_range_1311_, v_b_1312_, v_i_1313_, v_hs_1314_, v_hl_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v_res_1321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1321_, 0, _res.v0);
}
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec_ref(v_range_1311_);
lean_dec_ref(v___y_1303_);
lean_dec_ref(v___y_1302_);
return v_res_1321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(lean_object* v___y_1322_, lean_object* v___x_1323_, lean_object* v_srcOffset_1324_, lean_object* v_snd_1325_, lean_object* v_fst_1326_, lean_object* v_range_1327_, lean_object* v_b_1328_, lean_object* v_i_1329_, lean_object* v_hs_1330_, lean_object* v_hl_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_1322_, v___x_1323_, v_srcOffset_1324_, v_snd_1325_, v_fst_1326_, v_range_1327_, v_b_1328_, v_i_1329_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___boxed(lean_object* v___y_1339_, lean_object* v___x_1340_, lean_object* v_srcOffset_1341_, lean_object* v_snd_1342_, lean_object* v_fst_1343_, lean_object* v_range_1344_, lean_object* v_b_1345_, lean_object* v_i_1346_, lean_object* v_hs_1347_, lean_object* v_hl_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
lean_object* v_res_1354_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(v___y_1339_, v___x_1340_, v_srcOffset_1341_, v_snd_1342_, v_fst_1343_, v_range_1344_, v_b_1345_, v_i_1346_, v_hs_1347_, v_hl_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_);
v_res_1354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1354_, 0, _res.v0);
}
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec_ref(v_range_1344_);
lean_dec(v_fst_1343_);
lean_dec(v_srcOffset_1341_);
lean_dec_ref(v___y_1339_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6(lean_object* v_00_u03b2_1355_, lean_object* v_m_1356_, size_t v_a_1357_){
_start:
{
lean_object* v___x_1358_; 
v___x_1358_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_m_1356_, v_a_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___boxed(lean_object* v_00_u03b2_1359_, lean_object* v_m_1360_, lean_object* v_a_1361_){
_start:
{
size_t v_a_boxed_1362_; lean_object* v_res_1363_; 
v_a_boxed_1362_ = lean_unbox_usize(v_a_1361_);
lean_dec(v_a_1361_);
v_res_1363_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6(v_00_u03b2_1359_, v_m_1360_, v_a_boxed_1362_);
lean_dec_ref(v_m_1360_);
return v_res_1363_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1(lean_object* v_00_u03b2_1364_, size_t v_a_1365_, lean_object* v_x_1366_){
_start:
{
uint8_t v___x_1367_; 
v___x_1367_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_1365_, v_x_1366_);
return v___x_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1368_, lean_object* v_a_1369_, lean_object* v_x_1370_){
_start:
{
size_t v_a_boxed_1371_; uint8_t v_res_1372_; lean_object* v_r_1373_; 
v_a_boxed_1371_ = lean_unbox_usize(v_a_1369_);
lean_dec(v_a_1369_);
v_res_1372_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1(v_00_u03b2_1368_, v_a_boxed_1371_, v_x_1370_);
lean_dec(v_x_1370_);
v_r_1373_ = lean_box(v_res_1372_);
return v_r_1373_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3(lean_object* v_00_u03b2_1374_, lean_object* v_data_1375_){
_start:
{
lean_object* v___x_1376_; 
v___x_1376_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(v_data_1375_);
return v___x_1376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8(lean_object* v_00_u03b2_1377_, size_t v_a_1378_, lean_object* v_x_1379_){
_start:
{
lean_object* v___x_1380_; 
v___x_1380_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_1378_, v_x_1379_);
return v___x_1380_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___boxed(lean_object* v_00_u03b2_1381_, lean_object* v_a_1382_, lean_object* v_x_1383_){
_start:
{
size_t v_a_boxed_1384_; lean_object* v_res_1385_; 
v_a_boxed_1384_ = lean_unbox_usize(v_a_1382_);
lean_dec(v_a_1382_);
v_res_1385_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8(v_00_u03b2_1381_, v_a_boxed_1384_, v_x_1383_);
lean_dec(v_x_1383_);
return v_res_1385_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_1386_, lean_object* v_i_1387_, lean_object* v_source_1388_, lean_object* v_target_1389_){
_start:
{
lean_object* v___x_1390_; 
v___x_1390_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(v_i_1387_, v_source_1388_, v_target_1389_);
return v___x_1390_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1391_, lean_object* v_x_1392_, lean_object* v_x_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(v_x_1392_, v_x_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_locateError___lam__0(lean_object* v___x_1395_, lean_object* v___x_1396_, lean_object* v_srcOffset_1397_, lean_object* v_positions_1398_, lean_object* v_metaUses_1399_, lean_object* v_e_1400_, lean_object* v_dflt_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; 
v___x_1407_ = lean_st_mk_ref(v___x_1395_);
v___x_1408_ = lean_mk_empty_array_with_capacity(v___x_1396_);
v___x_1409_ = lean_st_mk_ref(v___x_1408_);
v___x_1410_ = lean_box(0);
lean_inc_ref(v_e_1400_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1397_, v_positions_1398_, v_metaUses_1399_, v___x_1407_, v___x_1409_, v___x_1410_, v_e_1400_, v_e_1400_, v_dflt_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0___boxed(lean_object* v___x_1413_, lean_object* v___x_1414_, lean_object* v_srcOffset_1415_, lean_object* v_positions_1416_, lean_object* v_metaUses_1417_, lean_object* v_e_1418_, lean_object* v_dflt_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_locateError___lam__0(v___x_1413_, v___x_1414_, v_srcOffset_1415_, v_positions_1416_, v_metaUses_1417_, v_e_1418_, v_dflt_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___x_1414_);
return v_res_1425_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_locateError___closed__0(void){
_start:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1426_ = lean_box(0);
v___x_1427_ = lean_unsigned_to_nat(16u);
v___x_1428_ = lean_mk_array(v___x_1427_, v___x_1426_);
return v___x_1428_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_locateError___closed__1(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1429_ = lean_obj_once(&l_Lean_Elab_RawTerm_locateError___closed__0, &l_Lean_Elab_RawTerm_locateError___closed__0_once, _init_l_Lean_Elab_RawTerm_locateError___closed__0);
v___x_1430_ = lean_unsigned_to_nat(0u);
v___x_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1431_, 0, v___x_1430_);
lean_ctor_set(v___x_1431_, 1, v___x_1429_);
return v___x_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_RawTerm_locateError(lean_object* v_srcOffset_1432_, lean_object* v_positions_1433_, lean_object* v_metaUses_1434_, lean_object* v_e_1435_, lean_object* v_dflt_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_){
_start:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___f_1444_; 
v___x_1442_ = lean_unsigned_to_nat(0u);
v___x_1443_ = lean_obj_once(&l_Lean_Elab_RawTerm_locateError___closed__1, &l_Lean_Elab_RawTerm_locateError___closed__1_once, _init_l_Lean_Elab_RawTerm_locateError___closed__1);
v___f_1444_ = lean_alloc_closure((void*)(l_Lean_Elab_RawTerm_locateError___lam__0___boxed), 12, 7);
lean_closure_set(v___f_1444_, 0, v___x_1443_);
lean_closure_set(v___f_1444_, 1, v___x_1442_);
lean_closure_set(v___f_1444_, 2, v_srcOffset_1432_);
lean_closure_set(v___f_1444_, 3, v_positions_1433_);
lean_closure_set(v___f_1444_, 4, v_metaUses_1434_);
lean_closure_set(v___f_1444_, 5, v_e_1435_);
lean_closure_set(v___f_1444_, 6, v_dflt_1436_);
return l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v___f_1444_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___boxed(lean_object* v_srcOffset_1447_, lean_object* v_positions_1448_, lean_object* v_metaUses_1449_, lean_object* v_e_1450_, lean_object* v_dflt_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_Elab_RawTerm_locateError(v_srcOffset_1447_, v_positions_1448_, v_metaUses_1449_, v_e_1450_, v_dflt_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v_a_1455_);
lean_dec_ref(v_a_1454_);
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
return v_res_1457_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_RawTerm_Check(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_RawTerm_Check(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Elab_RawTerm_Subst(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_RawTerm_Check(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_RawTerm_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_RawTerm_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_RawTerm_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_RawTerm_Check(builtin);
}
#ifdef __cplusplus
}
#endif
