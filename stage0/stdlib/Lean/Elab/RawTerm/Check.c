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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "type expected, got"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1;
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nof type"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "let value"};
static const lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_RawTerm_locateError___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_locateError___closed__0;
static lean_once_cell_t l_Lean_Elab_RawTerm_locateError___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_RawTerm_locateError___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(lean_object* v_opts_1_, lean_object* v_opt_2_){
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(lean_object* v_x_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
lean_object* v___y_54_; uint16_t v___y_55_; lean_object* v_fileName_56_; lean_object* v_fileMap_57_; lean_object* v_currNamespace_58_; lean_object* v_openDecls_59_; lean_object* v_initHeartbeats_60_; lean_object* v_maxHeartbeats_61_; lean_object* v_quotContext_62_; lean_object* v_currMacroScope_63_; lean_object* v_cancelTk_x3f_64_; lean_object* v_inheritedTraceOptions_65_; lean_object* v_currRecDepth_66_; lean_object* v_ref_67_; uint8_t v_suppressElabErrors_68_; uint8_t v_checkDeprecated_69_; uint8_t v_isRecordingDeps_70_; lean_object* v___y_71_; lean_object* v_toCold_77_; lean_object* v_currRecDepth_78_; lean_object* v_ref_79_; uint8_t v_suppressElabErrors_80_; uint8_t v_checkDeprecated_81_; uint8_t v_isRecordingDeps_82_; lean_object* v_fileName_83_; lean_object* v_fileMap_84_; lean_object* v_options_85_; lean_object* v_currNamespace_86_; lean_object* v_openDecls_87_; lean_object* v_initHeartbeats_88_; lean_object* v_maxHeartbeats_89_; lean_object* v_quotContext_90_; lean_object* v_currMacroScope_91_; lean_object* v_cancelTk_x3f_92_; lean_object* v_inheritedTraceOptions_93_; uint8_t v___y_95_; lean_object* v___y_96_; uint16_t v___y_97_; lean_object* v___y_120_; 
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
v___x_73_ = l_Lean_Option_get___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings_spec__0(v___y_54_, v___x_72_);
v___x_74_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_74_, 0, v_fileName_56_);
lean_ctor_set(v___x_74_, 1, v_fileMap_57_);
lean_ctor_set(v___x_74_, 2, v___y_54_);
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
lean_ctor_set_uint16(v___x_75_, sizeof(void*)*3, v___y_55_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 2, v_suppressElabErrors_68_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 3, v_checkDeprecated_69_);
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*3 + 4, v_isRecordingDeps_70_);
lean_inc(v___y_71_);
lean_inc(v___y_49_);
v___x_76_ = lean_apply_5(v_x_47_, v___y_48_, v___y_49_, v___x_75_, v___y_71_, lean_box(0));
return v___x_76_;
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
v___y_96_ = v___y_120_;
v___y_97_ = v___x_121_;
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
v___y_54_ = v___y_120_;
v___y_55_ = v___x_121_;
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
v___y_54_ = v___y_120_;
v___y_55_ = v___x_121_;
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
v___y_96_ = v___y_120_;
v___y_97_ = v___x_121_;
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
v_res_140_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
return v_res_140_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(lean_object* v_x_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___y_148_; lean_object* v___x_165_; uint8_t v_transparency_166_; uint8_t v___x_167_; uint8_t v___x_168_; 
v___x_165_ = l_Lean_Meta_Context_config(v_a_142_);
v_transparency_166_ = lean_ctor_get_uint8(v___x_165_, 9);
lean_dec_ref(v___x_165_);
v___x_167_ = 0;
v___x_168_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_166_, v___x_167_);
if (v___x_168_ == 0)
{
lean_object* v_keyedConfig_169_; uint8_t v_trackZetaDelta_170_; lean_object* v_zetaDeltaSet_171_; lean_object* v_lctx_172_; lean_object* v_localInstances_173_; lean_object* v_defEqCtx_x3f_174_; lean_object* v_synthPendingDepth_175_; lean_object* v_customCanUnfoldPredicate_x3f_176_; uint8_t v_univApprox_177_; uint8_t v_inTypeClassResolution_178_; uint8_t v_cacheInferType_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v_keyedConfig_169_ = lean_ctor_get(v_a_142_, 0);
v_trackZetaDelta_170_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7);
v_zetaDeltaSet_171_ = lean_ctor_get(v_a_142_, 1);
v_lctx_172_ = lean_ctor_get(v_a_142_, 2);
v_localInstances_173_ = lean_ctor_get(v_a_142_, 3);
v_defEqCtx_x3f_174_ = lean_ctor_get(v_a_142_, 4);
v_synthPendingDepth_175_ = lean_ctor_get(v_a_142_, 5);
v_customCanUnfoldPredicate_x3f_176_ = lean_ctor_get(v_a_142_, 6);
v_univApprox_177_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_178_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 2);
v_cacheInferType_179_ = lean_ctor_get_uint8(v_a_142_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_169_);
v___x_180_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_167_, v_keyedConfig_169_);
lean_inc(v_customCanUnfoldPredicate_x3f_176_);
lean_inc(v_synthPendingDepth_175_);
lean_inc(v_defEqCtx_x3f_174_);
lean_inc_ref(v_localInstances_173_);
lean_inc_ref(v_lctx_172_);
lean_inc(v_zetaDeltaSet_171_);
v___x_181_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_181_, 0, v___x_180_);
lean_ctor_set(v___x_181_, 1, v_zetaDeltaSet_171_);
lean_ctor_set(v___x_181_, 2, v_lctx_172_);
lean_ctor_set(v___x_181_, 3, v_localInstances_173_);
lean_ctor_set(v___x_181_, 4, v_defEqCtx_x3f_174_);
lean_ctor_set(v___x_181_, 5, v_synthPendingDepth_175_);
lean_ctor_set(v___x_181_, 6, v_customCanUnfoldPredicate_x3f_176_);
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*7, v_trackZetaDelta_170_);
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*7 + 1, v_univApprox_177_);
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*7 + 2, v_inTypeClassResolution_178_);
lean_ctor_set_uint8(v___x_181_, sizeof(void*)*7 + 3, v_cacheInferType_179_);
v___x_182_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_141_, v___x_181_, v_a_143_, v_a_144_, v_a_145_);
v___y_148_ = v___x_182_;
goto v___jp_147_;
}
else
{
lean_object* v___x_183_; 
lean_inc_ref(v_a_142_);
v___x_183_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___lam__0(v_x_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
v___y_148_ = v___x_183_;
goto v___jp_147_;
}
v___jp_147_:
{
if (lean_obj_tag(v___y_148_) == 0)
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_156_; 
v_a_149_ = lean_ctor_get(v___y_148_, 0);
v_isSharedCheck_156_ = !lean_is_exclusive(v___y_148_);
if (v_isSharedCheck_156_ == 0)
{
v___x_151_ = v___y_148_;
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___y_148_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_156_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_154_; 
if (v_isShared_152_ == 0)
{
v___x_154_ = v___x_151_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v_a_149_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
else
{
lean_object* v_a_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_164_; 
v_a_157_ = lean_ctor_get(v___y_148_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v___y_148_);
if (v_isSharedCheck_164_ == 0)
{
v___x_159_ = v___y_148_;
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_a_157_);
lean_dec(v___y_148_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_164_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v___x_162_; 
if (v_isShared_160_ == 0)
{
v___x_162_ = v___x_159_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v_a_157_);
v___x_162_ = v_reuseFailAlloc_163_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
return v___x_162_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg___boxed(lean_object* v_x_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v_x_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(lean_object* v_00_u03b1_191_, lean_object* v_x_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v_x_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___boxed(lean_object* v_00_u03b1_199_, lean_object* v_x_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
v_res_206_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings(v_00_u03b1_199_, v_x_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
return v_res_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm(lean_object* v_e_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
uint8_t v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_213_ = 0;
v___x_214_ = lean_box(v___x_213_);
v___x_215_ = lean_alloc_closure((void*)(l_Lean_Meta_check___boxed), 7, 2);
lean_closure_set(v___x_215_, 0, v_e_207_);
lean_closure_set(v___x_215_, 1, v___x_214_);
v___x_216_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v___x_215_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_checkTerm___boxed(lean_object* v_e_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
v_res_223_ = l_Lean_Elab_RawTerm_checkTerm(v_e_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
return v_res_223_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(lean_object* v_msgData_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
lean_object* v___x_230_; lean_object* v_env_231_; uint8_t v___x_232_; lean_object* v_env_233_; lean_object* v___x_234_; lean_object* v_toCold_235_; lean_object* v_mctx_236_; lean_object* v_lctx_237_; lean_object* v_options_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_230_ = lean_st_ref_get(v___y_228_);
v_env_231_ = lean_ctor_get(v___x_230_, 0);
lean_inc_ref(v_env_231_);
lean_dec(v___x_230_);
v___x_232_ = 0;
v_env_233_ = l_Lean_Environment_setRecordingDeps(v_env_231_, v___x_232_);
v___x_234_ = lean_st_ref_get(v___y_226_);
v_toCold_235_ = lean_ctor_get(v___y_227_, 0);
v_mctx_236_ = lean_ctor_get(v___x_234_, 0);
lean_inc_ref(v_mctx_236_);
lean_dec(v___x_234_);
v_lctx_237_ = lean_ctor_get(v___y_225_, 2);
v_options_238_ = lean_ctor_get(v_toCold_235_, 2);
lean_inc_ref(v_options_238_);
lean_inc_ref(v_lctx_237_);
v___x_239_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_239_, 0, v_env_233_);
lean_ctor_set(v___x_239_, 1, v_mctx_236_);
lean_ctor_set(v___x_239_, 2, v_lctx_237_);
lean_ctor_set(v___x_239_, 3, v_options_238_);
v___x_240_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v_msgData_224_);
v___x_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_241_, 0, v___x_240_);
return v___x_241_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(v_msgData_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(lean_object* v_msg_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_){
_start:
{
lean_object* v_ref_255_; lean_object* v___x_256_; lean_object* v_a_257_; lean_object* v___x_259_; uint8_t v_isShared_260_; uint8_t v_isSharedCheck_265_; 
v_ref_255_ = lean_ctor_get(v___y_252_, 2);
v___x_256_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0_spec__1(v_msg_249_, v___y_250_, v___y_251_, v___y_252_, v___y_253_);
v_a_257_ = lean_ctor_get(v___x_256_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_256_);
if (v_isSharedCheck_265_ == 0)
{
v___x_259_ = v___x_256_;
v_isShared_260_ = v_isSharedCheck_265_;
goto v_resetjp_258_;
}
else
{
lean_inc(v_a_257_);
lean_dec(v___x_256_);
v___x_259_ = lean_box(0);
v_isShared_260_ = v_isSharedCheck_265_;
goto v_resetjp_258_;
}
v_resetjp_258_:
{
lean_object* v___x_261_; lean_object* v___x_263_; 
lean_inc(v_ref_255_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_ref_255_);
lean_ctor_set(v___x_261_, 1, v_a_257_);
if (v_isShared_260_ == 0)
{
lean_ctor_set_tag(v___x_259_, 1);
lean_ctor_set(v___x_259_, 0, v___x_261_);
v___x_263_ = v___x_259_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg___boxed(lean_object* v_msg_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(lean_object* v_ref_273_, lean_object* v_msg_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_){
_start:
{
lean_object* v_toCold_280_; lean_object* v_currRecDepth_281_; lean_object* v_ref_282_; uint16_t v_optionFlags_283_; uint8_t v_suppressElabErrors_284_; uint8_t v_checkDeprecated_285_; uint8_t v_isRecordingDeps_286_; lean_object* v_ref_287_; lean_object* v___x_288_; lean_object* v___x_289_; 
v_toCold_280_ = lean_ctor_get(v___y_277_, 0);
v_currRecDepth_281_ = lean_ctor_get(v___y_277_, 1);
v_ref_282_ = lean_ctor_get(v___y_277_, 2);
v_optionFlags_283_ = lean_ctor_get_uint16(v___y_277_, sizeof(void*)*3);
v_suppressElabErrors_284_ = lean_ctor_get_uint8(v___y_277_, sizeof(void*)*3 + 2);
v_checkDeprecated_285_ = lean_ctor_get_uint8(v___y_277_, sizeof(void*)*3 + 3);
v_isRecordingDeps_286_ = lean_ctor_get_uint8(v___y_277_, sizeof(void*)*3 + 4);
v_ref_287_ = l_Lean_replaceRef(v_ref_273_, v_ref_282_);
lean_inc(v_currRecDepth_281_);
lean_inc_ref(v_toCold_280_);
v___x_288_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_288_, 0, v_toCold_280_);
lean_ctor_set(v___x_288_, 1, v_currRecDepth_281_);
lean_ctor_set(v___x_288_, 2, v_ref_287_);
lean_ctor_set_uint16(v___x_288_, sizeof(void*)*3, v_optionFlags_283_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 2, v_suppressElabErrors_284_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 3, v_checkDeprecated_285_);
lean_ctor_set_uint8(v___x_288_, sizeof(void*)*3 + 4, v_isRecordingDeps_286_);
v___x_289_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_274_, v___y_275_, v___y_276_, v___x_288_, v___y_278_);
lean_dec_ref_known(v___x_288_, 3);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg___boxed(lean_object* v_ref_290_, lean_object* v_msg_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v_ref_290_, v_msg_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_);
lean_dec(v___y_295_);
lean_dec_ref(v___y_294_);
lean_dec(v___y_293_);
lean_dec_ref(v___y_292_);
lean_dec(v_ref_290_);
return v_res_297_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1(void){
_start:
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__0));
v___x_300_ = l_Lean_stringToMessageData(v___x_299_);
return v___x_300_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_302_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__2));
v___x_303_ = l_Lean_stringToMessageData(v___x_302_);
return v___x_303_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; 
v___x_305_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__4));
v___x_306_ = l_Lean_stringToMessageData(v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7(void){
_start:
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__6));
v___x_309_ = l_Lean_stringToMessageData(v___x_308_);
return v___x_309_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__8));
v___x_312_ = l_Lean_stringToMessageData(v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(lean_object* v_srcOffset_313_, lean_object* v_via_314_, lean_object* v_p_315_, lean_object* v_msg_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_note_323_; lean_object* v___y_324_; lean_object* v___y_325_; lean_object* v___y_326_; lean_object* v___y_327_; 
if (lean_obj_tag(v_via_314_) == 0)
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_MessageData_nil;
v_note_323_ = v___x_339_;
v___y_324_ = v_a_317_;
v___y_325_ = v_a_318_;
v___y_326_ = v_a_319_;
v___y_327_ = v_a_320_;
goto v___jp_322_;
}
else
{
lean_object* v_val_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_384_; 
v_val_340_ = lean_ctor_get(v_via_314_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v_via_314_);
if (v_isSharedCheck_384_ == 0)
{
v___x_342_ = v_via_314_;
v_isShared_343_ = v_isSharedCheck_384_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_val_340_);
lean_dec(v_via_314_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_384_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v_toCold_344_; lean_object* v_fst_345_; lean_object* v_snd_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_383_; 
v_toCold_344_ = lean_ctor_get(v_a_319_, 0);
v_fst_345_ = lean_ctor_get(v_val_340_, 0);
v_snd_346_ = lean_ctor_get(v_val_340_, 1);
v_isSharedCheck_383_ = !lean_is_exclusive(v_val_340_);
if (v_isSharedCheck_383_ == 0)
{
v___x_348_ = v_val_340_;
v_isShared_349_ = v_isSharedCheck_383_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_snd_346_);
lean_inc(v_fst_345_);
lean_dec(v_val_340_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_383_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v_fileMap_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v_line_353_; lean_object* v_column_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_382_; 
v_fileMap_350_ = lean_ctor_get(v_toCold_344_, 1);
v___x_351_ = lean_nat_add(v_srcOffset_313_, v_snd_346_);
lean_dec(v_snd_346_);
lean_inc_ref(v_fileMap_350_);
v___x_352_ = l_Lean_FileMap_toPosition(v_fileMap_350_, v___x_351_);
lean_dec(v___x_351_);
v_line_353_ = lean_ctor_get(v___x_352_, 0);
v_column_354_ = lean_ctor_get(v___x_352_, 1);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_382_ == 0)
{
v___x_356_ = v___x_352_;
v_isShared_357_ = v_isSharedCheck_382_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_column_354_);
lean_inc(v_line_353_);
lean_dec(v___x_352_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_382_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_358_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__3);
v___x_359_ = l_Lean_MessageData_ofName(v_fst_345_);
if (v_isShared_357_ == 0)
{
lean_ctor_set_tag(v___x_356_, 7);
lean_ctor_set(v___x_356_, 1, v___x_359_);
lean_ctor_set(v___x_356_, 0, v___x_358_);
v___x_361_ = v___x_356_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_358_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v___x_359_);
v___x_361_ = v_reuseFailAlloc_381_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_362_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__5);
if (v_isShared_349_ == 0)
{
lean_ctor_set_tag(v___x_348_, 7);
lean_ctor_set(v___x_348_, 1, v___x_362_);
lean_ctor_set(v___x_348_, 0, v___x_361_);
v___x_364_ = v___x_348_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_380_; 
v_reuseFailAlloc_380_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_380_, 0, v___x_361_);
lean_ctor_set(v_reuseFailAlloc_380_, 1, v___x_362_);
v___x_364_ = v_reuseFailAlloc_380_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; lean_object* v___x_367_; 
v___x_365_ = l_Nat_reprFast(v_line_353_);
lean_dec(v_line_353_);
if (v_isShared_343_ == 0)
{
lean_ctor_set_tag(v___x_342_, 3);
lean_ctor_set(v___x_342_, 0, v___x_365_);
v___x_367_ = v___x_342_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v___x_365_);
v___x_367_ = v_reuseFailAlloc_379_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_368_ = l_Lean_MessageData_ofFormat(v___x_367_);
v___x_369_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_369_, 0, v___x_364_);
lean_ctor_set(v___x_369_, 1, v___x_368_);
v___x_370_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__7);
v___x_371_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_371_, 0, v___x_369_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
v___x_372_ = l_Nat_reprFast(v_column_354_);
lean_dec(v_column_354_);
v___x_373_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_373_, 0, v___x_372_);
v___x_374_ = l_Lean_MessageData_ofFormat(v___x_373_);
v___x_375_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_371_);
lean_ctor_set(v___x_375_, 1, v___x_374_);
v___x_376_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__9);
v___x_377_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_377_, 0, v___x_375_);
lean_ctor_set(v___x_377_, 1, v___x_376_);
v___x_378_ = l_Lean_MessageData_note(v___x_377_);
v_note_323_ = v___x_378_;
v___y_324_ = v_a_317_;
v___y_325_ = v_a_318_;
v___y_326_ = v_a_319_;
v___y_327_ = v_a_320_;
goto v___jp_322_;
}
}
}
}
}
}
}
v___jp_322_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_328_ = lean_nat_add(v_srcOffset_313_, v_p_315_);
v___x_329_ = lean_unsigned_to_nat(1u);
v___x_330_ = lean_nat_add(v___x_328_, v___x_329_);
v___x_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_331_, 0, v___x_328_);
lean_ctor_set(v___x_331_, 1, v___x_330_);
v___x_332_ = 1;
v___x_333_ = l_Lean_Syntax_ofRange(v___x_331_, v___x_332_);
v___x_334_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___closed__1);
v___x_335_ = l_Lean_indentD(v_msg_316_);
v___x_336_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_334_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v___x_337_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v_note_323_);
v___x_338_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v___x_333_, v___x_337_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
lean_dec(v___x_333_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail___boxed(lean_object* v_srcOffset_385_, lean_object* v_via_386_, lean_object* v_p_387_, lean_object* v_msg_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_385_, v_via_386_, v_p_387_, v_msg_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_p_387_);
lean_dec(v_srcOffset_385_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(lean_object* v_00_u03b1_395_, lean_object* v_ref_396_, lean_object* v_msg_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___redArg(v_ref_396_, v_msg_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0___boxed(lean_object* v_00_u03b1_404_, lean_object* v_ref_405_, lean_object* v_msg_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0(v_00_u03b1_404_, v_ref_405_, v_msg_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
lean_dec(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v_ref_405_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(lean_object* v_00_u03b1_413_, lean_object* v_msg_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___redArg(v_msg_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0___boxed(lean_object* v_00_u03b1_421_, lean_object* v_msg_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail_spec__0_spec__0(v_00_u03b1_421_, v_msg_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
return v_res_428_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__0));
v___x_431_ = l_Lean_stringToMessageData(v___x_430_);
return v___x_431_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__2));
v___x_434_ = l_Lean_stringToMessageData(v___x_433_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(lean_object* v_srcOffset_435_, lean_object* v_via_436_, lean_object* v_p_437_, lean_object* v_t_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
lean_object* v___x_444_; 
lean_inc_ref(v_t_438_);
v___x_444_ = lean_infer_type(v_t_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_);
if (lean_obj_tag(v___x_444_) == 0)
{
lean_object* v_a_445_; lean_object* v___x_446_; 
v_a_445_ = lean_ctor_get(v___x_444_, 0);
lean_inc(v_a_445_);
lean_dec_ref_known(v___x_444_, 1);
v___x_446_ = lean_whnf(v_a_445_, v_a_439_, v_a_440_, v_a_441_, v_a_442_);
if (lean_obj_tag(v___x_446_) == 0)
{
lean_object* v_a_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_464_; 
v_a_447_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_464_ == 0)
{
v___x_449_ = v___x_446_;
v_isShared_450_ = v_isSharedCheck_464_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_a_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_464_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
uint8_t v___x_451_; 
v___x_451_ = l_Lean_Expr_isSort(v_a_447_);
if (v___x_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; 
lean_del_object(v___x_449_);
v___x_452_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__1);
v___x_453_ = l_Lean_indentExpr(v_t_438_);
v___x_454_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_454_, 0, v___x_452_);
lean_ctor_set(v___x_454_, 1, v___x_453_);
v___x_455_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3);
v___x_456_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_456_, 0, v___x_454_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = l_Lean_indentExpr(v_a_447_);
v___x_458_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
v___x_459_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_435_, v_via_436_, v_p_437_, v___x_458_, v_a_439_, v_a_440_, v_a_441_, v_a_442_);
return v___x_459_;
}
else
{
lean_object* v___x_460_; lean_object* v___x_462_; 
lean_dec(v_a_447_);
lean_dec_ref(v_t_438_);
lean_dec(v_via_436_);
v___x_460_ = lean_box(0);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 0, v___x_460_);
v___x_462_ = v___x_449_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
else
{
lean_object* v_a_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_472_; 
lean_dec_ref(v_t_438_);
lean_dec(v_via_436_);
v_a_465_ = lean_ctor_get(v___x_446_, 0);
v_isSharedCheck_472_ = !lean_is_exclusive(v___x_446_);
if (v_isSharedCheck_472_ == 0)
{
v___x_467_ = v___x_446_;
v_isShared_468_ = v_isSharedCheck_472_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_a_465_);
lean_dec(v___x_446_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_472_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
lean_object* v___x_470_; 
if (v_isShared_468_ == 0)
{
v___x_470_ = v___x_467_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_a_465_);
v___x_470_ = v_reuseFailAlloc_471_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
return v___x_470_;
}
}
}
}
else
{
lean_object* v_a_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_480_; 
lean_dec_ref(v_t_438_);
lean_dec(v_via_436_);
v_a_473_ = lean_ctor_get(v___x_444_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_480_ == 0)
{
v___x_475_ = v___x_444_;
v_isShared_476_ = v_isSharedCheck_480_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_a_473_);
lean_dec(v___x_444_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_480_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_478_; 
if (v_isShared_476_ == 0)
{
v___x_478_ = v___x_475_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_a_473_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___boxed(lean_object* v_srcOffset_481_, lean_object* v_via_482_, lean_object* v_p_483_, lean_object* v_t_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_){
_start:
{
lean_object* v_res_490_; 
v_res_490_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_481_, v_via_482_, v_p_483_, v_t_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_);
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec(v_p_483_);
lean_dec(v_srcOffset_481_);
return v_res_490_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__2));
v___x_496_ = l_Lean_stringToMessageData(v___x_495_);
return v___x_496_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5(void){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_498_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__4));
v___x_499_ = l_Lean_stringToMessageData(v___x_498_);
return v___x_499_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; 
v___x_501_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__6));
v___x_502_ = l_Lean_stringToMessageData(v___x_501_);
return v___x_502_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__8));
v___x_505_ = l_Lean_stringToMessageData(v___x_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(lean_object* v_a_506_, lean_object* v_ty_507_){
_start:
{
if (lean_obj_tag(v_a_506_) == 9)
{
lean_object* v_a_508_; 
v_a_508_ = lean_ctor_get(v_a_506_, 0);
lean_inc_ref(v_a_508_);
lean_dec_ref_known(v_a_506_, 1);
if (lean_obj_tag(v_a_508_) == 0)
{
lean_object* v_val_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_533_; 
v_val_509_ = lean_ctor_get(v_a_508_, 0);
v_isSharedCheck_533_ = !lean_is_exclusive(v_a_508_);
if (v_isSharedCheck_533_ == 0)
{
v___x_511_ = v_a_508_;
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_val_509_);
lean_dec(v_a_508_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_533_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__1));
v___x_514_ = l_Lean_Expr_isConstOf(v_ty_507_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_515_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__3);
v___x_516_ = l_Nat_reprFast(v_val_509_);
lean_dec(v_val_509_);
if (v_isShared_512_ == 0)
{
lean_ctor_set_tag(v___x_511_, 3);
lean_ctor_set(v___x_511_, 0, v___x_516_);
v___x_518_ = v___x_511_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_516_);
v___x_518_ = v_reuseFailAlloc_531_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_519_ = l_Lean_MessageData_ofFormat(v___x_518_);
lean_inc_ref(v___x_519_);
v___x_520_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_515_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
v___x_521_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__5);
v___x_522_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_522_, 0, v___x_520_);
lean_ctor_set(v___x_522_, 1, v___x_521_);
v___x_523_ = l_Lean_indentExpr(v_ty_507_);
v___x_524_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_522_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
v___x_525_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__7);
v___x_526_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_524_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
v___x_527_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___x_519_);
v___x_528_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint___closed__9);
v___x_529_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_527_);
lean_ctor_set(v___x_529_, 1, v___x_528_);
v___x_530_ = l_Lean_MessageData_hint_x27(v___x_529_);
return v___x_530_;
}
}
else
{
lean_object* v___x_532_; 
lean_del_object(v___x_511_);
lean_dec(v_val_509_);
lean_dec_ref(v_ty_507_);
v___x_532_ = l_Lean_MessageData_nil;
return v___x_532_;
}
}
}
else
{
lean_object* v___x_534_; 
lean_dec_ref(v_a_508_);
lean_dec_ref(v_ty_507_);
v___x_534_ = l_Lean_MessageData_nil;
return v___x_534_;
}
}
else
{
lean_object* v___x_535_; 
lean_dec_ref(v_ty_507_);
lean_dec_ref(v_a_506_);
v___x_535_ = l_Lean_MessageData_nil;
return v___x_535_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(lean_object* v_k_536_, lean_object* v_b_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_){
_start:
{
lean_object* v___x_543_; 
lean_inc(v___y_541_);
lean_inc_ref(v___y_540_);
lean_inc(v___y_539_);
lean_inc_ref(v___y_538_);
v___x_543_ = lean_apply_6(v_k_536_, v_b_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, lean_box(0));
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_544_, lean_object* v_b_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0(v_k_544_, v_b_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(lean_object* v_name_552_, uint8_t v_bi_553_, lean_object* v_type_554_, lean_object* v_k_555_, uint8_t v_kind_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v___f_562_; lean_object* v___x_563_; 
v___f_562_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_562_, 0, v_k_555_);
v___x_563_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_552_, v_bi_553_, v_type_554_, v___f_562_, v_kind_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
if (lean_obj_tag(v___x_563_) == 0)
{
lean_object* v_a_564_; lean_object* v___x_566_; uint8_t v_isShared_567_; uint8_t v_isSharedCheck_571_; 
v_a_564_ = lean_ctor_get(v___x_563_, 0);
v_isSharedCheck_571_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_571_ == 0)
{
v___x_566_ = v___x_563_;
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
else
{
lean_inc(v_a_564_);
lean_dec(v___x_563_);
v___x_566_ = lean_box(0);
v_isShared_567_ = v_isSharedCheck_571_;
goto v_resetjp_565_;
}
v_resetjp_565_:
{
lean_object* v___x_569_; 
if (v_isShared_567_ == 0)
{
v___x_569_ = v___x_566_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_a_564_);
v___x_569_ = v_reuseFailAlloc_570_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
return v___x_569_;
}
}
}
else
{
lean_object* v_a_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_579_; 
v_a_572_ = lean_ctor_get(v___x_563_, 0);
v_isSharedCheck_579_ = !lean_is_exclusive(v___x_563_);
if (v_isSharedCheck_579_ == 0)
{
v___x_574_ = v___x_563_;
v_isShared_575_ = v_isSharedCheck_579_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_a_572_);
lean_dec(v___x_563_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_579_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v___x_577_; 
if (v_isShared_575_ == 0)
{
v___x_577_ = v___x_574_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_578_; 
v_reuseFailAlloc_578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_578_, 0, v_a_572_);
v___x_577_ = v_reuseFailAlloc_578_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
return v___x_577_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___boxed(lean_object* v_name_580_, lean_object* v_bi_581_, lean_object* v_type_582_, lean_object* v_k_583_, lean_object* v_kind_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
uint8_t v_bi_boxed_590_; uint8_t v_kind_boxed_591_; lean_object* v_res_592_; 
v_bi_boxed_590_ = lean_unbox(v_bi_581_);
v_kind_boxed_591_ = lean_unbox(v_kind_584_);
v_res_592_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_name_580_, v_bi_boxed_590_, v_type_582_, v_k_583_, v_kind_boxed_591_, v___y_585_, v___y_586_, v___y_587_, v___y_588_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(lean_object* v_00_u03b1_593_, lean_object* v_name_594_, uint8_t v_bi_595_, lean_object* v_type_596_, lean_object* v_k_597_, uint8_t v_kind_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v___x_604_; 
v___x_604_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_name_594_, v_bi_595_, v_type_596_, v_k_597_, v_kind_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
return v___x_604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___boxed(lean_object* v_00_u03b1_605_, lean_object* v_name_606_, lean_object* v_bi_607_, lean_object* v_type_608_, lean_object* v_k_609_, lean_object* v_kind_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
uint8_t v_bi_boxed_616_; uint8_t v_kind_boxed_617_; lean_object* v_res_618_; 
v_bi_boxed_616_ = lean_unbox(v_bi_607_);
v_kind_boxed_617_ = lean_unbox(v_kind_610_);
v_res_618_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0(v_00_u03b1_605_, v_name_606_, v_bi_boxed_616_, v_type_608_, v_k_609_, v_kind_boxed_617_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(lean_object* v_name_619_, lean_object* v_type_620_, lean_object* v_val_621_, lean_object* v_k_622_, uint8_t v_nondep_623_, uint8_t v_kind_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_){
_start:
{
lean_object* v___f_630_; lean_object* v___x_631_; 
v___f_630_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_630_, 0, v_k_622_);
v___x_631_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_619_, v_type_620_, v_val_621_, v___f_630_, v_nondep_623_, v_kind_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_);
if (lean_obj_tag(v___x_631_) == 0)
{
lean_object* v_a_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_639_; 
v_a_632_ = lean_ctor_get(v___x_631_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_639_ == 0)
{
v___x_634_ = v___x_631_;
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_a_632_);
lean_dec(v___x_631_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_637_; 
if (v_isShared_635_ == 0)
{
v___x_637_ = v___x_634_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_a_632_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
else
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_647_; 
v_a_640_ = lean_ctor_get(v___x_631_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_647_ == 0)
{
v___x_642_ = v___x_631_;
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v___x_631_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg___boxed(lean_object* v_name_648_, lean_object* v_type_649_, lean_object* v_val_650_, lean_object* v_k_651_, lean_object* v_nondep_652_, lean_object* v_kind_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
uint8_t v_nondep_boxed_659_; uint8_t v_kind_boxed_660_; lean_object* v_res_661_; 
v_nondep_boxed_659_ = lean_unbox(v_nondep_652_);
v_kind_boxed_660_ = lean_unbox(v_kind_653_);
v_res_661_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v_name_648_, v_type_649_, v_val_650_, v_k_651_, v_nondep_boxed_659_, v_kind_boxed_660_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
return v_res_661_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(lean_object* v_00_u03b1_662_, lean_object* v_name_663_, lean_object* v_type_664_, lean_object* v_val_665_, lean_object* v_k_666_, uint8_t v_nondep_667_, uint8_t v_kind_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v_name_663_, v_type_664_, v_val_665_, v_k_666_, v_nondep_667_, v_kind_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___boxed(lean_object* v_00_u03b1_675_, lean_object* v_name_676_, lean_object* v_type_677_, lean_object* v_val_678_, lean_object* v_k_679_, lean_object* v_nondep_680_, lean_object* v_kind_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
uint8_t v_nondep_boxed_687_; uint8_t v_kind_boxed_688_; lean_object* v_res_689_; 
v_nondep_boxed_687_ = lean_unbox(v_nondep_680_);
v_kind_boxed_688_ = lean_unbox(v_kind_681_);
v_res_689_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5(v_00_u03b1_675_, v_name_676_, v_type_677_, v_val_678_, v_k_679_, v_nondep_boxed_687_, v_kind_boxed_688_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_689_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(size_t v_a_690_, lean_object* v_x_691_){
_start:
{
if (lean_obj_tag(v_x_691_) == 0)
{
uint8_t v___x_692_; 
v___x_692_ = 0;
return v___x_692_;
}
else
{
lean_object* v_key_693_; lean_object* v_tail_694_; size_t v___x_695_; uint8_t v___x_696_; 
v_key_693_ = lean_ctor_get(v_x_691_, 0);
v_tail_694_ = lean_ctor_get(v_x_691_, 2);
v___x_695_ = lean_unbox_usize(v_key_693_);
v___x_696_ = lean_usize_dec_eq(v___x_695_, v_a_690_);
if (v___x_696_ == 0)
{
v_x_691_ = v_tail_694_;
goto _start;
}
else
{
return v___x_696_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg___boxed(lean_object* v_a_698_, lean_object* v_x_699_){
_start:
{
size_t v_a_boxed_700_; uint8_t v_res_701_; lean_object* v_r_702_; 
v_a_boxed_700_ = lean_unbox_usize(v_a_698_);
lean_dec(v_a_698_);
v_res_701_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_boxed_700_, v_x_699_);
lean_dec(v_x_699_);
v_r_702_ = lean_box(v_res_701_);
return v_r_702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(lean_object* v_x_703_, lean_object* v_x_704_){
_start:
{
if (lean_obj_tag(v_x_704_) == 0)
{
return v_x_703_;
}
else
{
lean_object* v_key_705_; lean_object* v_value_706_; lean_object* v_tail_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_731_; 
v_key_705_ = lean_ctor_get(v_x_704_, 0);
v_value_706_ = lean_ctor_get(v_x_704_, 1);
v_tail_707_ = lean_ctor_get(v_x_704_, 2);
v_isSharedCheck_731_ = !lean_is_exclusive(v_x_704_);
if (v_isSharedCheck_731_ == 0)
{
v___x_709_ = v_x_704_;
v_isShared_710_ = v_isSharedCheck_731_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_tail_707_);
lean_inc(v_value_706_);
lean_inc(v_key_705_);
lean_dec(v_x_704_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_731_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_711_; size_t v___x_712_; uint64_t v___x_713_; uint64_t v___x_714_; uint64_t v___x_715_; uint64_t v_fold_716_; uint64_t v___x_717_; uint64_t v___x_718_; uint64_t v___x_719_; size_t v___x_720_; size_t v___x_721_; size_t v___x_722_; size_t v___x_723_; size_t v___x_724_; lean_object* v___x_725_; lean_object* v___x_727_; 
v___x_711_ = lean_array_get_size(v_x_703_);
v___x_712_ = lean_unbox_usize(v_key_705_);
v___x_713_ = lean_usize_to_uint64(v___x_712_);
v___x_714_ = 32ULL;
v___x_715_ = lean_uint64_shift_right(v___x_713_, v___x_714_);
v_fold_716_ = lean_uint64_xor(v___x_713_, v___x_715_);
v___x_717_ = 16ULL;
v___x_718_ = lean_uint64_shift_right(v_fold_716_, v___x_717_);
v___x_719_ = lean_uint64_xor(v_fold_716_, v___x_718_);
v___x_720_ = lean_uint64_to_usize(v___x_719_);
v___x_721_ = lean_usize_of_nat(v___x_711_);
v___x_722_ = ((size_t)1ULL);
v___x_723_ = lean_usize_sub(v___x_721_, v___x_722_);
v___x_724_ = lean_usize_land(v___x_720_, v___x_723_);
v___x_725_ = lean_array_uget_borrowed(v_x_703_, v___x_724_);
lean_inc(v___x_725_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 2, v___x_725_);
v___x_727_ = v___x_709_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v_key_705_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_value_706_);
lean_ctor_set(v_reuseFailAlloc_730_, 2, v___x_725_);
v___x_727_ = v_reuseFailAlloc_730_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
lean_object* v___x_728_; 
v___x_728_ = lean_array_uset(v_x_703_, v___x_724_, v___x_727_);
v_x_703_ = v___x_728_;
v_x_704_ = v_tail_707_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(lean_object* v_i_732_, lean_object* v_source_733_, lean_object* v_target_734_){
_start:
{
lean_object* v___x_735_; uint8_t v___x_736_; 
v___x_735_ = lean_array_get_size(v_source_733_);
v___x_736_ = lean_nat_dec_lt(v_i_732_, v___x_735_);
if (v___x_736_ == 0)
{
lean_dec_ref(v_source_733_);
lean_dec(v_i_732_);
return v_target_734_;
}
else
{
lean_object* v_es_737_; lean_object* v___x_738_; lean_object* v_source_739_; lean_object* v_target_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v_es_737_ = lean_array_fget(v_source_733_, v_i_732_);
v___x_738_ = lean_box(0);
v_source_739_ = lean_array_fset(v_source_733_, v_i_732_, v___x_738_);
v_target_740_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(v_target_734_, v_es_737_);
v___x_741_ = lean_unsigned_to_nat(1u);
v___x_742_ = lean_nat_add(v_i_732_, v___x_741_);
lean_dec(v_i_732_);
v_i_732_ = v___x_742_;
v_source_733_ = v_source_739_;
v_target_734_ = v_target_740_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(lean_object* v_data_744_){
_start:
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v_nbuckets_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_745_ = lean_array_get_size(v_data_744_);
v___x_746_ = lean_unsigned_to_nat(2u);
v_nbuckets_747_ = lean_nat_mul(v___x_745_, v___x_746_);
v___x_748_ = lean_unsigned_to_nat(0u);
v___x_749_ = lean_box(0);
v___x_750_ = lean_mk_array(v_nbuckets_747_, v___x_749_);
v___x_751_ = lean_array_propagate_mark(v_data_744_, v___x_750_);
v___x_752_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(v___x_748_, v_data_744_, v___x_751_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(lean_object* v_m_753_, size_t v_a_754_, lean_object* v_b_755_){
_start:
{
lean_object* v_size_756_; lean_object* v_buckets_757_; lean_object* v___x_758_; uint64_t v___x_759_; uint64_t v___x_760_; uint64_t v___x_761_; uint64_t v_fold_762_; uint64_t v___x_763_; uint64_t v___x_764_; uint64_t v___x_765_; size_t v___x_766_; size_t v___x_767_; size_t v___x_768_; size_t v___x_769_; size_t v___x_770_; lean_object* v_bkt_771_; uint8_t v___x_772_; 
v_size_756_ = lean_ctor_get(v_m_753_, 0);
v_buckets_757_ = lean_ctor_get(v_m_753_, 1);
v___x_758_ = lean_array_get_size(v_buckets_757_);
v___x_759_ = lean_usize_to_uint64(v_a_754_);
v___x_760_ = 32ULL;
v___x_761_ = lean_uint64_shift_right(v___x_759_, v___x_760_);
v_fold_762_ = lean_uint64_xor(v___x_759_, v___x_761_);
v___x_763_ = 16ULL;
v___x_764_ = lean_uint64_shift_right(v_fold_762_, v___x_763_);
v___x_765_ = lean_uint64_xor(v_fold_762_, v___x_764_);
v___x_766_ = lean_uint64_to_usize(v___x_765_);
v___x_767_ = lean_usize_of_nat(v___x_758_);
v___x_768_ = ((size_t)1ULL);
v___x_769_ = lean_usize_sub(v___x_767_, v___x_768_);
v___x_770_ = lean_usize_land(v___x_766_, v___x_769_);
v_bkt_771_ = lean_array_uget_borrowed(v_buckets_757_, v___x_770_);
v___x_772_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_754_, v_bkt_771_);
if (v___x_772_ == 0)
{
lean_object* v___x_774_; uint8_t v_isShared_775_; uint8_t v_isSharedCheck_794_; 
lean_inc_ref(v_buckets_757_);
lean_inc(v_size_756_);
v_isSharedCheck_794_ = !lean_is_exclusive(v_m_753_);
if (v_isSharedCheck_794_ == 0)
{
lean_object* v_unused_795_; lean_object* v_unused_796_; 
v_unused_795_ = lean_ctor_get(v_m_753_, 1);
lean_dec(v_unused_795_);
v_unused_796_ = lean_ctor_get(v_m_753_, 0);
lean_dec(v_unused_796_);
v___x_774_ = v_m_753_;
v_isShared_775_ = v_isSharedCheck_794_;
goto v_resetjp_773_;
}
else
{
lean_dec(v_m_753_);
v___x_774_ = lean_box(0);
v_isShared_775_ = v_isSharedCheck_794_;
goto v_resetjp_773_;
}
v_resetjp_773_:
{
lean_object* v___x_776_; lean_object* v_size_x27_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v_buckets_x27_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_776_ = lean_unsigned_to_nat(1u);
v_size_x27_777_ = lean_nat_add(v_size_756_, v___x_776_);
lean_dec(v_size_756_);
v___x_778_ = lean_box_usize(v_a_754_);
lean_inc(v_bkt_771_);
v___x_779_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v_b_755_);
lean_ctor_set(v___x_779_, 2, v_bkt_771_);
v_buckets_x27_780_ = lean_array_uset(v_buckets_757_, v___x_770_, v___x_779_);
v___x_781_ = lean_unsigned_to_nat(4u);
v___x_782_ = lean_nat_mul(v_size_x27_777_, v___x_781_);
v___x_783_ = lean_unsigned_to_nat(3u);
v___x_784_ = lean_nat_div(v___x_782_, v___x_783_);
lean_dec(v___x_782_);
v___x_785_ = lean_array_get_size(v_buckets_x27_780_);
v___x_786_ = lean_nat_dec_le(v___x_784_, v___x_785_);
lean_dec(v___x_784_);
if (v___x_786_ == 0)
{
lean_object* v_val_787_; lean_object* v___x_789_; 
v_val_787_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(v_buckets_x27_780_);
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 1, v_val_787_);
lean_ctor_set(v___x_774_, 0, v_size_x27_777_);
v___x_789_ = v___x_774_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_790_; 
v_reuseFailAlloc_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_790_, 0, v_size_x27_777_);
lean_ctor_set(v_reuseFailAlloc_790_, 1, v_val_787_);
v___x_789_ = v_reuseFailAlloc_790_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
return v___x_789_;
}
}
else
{
lean_object* v___x_792_; 
if (v_isShared_775_ == 0)
{
lean_ctor_set(v___x_774_, 1, v_buckets_x27_780_);
lean_ctor_set(v___x_774_, 0, v_size_x27_777_);
v___x_792_ = v___x_774_;
goto v_reusejp_791_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_size_x27_777_);
lean_ctor_set(v_reuseFailAlloc_793_, 1, v_buckets_x27_780_);
v___x_792_ = v_reuseFailAlloc_793_;
goto v_reusejp_791_;
}
v_reusejp_791_:
{
return v___x_792_;
}
}
}
}
else
{
lean_dec(v_b_755_);
return v_m_753_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg___boxed(lean_object* v_m_797_, lean_object* v_a_798_, lean_object* v_b_799_){
_start:
{
size_t v_a_boxed_800_; lean_object* v_res_801_; 
v_a_boxed_800_ = lean_unbox_usize(v_a_798_);
lean_dec(v_a_798_);
v_res_801_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v_m_797_, v_a_boxed_800_, v_b_799_);
return v_res_801_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(lean_object* v_m_802_, size_t v_a_803_){
_start:
{
lean_object* v_buckets_804_; lean_object* v___x_805_; uint64_t v___x_806_; uint64_t v___x_807_; uint64_t v___x_808_; uint64_t v_fold_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; size_t v___x_813_; size_t v___x_814_; size_t v___x_815_; size_t v___x_816_; size_t v___x_817_; lean_object* v___x_818_; uint8_t v___x_819_; 
v_buckets_804_ = lean_ctor_get(v_m_802_, 1);
v___x_805_ = lean_array_get_size(v_buckets_804_);
v___x_806_ = lean_usize_to_uint64(v_a_803_);
v___x_807_ = 32ULL;
v___x_808_ = lean_uint64_shift_right(v___x_806_, v___x_807_);
v_fold_809_ = lean_uint64_xor(v___x_806_, v___x_808_);
v___x_810_ = 16ULL;
v___x_811_ = lean_uint64_shift_right(v_fold_809_, v___x_810_);
v___x_812_ = lean_uint64_xor(v_fold_809_, v___x_811_);
v___x_813_ = lean_uint64_to_usize(v___x_812_);
v___x_814_ = lean_usize_of_nat(v___x_805_);
v___x_815_ = ((size_t)1ULL);
v___x_816_ = lean_usize_sub(v___x_814_, v___x_815_);
v___x_817_ = lean_usize_land(v___x_813_, v___x_816_);
v___x_818_ = lean_array_uget_borrowed(v_buckets_804_, v___x_817_);
v___x_819_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_803_, v___x_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg___boxed(lean_object* v_m_820_, lean_object* v_a_821_){
_start:
{
size_t v_a_boxed_822_; uint8_t v_res_823_; lean_object* v_r_824_; 
v_a_boxed_822_ = lean_unbox_usize(v_a_821_);
lean_dec(v_a_821_);
v_res_823_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v_m_820_, v_a_boxed_822_);
lean_dec_ref(v_m_820_);
v_r_824_ = lean_box(v_res_823_);
return v_r_824_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(size_t v_a_825_, lean_object* v_x_826_){
_start:
{
if (lean_obj_tag(v_x_826_) == 0)
{
lean_object* v___x_827_; 
v___x_827_ = lean_box(0);
return v___x_827_;
}
else
{
lean_object* v_key_828_; lean_object* v_value_829_; lean_object* v_tail_830_; size_t v___x_831_; uint8_t v___x_832_; 
v_key_828_ = lean_ctor_get(v_x_826_, 0);
v_value_829_ = lean_ctor_get(v_x_826_, 1);
v_tail_830_ = lean_ctor_get(v_x_826_, 2);
v___x_831_ = lean_unbox_usize(v_key_828_);
v___x_832_ = lean_usize_dec_eq(v___x_831_, v_a_825_);
if (v___x_832_ == 0)
{
v_x_826_ = v_tail_830_;
goto _start;
}
else
{
lean_object* v___x_834_; 
lean_inc(v_value_829_);
v___x_834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_834_, 0, v_value_829_);
return v___x_834_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg___boxed(lean_object* v_a_835_, lean_object* v_x_836_){
_start:
{
size_t v_a_boxed_837_; lean_object* v_res_838_; 
v_a_boxed_837_ = lean_unbox_usize(v_a_835_);
lean_dec(v_a_835_);
v_res_838_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_boxed_837_, v_x_836_);
lean_dec(v_x_836_);
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(lean_object* v_m_839_, size_t v_a_840_){
_start:
{
lean_object* v_buckets_841_; lean_object* v___x_842_; uint64_t v___x_843_; uint64_t v___x_844_; uint64_t v___x_845_; uint64_t v_fold_846_; uint64_t v___x_847_; uint64_t v___x_848_; uint64_t v___x_849_; size_t v___x_850_; size_t v___x_851_; size_t v___x_852_; size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_buckets_841_ = lean_ctor_get(v_m_839_, 1);
v___x_842_ = lean_array_get_size(v_buckets_841_);
v___x_843_ = lean_usize_to_uint64(v_a_840_);
v___x_844_ = 32ULL;
v___x_845_ = lean_uint64_shift_right(v___x_843_, v___x_844_);
v_fold_846_ = lean_uint64_xor(v___x_843_, v___x_845_);
v___x_847_ = 16ULL;
v___x_848_ = lean_uint64_shift_right(v_fold_846_, v___x_847_);
v___x_849_ = lean_uint64_xor(v_fold_846_, v___x_848_);
v___x_850_ = lean_uint64_to_usize(v___x_849_);
v___x_851_ = lean_usize_of_nat(v___x_842_);
v___x_852_ = ((size_t)1ULL);
v___x_853_ = lean_usize_sub(v___x_851_, v___x_852_);
v___x_854_ = lean_usize_land(v___x_850_, v___x_853_);
v___x_855_ = lean_array_uget_borrowed(v_buckets_841_, v___x_854_);
v___x_856_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_840_, v___x_855_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg___boxed(lean_object* v_m_857_, lean_object* v_a_858_){
_start:
{
size_t v_a_boxed_859_; lean_object* v_res_860_; 
v_a_boxed_859_ = lean_unbox_usize(v_a_858_);
lean_dec(v_a_858_);
v_res_860_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_m_857_, v_a_boxed_859_);
lean_dec_ref(v_m_857_);
return v_res_860_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__0));
v___x_863_ = l_Lean_stringToMessageData(v___x_862_);
return v___x_863_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__2));
v___x_866_ = l_Lean_stringToMessageData(v___x_865_);
return v___x_866_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_868_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__4));
v___x_869_ = l_Lean_stringToMessageData(v___x_868_);
return v___x_869_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__6));
v___x_872_ = l_Lean_stringToMessageData(v___x_871_);
return v___x_872_;
}
}
static lean_object* _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9(void){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__8));
v___x_875_ = l_Lean_stringToMessageData(v___x_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(lean_object* v___y_876_, lean_object* v___x_877_, lean_object* v_srcOffset_878_, lean_object* v_snd_879_, lean_object* v_fst_880_, lean_object* v_range_881_, lean_object* v_b_882_, lean_object* v_i_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v_stop_889_; lean_object* v_step_890_; lean_object* v_a_892_; lean_object* v___y_896_; lean_object* v___y_897_; uint8_t v___x_899_; 
v_stop_889_ = lean_ctor_get(v_range_881_, 1);
v_step_890_ = lean_ctor_get(v_range_881_, 2);
v___x_899_ = lean_nat_dec_lt(v_i_883_, v_stop_889_);
if (v___x_899_ == 0)
{
lean_object* v___x_900_; 
lean_dec(v_i_883_);
lean_dec(v_snd_879_);
lean_dec_ref(v___x_877_);
v___x_900_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_900_, 0, v_b_882_);
return v___x_900_;
}
else
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v_fty_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; lean_object* v___y_909_; uint8_t v___x_973_; 
v___x_901_ = l_Lean_instInhabitedExpr;
v___x_902_ = lean_unsigned_to_nat(1u);
v___x_903_ = lean_unsigned_to_nat(0u);
v___x_973_ = l_Lean_Expr_isForall(v_b_882_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; 
v___x_974_ = lean_whnf(v_b_882_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
if (lean_obj_tag(v___x_974_) == 0)
{
lean_object* v_a_975_; 
v_a_975_ = lean_ctor_get(v___x_974_, 0);
lean_inc(v_a_975_);
lean_dec_ref_known(v___x_974_, 1);
v_fty_905_ = v_a_975_;
v___y_906_ = v___y_884_;
v___y_907_ = v___y_885_;
v___y_908_ = v___y_886_;
v___y_909_ = v___y_887_;
goto v___jp_904_;
}
else
{
lean_dec(v_i_883_);
lean_dec(v_snd_879_);
lean_dec_ref(v___x_877_);
return v___x_974_;
}
}
else
{
v_fty_905_ = v_b_882_;
v___y_906_ = v___y_884_;
v___y_907_ = v___y_885_;
v___y_908_ = v___y_886_;
v___y_909_ = v___y_887_;
goto v___jp_904_;
}
v___jp_904_:
{
if (lean_obj_tag(v_fty_905_) == 7)
{
lean_object* v_binderType_910_; lean_object* v_body_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v_binderType_910_ = lean_ctor_get(v_fty_905_, 1);
lean_inc_ref(v_binderType_910_);
v_body_911_ = lean_ctor_get(v_fty_905_, 2);
lean_inc_ref(v_body_911_);
lean_dec_ref_known(v_fty_905_, 3);
v___x_912_ = lean_array_get_borrowed(v___x_901_, v___y_876_, v_i_883_);
lean_inc(v___x_912_);
v___x_913_ = lean_infer_type(v___x_912_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
if (lean_obj_tag(v___x_913_) == 0)
{
lean_object* v_a_914_; lean_object* v___x_915_; 
v_a_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc_n(v_a_914_, 2);
lean_dec_ref_known(v___x_913_, 1);
lean_inc_ref(v_binderType_910_);
v___x_915_ = l_Lean_Meta_isExprDefEq(v_binderType_910_, v_a_914_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
if (lean_obj_tag(v___x_915_) == 0)
{
lean_object* v_a_916_; uint8_t v___x_917_; 
v_a_916_ = lean_ctor_get(v___x_915_, 0);
lean_inc(v_a_916_);
lean_dec_ref_known(v___x_915_, 1);
v___x_917_ = lean_unbox(v_a_916_);
lean_dec(v_a_916_);
if (v___x_917_ == 0)
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
lean_dec_ref(v_body_911_);
v___x_918_ = lean_nat_add(v_i_883_, v___x_902_);
lean_dec(v_i_883_);
v___x_919_ = l_Array_extract___redArg(v___y_876_, v___x_903_, v___x_918_);
v___x_920_ = l_Lean_mkAppN(v___x_877_, v___x_919_);
lean_dec_ref(v___x_919_);
v___x_921_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__1);
v___x_922_ = l_Lean_indentExpr(v___x_920_);
v___x_923_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_921_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__3);
v___x_925_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_923_);
lean_ctor_set(v___x_925_, 1, v___x_924_);
lean_inc_n(v___x_912_, 2);
v___x_926_ = l_Lean_indentExpr(v___x_912_);
v___x_927_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_927_, 0, v___x_925_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v___x_928_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5);
v___x_929_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_927_);
lean_ctor_set(v___x_929_, 1, v___x_928_);
v___x_930_ = l_Lean_indentExpr(v_a_914_);
v___x_931_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_929_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
v___x_932_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7);
v___x_933_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_931_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
lean_inc_ref(v_binderType_910_);
v___x_934_ = l_Lean_indentExpr(v_binderType_910_);
v___x_935_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(v___x_912_, v_binderType_910_);
v___x_937_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_935_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_878_, v_snd_879_, v_fst_880_, v___x_937_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v_a_939_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___x_938_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_938_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_944_; 
if (v_isShared_942_ == 0)
{
v___x_944_ = v___x_941_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_939_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
else
{
lean_dec(v_a_914_);
lean_dec_ref(v_binderType_910_);
lean_inc(v___x_912_);
v___y_896_ = v_body_911_;
v___y_897_ = v___x_912_;
goto v___jp_895_;
}
}
else
{
lean_object* v_a_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_954_; 
lean_dec(v_a_914_);
lean_dec_ref(v_body_911_);
lean_dec_ref(v_binderType_910_);
lean_dec(v_i_883_);
lean_dec(v_snd_879_);
lean_dec_ref(v___x_877_);
v_a_947_ = lean_ctor_get(v___x_915_, 0);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_915_);
if (v_isSharedCheck_954_ == 0)
{
v___x_949_ = v___x_915_;
v_isShared_950_ = v_isSharedCheck_954_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_a_947_);
lean_dec(v___x_915_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_954_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v___x_952_; 
if (v_isShared_950_ == 0)
{
v___x_952_ = v___x_949_;
goto v_reusejp_951_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_a_947_);
v___x_952_ = v_reuseFailAlloc_953_;
goto v_reusejp_951_;
}
v_reusejp_951_:
{
return v___x_952_;
}
}
}
}
else
{
lean_dec_ref(v_body_911_);
lean_dec_ref(v_binderType_910_);
lean_dec(v_i_883_);
lean_dec(v_snd_879_);
lean_dec_ref(v___x_877_);
return v___x_913_;
}
}
else
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v_a_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_972_; 
v___x_955_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__9);
v___x_956_ = l_Array_extract___redArg(v___y_876_, v___x_903_, v_i_883_);
v___x_957_ = l_Lean_mkAppN(v___x_877_, v___x_956_);
lean_dec_ref(v___x_956_);
v___x_958_ = l_Lean_indentExpr(v___x_957_);
v___x_959_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_959_, 0, v___x_955_);
lean_ctor_set(v___x_959_, 1, v___x_958_);
v___x_960_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt___closed__3);
v___x_961_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
v___x_962_ = l_Lean_indentExpr(v_fty_905_);
v___x_963_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_961_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
v___x_964_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_878_, v_snd_879_, v_fst_880_, v___x_963_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v_a_965_ = lean_ctor_get(v___x_964_, 0);
v_isSharedCheck_972_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_972_ == 0)
{
v___x_967_ = v___x_964_;
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_a_965_);
lean_dec(v___x_964_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_972_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_970_; 
if (v_isShared_968_ == 0)
{
v___x_970_ = v___x_967_;
goto v_reusejp_969_;
}
else
{
lean_object* v_reuseFailAlloc_971_; 
v_reuseFailAlloc_971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_971_, 0, v_a_965_);
v___x_970_ = v_reuseFailAlloc_971_;
goto v_reusejp_969_;
}
v_reusejp_969_:
{
return v___x_970_;
}
}
}
}
}
v___jp_891_:
{
lean_object* v___x_893_; 
v___x_893_ = lean_nat_add(v_i_883_, v_step_890_);
lean_dec(v_i_883_);
v_b_882_ = v_a_892_;
v_i_883_ = v___x_893_;
goto _start;
}
v___jp_895_:
{
lean_object* v___x_898_; 
v___x_898_ = lean_expr_instantiate1(v___y_896_, v___y_897_);
lean_dec_ref(v___y_897_);
lean_dec_ref(v___y_896_);
v_a_892_ = v___x_898_;
goto v___jp_891_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___boxed(lean_object* v___y_976_, lean_object* v___x_977_, lean_object* v_srcOffset_978_, lean_object* v_snd_979_, lean_object* v_fst_980_, lean_object* v_range_981_, lean_object* v_b_982_, lean_object* v_i_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
lean_object* v_res_989_; 
v_res_989_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_976_, v___x_977_, v_srcOffset_978_, v_snd_979_, v_fst_980_, v_range_981_, v_b_982_, v_i_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec_ref(v_range_981_);
lean_dec(v_fst_980_);
lean_dec(v_srcOffset_978_);
lean_dec_ref(v___y_976_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v_srcOffset_992_, lean_object* v_positions_993_, lean_object* v_metaUses_994_, lean_object* v_seen_995_, lean_object* v_keep_996_, lean_object* v_snd_997_, lean_object* v_fst_998_, lean_object* v_range_999_, lean_object* v_b_1000_, lean_object* v_i_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v_stop_1007_; lean_object* v_step_1008_; uint8_t v___x_1009_; 
v_stop_1007_ = lean_ctor_get(v_range_999_, 1);
v_step_1008_ = lean_ctor_get(v_range_999_, 2);
v___x_1009_ = lean_nat_dec_lt(v_i_1001_, v_stop_1007_);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; 
lean_dec(v_i_1001_);
lean_dec(v_fst_998_);
lean_dec(v_snd_997_);
lean_dec(v_keep_996_);
lean_dec(v_seen_995_);
lean_dec_ref(v_metaUses_994_);
lean_dec_ref(v_positions_993_);
lean_dec(v_srcOffset_992_);
v___x_1010_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1010_, 0, v_b_1000_);
return v___x_1010_;
}
else
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1011_ = l_Lean_instInhabitedExpr;
v___x_1012_ = lean_box(0);
v___x_1013_ = lean_array_get_borrowed(v___x_1011_, v___y_990_, v_i_1001_);
v___x_1014_ = lean_array_get_borrowed(v___x_1011_, v___y_991_, v_i_1001_);
lean_inc(v_fst_998_);
lean_inc(v___x_1014_);
lean_inc(v___x_1013_);
lean_inc(v_snd_997_);
lean_inc(v_keep_996_);
lean_inc(v_seen_995_);
lean_inc_ref(v_metaUses_994_);
lean_inc_ref(v_positions_993_);
lean_inc(v_srcOffset_992_);
v___x_1015_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_992_, v_positions_993_, v_metaUses_994_, v_seen_995_, v_keep_996_, v_snd_997_, v___x_1013_, v___x_1014_, v_fst_998_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
if (lean_obj_tag(v___x_1015_) == 0)
{
lean_object* v___x_1016_; 
lean_dec_ref_known(v___x_1015_, 1);
v___x_1016_ = lean_nat_add(v_i_1001_, v_step_1008_);
lean_dec(v_i_1001_);
v_b_1000_ = v___x_1012_;
v_i_1001_ = v___x_1016_;
goto _start;
}
else
{
lean_dec(v_i_1001_);
lean_dec(v_fst_998_);
lean_dec(v_snd_997_);
lean_dec(v_keep_996_);
lean_dec(v_seen_995_);
lean_dec_ref(v_metaUses_994_);
lean_dec_ref(v_positions_993_);
lean_dec(v_srcOffset_992_);
return v___x_1015_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed(lean_object* v_b_u2081_1020_, lean_object* v_srcOffset_1021_, lean_object* v_positions_1022_, lean_object* v_metaUses_1023_, lean_object* v_seen_1024_, lean_object* v_keep_1025_, lean_object* v_snd_1026_, lean_object* v_b_1027_, lean_object* v_fst_1028_, lean_object* v_x_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(v_b_u2081_1020_, v_srcOffset_1021_, v_positions_1022_, v_metaUses_1023_, v_seen_1024_, v_keep_1025_, v_snd_1026_, v_b_1027_, v_fst_1028_, v_x_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec_ref(v_x_1029_);
lean_dec_ref(v_b_u2081_1020_);
return v_res_1035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(lean_object* v_body_1036_, lean_object* v_srcOffset_1037_, lean_object* v_positions_1038_, lean_object* v_metaUses_1039_, lean_object* v_seen_1040_, lean_object* v_keep_1041_, lean_object* v_snd_1042_, lean_object* v_body_1043_, lean_object* v_fst_1044_, lean_object* v_x_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1051_ = lean_expr_instantiate1(v_body_1036_, v_x_1045_);
v___x_1052_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1037_, v_positions_1038_, v_metaUses_1039_, v_seen_1040_, v_keep_1041_, v_snd_1042_, v_body_1043_, v___x_1051_, v_fst_1044_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed(lean_object* v_body_1053_, lean_object* v_srcOffset_1054_, lean_object* v_positions_1055_, lean_object* v_metaUses_1056_, lean_object* v_seen_1057_, lean_object* v_keep_1058_, lean_object* v_snd_1059_, lean_object* v_body_1060_, lean_object* v_fst_1061_, lean_object* v_x_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1(v_body_1053_, v_srcOffset_1054_, v_positions_1055_, v_metaUses_1056_, v_seen_1057_, v_keep_1058_, v_snd_1059_, v_body_1060_, v_fst_1061_, v_x_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec_ref(v_x_1062_);
lean_dec_ref(v_body_1053_);
return v_res_1068_;
}
}
static lean_object* _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2(void){
_start:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1070_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__1));
v___x_1071_ = l_Lean_stringToMessageData(v___x_1070_);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(lean_object* v_srcOffset_1072_, lean_object* v_positions_1073_, lean_object* v_metaUses_1074_, lean_object* v_seen_1075_, lean_object* v_keep_1076_, lean_object* v_via_1077_, lean_object* v_e_1078_, lean_object* v_e_u2081_1079_, lean_object* v_p_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1159_; lean_object* v___y_1160_; lean_object* v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1169_; lean_object* v___y_1170_; lean_object* v___y_1171_; uint8_t v___y_1172_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; lean_object* v___y_1177_; lean_object* v___y_1181_; lean_object* v___y_1182_; lean_object* v_n_1183_; lean_object* v_t_1184_; lean_object* v_b_1185_; uint8_t v_bi_1186_; lean_object* v_t_u2081_1187_; lean_object* v_b_u2081_1188_; lean_object* v___y_1189_; lean_object* v___y_1190_; lean_object* v___y_1191_; lean_object* v___y_1192_; lean_object* v_fst_1199_; lean_object* v_snd_1200_; size_t v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(v_e_1078_);
v___x_1305_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_positions_1073_, v___x_1304_);
if (lean_obj_tag(v___x_1305_) == 0)
{
v_fst_1199_ = v_p_1080_;
v_snd_1200_ = v_via_1077_;
goto v___jp_1198_;
}
else
{
lean_object* v_val_1306_; lean_object* v___x_1307_; 
lean_dec(v_p_1080_);
lean_dec(v_via_1077_);
v_val_1306_ = lean_ctor_get(v___x_1305_, 0);
lean_inc(v_val_1306_);
lean_dec_ref_known(v___x_1305_, 1);
v___x_1307_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_metaUses_1074_, v___x_1304_);
v_fst_1199_ = v_val_1306_;
v_snd_1200_ = v___x_1307_;
goto v___jp_1198_;
}
v___jp_1086_:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = lean_box(0);
v___x_1094_ = lean_infer_type(v_e_u2081_1079_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
if (lean_obj_tag(v___x_1094_) == 0)
{
lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1101_; 
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec(v_srcOffset_1072_);
v_isSharedCheck_1101_ = !lean_is_exclusive(v___x_1094_);
if (v_isSharedCheck_1101_ == 0)
{
lean_object* v_unused_1102_; 
v_unused_1102_ = lean_ctor_get(v___x_1094_, 0);
lean_dec(v_unused_1102_);
v___x_1096_ = v___x_1094_;
v_isShared_1097_ = v_isSharedCheck_1101_;
goto v_resetjp_1095_;
}
else
{
lean_dec(v___x_1094_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1101_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1099_; 
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 0, v___x_1093_);
v___x_1099_ = v___x_1096_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___x_1093_);
v___x_1099_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
return v___x_1099_;
}
}
}
else
{
lean_object* v_a_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1114_; 
v_a_1103_ = lean_ctor_get(v___x_1094_, 0);
v_isSharedCheck_1114_ = !lean_is_exclusive(v___x_1094_);
if (v_isSharedCheck_1114_ == 0)
{
v___x_1105_ = v___x_1094_;
v_isShared_1106_ = v_isSharedCheck_1114_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_a_1103_);
lean_dec(v___x_1094_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1114_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
lean_object* v___x_1108_; 
lean_inc(v_a_1103_);
if (v_isShared_1106_ == 0)
{
v___x_1108_ = v___x_1105_;
goto v_reusejp_1107_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v_a_1103_);
v___x_1108_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1107_;
}
v_reusejp_1107_:
{
uint8_t v___x_1109_; 
v___x_1109_ = l_Lean_Exception_isInterrupt(v_a_1103_);
if (v___x_1109_ == 0)
{
uint8_t v___x_1110_; 
lean_inc(v_a_1103_);
v___x_1110_ = l_Lean_Exception_isRuntime(v_a_1103_);
if (v___x_1110_ == 0)
{
lean_object* v___x_1111_; lean_object* v___x_1112_; 
lean_dec_ref(v___x_1108_);
v___x_1111_ = l_Lean_Exception_toMessageData(v_a_1103_);
lean_dec(v_a_1103_);
v___x_1112_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1072_, v___y_1087_, v___y_1088_, v___x_1111_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_);
lean_dec(v___y_1088_);
lean_dec(v_srcOffset_1072_);
return v___x_1112_;
}
else
{
lean_dec(v_a_1103_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec(v_srcOffset_1072_);
return v___x_1108_;
}
}
else
{
lean_dec(v_a_1103_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
lean_dec(v_srcOffset_1072_);
return v___x_1108_;
}
}
}
}
}
v___jp_1115_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1122_ = l_Lean_Expr_getAppFn(v_e_1078_);
lean_dec_ref(v_e_1078_);
lean_inc(v___y_1120_);
lean_inc_ref(v___y_1116_);
lean_inc(v___y_1119_);
lean_inc(v_keep_1076_);
lean_inc(v_seen_1075_);
lean_inc_ref(v_metaUses_1074_);
lean_inc_ref(v_positions_1073_);
lean_inc(v_srcOffset_1072_);
v___x_1123_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v___y_1119_, v___x_1122_, v___y_1116_, v___y_1120_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1123_) == 0)
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
lean_dec_ref_known(v___x_1123_, 1);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = lean_array_get_size(v___y_1118_);
v___x_1126_ = lean_unsigned_to_nat(1u);
v___x_1127_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1124_);
lean_ctor_set(v___x_1127_, 1, v___x_1125_);
lean_ctor_set(v___x_1127_, 2, v___x_1126_);
lean_inc(v___y_1120_);
lean_inc(v___y_1119_);
lean_inc(v_srcOffset_1072_);
v___x_1128_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1118_, v___y_1121_, v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v___y_1119_, v___y_1120_, v___x_1127_, v___y_1117_, v___x_1124_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
lean_dec_ref_known(v___x_1127_, 3);
lean_dec_ref(v___y_1118_);
if (lean_obj_tag(v___x_1128_) == 0)
{
lean_object* v___x_1129_; 
lean_dec_ref_known(v___x_1128_, 1);
lean_inc_ref(v___y_1116_);
v___x_1129_ = lean_infer_type(v___y_1116_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1131_ = lean_array_get_size(v___y_1121_);
v___x_1132_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1132_, 0, v___x_1124_);
lean_ctor_set(v___x_1132_, 1, v___x_1131_);
lean_ctor_set(v___x_1132_, 2, v___x_1126_);
v___x_1133_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_1121_, v___y_1116_, v_srcOffset_1072_, v___y_1119_, v___y_1120_, v___x_1132_, v_a_1130_, v___x_1124_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
lean_dec_ref_known(v___x_1132_, 3);
lean_dec(v___y_1120_);
lean_dec(v_srcOffset_1072_);
lean_dec_ref(v___y_1121_);
if (lean_obj_tag(v___x_1133_) == 0)
{
lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1140_; 
v_isSharedCheck_1140_ = !lean_is_exclusive(v___x_1133_);
if (v_isSharedCheck_1140_ == 0)
{
lean_object* v_unused_1141_; 
v_unused_1141_ = lean_ctor_get(v___x_1133_, 0);
lean_dec(v_unused_1141_);
v___x_1135_ = v___x_1133_;
v_isShared_1136_ = v_isSharedCheck_1140_;
goto v_resetjp_1134_;
}
else
{
lean_dec(v___x_1133_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1140_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1138_; 
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 0, v___y_1117_);
v___x_1138_ = v___x_1135_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___y_1117_);
v___x_1138_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
return v___x_1138_;
}
}
}
else
{
lean_object* v_a_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1149_; 
v_a_1142_ = lean_ctor_get(v___x_1133_, 0);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1133_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1144_ = v___x_1133_;
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_a_1142_);
lean_dec(v___x_1133_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1149_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
lean_object* v___x_1147_; 
if (v_isShared_1145_ == 0)
{
v___x_1147_ = v___x_1144_;
goto v_reusejp_1146_;
}
else
{
lean_object* v_reuseFailAlloc_1148_; 
v_reuseFailAlloc_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1148_, 0, v_a_1142_);
v___x_1147_ = v_reuseFailAlloc_1148_;
goto v_reusejp_1146_;
}
v_reusejp_1146_:
{
return v___x_1147_;
}
}
}
}
else
{
lean_object* v_a_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1157_; 
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1116_);
lean_dec(v_srcOffset_1072_);
v_a_1150_ = lean_ctor_get(v___x_1129_, 0);
v_isSharedCheck_1157_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1152_ = v___x_1129_;
v_isShared_1153_ = v_isSharedCheck_1157_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_a_1150_);
lean_dec(v___x_1129_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1157_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v___x_1155_; 
if (v_isShared_1153_ == 0)
{
v___x_1155_ = v___x_1152_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v_a_1150_);
v___x_1155_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
return v___x_1155_;
}
}
}
}
else
{
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1116_);
lean_dec(v_srcOffset_1072_);
return v___x_1128_;
}
}
else
{
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec_ref(v___y_1116_);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
lean_dec(v_srcOffset_1072_);
return v___x_1123_;
}
}
v___jp_1158_:
{
uint8_t v___x_1164_; 
v___x_1164_ = l_Lean_Expr_isApp(v_e_u2081_1079_);
if (v___x_1164_ == 0)
{
lean_object* v___x_1165_; 
lean_dec_ref(v_e_u2081_1079_);
v___x_1165_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0));
v___y_1116_ = v___y_1159_;
v___y_1117_ = v___y_1160_;
v___y_1118_ = v___y_1163_;
v___y_1119_ = v___y_1161_;
v___y_1120_ = v___y_1162_;
v___y_1121_ = v___x_1165_;
goto v___jp_1115_;
}
else
{
lean_object* v___x_1166_; lean_object* v___x_1167_; 
v___x_1166_ = l_Lean_Expr_getAppNumArgs(v_e_u2081_1079_);
v___x_1167_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1166_, v_e_u2081_1079_);
lean_dec_ref(v_e_u2081_1079_);
lean_dec(v___x_1166_);
v___y_1116_ = v___y_1159_;
v___y_1117_ = v___y_1160_;
v___y_1118_ = v___y_1163_;
v___y_1119_ = v___y_1161_;
v___y_1120_ = v___y_1162_;
v___y_1121_ = v___x_1167_;
goto v___jp_1115_;
}
}
v___jp_1168_:
{
uint8_t v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = 0;
v___x_1179_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__5___redArg(v___y_1173_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___x_1178_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_);
return v___x_1179_;
}
v___jp_1180_:
{
lean_object* v___f_1193_; lean_object* v___x_1194_; 
lean_inc_n(v___y_1182_, 2);
lean_inc_n(v___y_1181_, 2);
lean_inc(v_keep_1076_);
lean_inc(v_seen_1075_);
lean_inc_ref(v_metaUses_1074_);
lean_inc_ref(v_positions_1073_);
lean_inc_n(v_srcOffset_1072_, 2);
v___f_1193_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0___boxed), 15, 9);
lean_closure_set(v___f_1193_, 0, v_b_u2081_1188_);
lean_closure_set(v___f_1193_, 1, v_srcOffset_1072_);
lean_closure_set(v___f_1193_, 2, v_positions_1073_);
lean_closure_set(v___f_1193_, 3, v_metaUses_1074_);
lean_closure_set(v___f_1193_, 4, v_seen_1075_);
lean_closure_set(v___f_1193_, 5, v_keep_1076_);
lean_closure_set(v___f_1193_, 6, v___y_1181_);
lean_closure_set(v___f_1193_, 7, v_b_1185_);
lean_closure_set(v___f_1193_, 8, v___y_1182_);
lean_inc_ref(v_t_u2081_1187_);
v___x_1194_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v___y_1181_, v_t_1184_, v_t_u2081_1187_, v___y_1182_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
if (lean_obj_tag(v___x_1194_) == 0)
{
lean_object* v___x_1195_; 
lean_dec_ref_known(v___x_1194_, 1);
lean_inc_ref(v_t_u2081_1187_);
v___x_1195_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_1072_, v___y_1181_, v___y_1182_, v_t_u2081_1187_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
lean_dec(v___y_1182_);
lean_dec(v_srcOffset_1072_);
if (lean_obj_tag(v___x_1195_) == 0)
{
uint8_t v___x_1196_; lean_object* v___x_1197_; 
lean_dec_ref_known(v___x_1195_, 1);
v___x_1196_ = 0;
v___x_1197_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__0___redArg(v_n_1183_, v_bi_1186_, v_t_u2081_1187_, v___f_1193_, v___x_1196_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_);
return v___x_1197_;
}
else
{
lean_dec_ref(v___f_1193_);
lean_dec_ref(v_t_u2081_1187_);
lean_dec(v_n_1183_);
return v___x_1195_;
}
}
else
{
lean_dec_ref(v___f_1193_);
lean_dec_ref(v_t_u2081_1187_);
lean_dec(v_n_1183_);
lean_dec(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec(v_srcOffset_1072_);
return v___x_1194_;
}
}
v___jp_1198_:
{
lean_object* v___x_1201_; size_t v___x_1202_; uint8_t v___x_1203_; 
v___x_1201_ = lean_st_ref_get(v_seen_1075_);
v___x_1202_ = l___private_Lean_Elab_RawTerm_Subst_0__Lean_Elab_RawTerm_exprPtrImpl(v_e_u2081_1079_);
v___x_1203_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v___x_1201_, v___x_1202_);
lean_dec(v___x_1201_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1204_ = lean_st_ref_take(v_seen_1075_);
v___x_1205_ = lean_box(0);
v___x_1206_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v___x_1204_, v___x_1202_, v___x_1205_);
v___x_1207_ = lean_st_ref_put(v_seen_1075_, v___x_1206_);
v___x_1208_ = lean_st_ref_take(v_keep_1076_);
lean_inc_ref(v_e_u2081_1079_);
v___x_1209_ = lean_array_push(v___x_1208_, v_e_u2081_1079_);
v___x_1210_ = lean_st_ref_put(v_keep_1076_, v___x_1209_);
switch(lean_obj_tag(v_e_1078_))
{
case 5:
{
if (lean_obj_tag(v_e_u2081_1079_) == 5)
{
lean_object* v___x_1211_; uint8_t v___x_1212_; 
v___x_1211_ = l_Lean_Expr_getAppFn(v_e_u2081_1079_);
v___x_1212_ = l_Lean_Expr_isApp(v_e_1078_);
if (v___x_1212_ == 0)
{
lean_object* v___x_1213_; 
v___x_1213_ = ((lean_object*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__0));
v___y_1159_ = v___x_1211_;
v___y_1160_ = v___x_1205_;
v___y_1161_ = v_snd_1200_;
v___y_1162_ = v_fst_1199_;
v___y_1163_ = v___x_1213_;
goto v___jp_1158_;
}
else
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = l_Lean_Expr_getAppNumArgs(v_e_1078_);
v___x_1215_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1214_, v_e_1078_);
lean_dec(v___x_1214_);
v___y_1159_ = v___x_1211_;
v___y_1160_ = v___x_1205_;
v___y_1161_ = v_snd_1200_;
v___y_1162_ = v_fst_1199_;
v___y_1163_ = v___x_1215_;
goto v___jp_1158_;
}
}
else
{
lean_dec_ref_known(v_e_1078_, 2);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
case 6:
{
if (lean_obj_tag(v_e_u2081_1079_) == 6)
{
lean_object* v_binderName_1216_; lean_object* v_binderType_1217_; lean_object* v_body_1218_; uint8_t v_binderInfo_1219_; lean_object* v_binderType_1220_; lean_object* v_body_1221_; 
v_binderName_1216_ = lean_ctor_get(v_e_1078_, 0);
lean_inc(v_binderName_1216_);
v_binderType_1217_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_binderType_1217_);
v_body_1218_ = lean_ctor_get(v_e_1078_, 2);
lean_inc_ref(v_body_1218_);
v_binderInfo_1219_ = lean_ctor_get_uint8(v_e_1078_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1078_, 3);
v_binderType_1220_ = lean_ctor_get(v_e_u2081_1079_, 1);
lean_inc_ref(v_binderType_1220_);
v_body_1221_ = lean_ctor_get(v_e_u2081_1079_, 2);
lean_inc_ref(v_body_1221_);
lean_dec_ref_known(v_e_u2081_1079_, 3);
v___y_1181_ = v_snd_1200_;
v___y_1182_ = v_fst_1199_;
v_n_1183_ = v_binderName_1216_;
v_t_1184_ = v_binderType_1217_;
v_b_1185_ = v_body_1218_;
v_bi_1186_ = v_binderInfo_1219_;
v_t_u2081_1187_ = v_binderType_1220_;
v_b_u2081_1188_ = v_body_1221_;
v___y_1189_ = v_a_1081_;
v___y_1190_ = v_a_1082_;
v___y_1191_ = v_a_1083_;
v___y_1192_ = v_a_1084_;
goto v___jp_1180_;
}
else
{
lean_dec_ref_known(v_e_1078_, 3);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
case 7:
{
if (lean_obj_tag(v_e_u2081_1079_) == 7)
{
lean_object* v_binderName_1222_; lean_object* v_binderType_1223_; lean_object* v_body_1224_; uint8_t v_binderInfo_1225_; lean_object* v_binderType_1226_; lean_object* v_body_1227_; 
v_binderName_1222_ = lean_ctor_get(v_e_1078_, 0);
lean_inc(v_binderName_1222_);
v_binderType_1223_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_binderType_1223_);
v_body_1224_ = lean_ctor_get(v_e_1078_, 2);
lean_inc_ref(v_body_1224_);
v_binderInfo_1225_ = lean_ctor_get_uint8(v_e_1078_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1078_, 3);
v_binderType_1226_ = lean_ctor_get(v_e_u2081_1079_, 1);
lean_inc_ref(v_binderType_1226_);
v_body_1227_ = lean_ctor_get(v_e_u2081_1079_, 2);
lean_inc_ref(v_body_1227_);
lean_dec_ref_known(v_e_u2081_1079_, 3);
v___y_1181_ = v_snd_1200_;
v___y_1182_ = v_fst_1199_;
v_n_1183_ = v_binderName_1222_;
v_t_1184_ = v_binderType_1223_;
v_b_1185_ = v_body_1224_;
v_bi_1186_ = v_binderInfo_1225_;
v_t_u2081_1187_ = v_binderType_1226_;
v_b_u2081_1188_ = v_body_1227_;
v___y_1189_ = v_a_1081_;
v___y_1190_ = v_a_1082_;
v___y_1191_ = v_a_1083_;
v___y_1192_ = v_a_1084_;
goto v___jp_1180_;
}
else
{
lean_dec_ref_known(v_e_1078_, 3);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
case 8:
{
if (lean_obj_tag(v_e_u2081_1079_) == 8)
{
lean_object* v_declName_1228_; lean_object* v_type_1229_; lean_object* v_value_1230_; lean_object* v_body_1231_; uint8_t v_nondep_1232_; lean_object* v_type_1233_; lean_object* v_value_1234_; lean_object* v_body_1235_; lean_object* v___f_1236_; lean_object* v___x_1237_; 
v_declName_1228_ = lean_ctor_get(v_e_1078_, 0);
lean_inc(v_declName_1228_);
v_type_1229_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_type_1229_);
v_value_1230_ = lean_ctor_get(v_e_1078_, 2);
lean_inc_ref(v_value_1230_);
v_body_1231_ = lean_ctor_get(v_e_1078_, 3);
lean_inc_ref(v_body_1231_);
v_nondep_1232_ = lean_ctor_get_uint8(v_e_1078_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1078_, 4);
v_type_1233_ = lean_ctor_get(v_e_u2081_1079_, 1);
lean_inc_ref_n(v_type_1233_, 2);
v_value_1234_ = lean_ctor_get(v_e_u2081_1079_, 2);
lean_inc_ref(v_value_1234_);
v_body_1235_ = lean_ctor_get(v_e_u2081_1079_, 3);
lean_inc_ref(v_body_1235_);
lean_dec_ref_known(v_e_u2081_1079_, 4);
lean_inc_n(v_fst_1199_, 2);
lean_inc_n(v_snd_1200_, 2);
lean_inc_n(v_keep_1076_, 2);
lean_inc_n(v_seen_1075_, 2);
lean_inc_ref_n(v_metaUses_1074_, 2);
lean_inc_ref_n(v_positions_1073_, 2);
lean_inc_n(v_srcOffset_1072_, 2);
v___f_1236_ = lean_alloc_closure((void*)(l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__1___boxed), 15, 9);
lean_closure_set(v___f_1236_, 0, v_body_1235_);
lean_closure_set(v___f_1236_, 1, v_srcOffset_1072_);
lean_closure_set(v___f_1236_, 2, v_positions_1073_);
lean_closure_set(v___f_1236_, 3, v_metaUses_1074_);
lean_closure_set(v___f_1236_, 4, v_seen_1075_);
lean_closure_set(v___f_1236_, 5, v_keep_1076_);
lean_closure_set(v___f_1236_, 6, v_snd_1200_);
lean_closure_set(v___f_1236_, 7, v_body_1231_);
lean_closure_set(v___f_1236_, 8, v_fst_1199_);
v___x_1237_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v_snd_1200_, v_type_1229_, v_type_1233_, v_fst_1199_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1237_) == 0)
{
lean_object* v___x_1238_; 
lean_dec_ref_known(v___x_1237_, 1);
lean_inc(v_fst_1199_);
lean_inc_ref(v_value_1234_);
lean_inc(v_snd_1200_);
lean_inc(v_srcOffset_1072_);
v___x_1238_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v_snd_1200_, v_value_1230_, v_value_1234_, v_fst_1199_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1238_) == 0)
{
lean_object* v___x_1239_; 
lean_dec_ref_known(v___x_1238_, 1);
lean_inc_ref(v_type_1233_);
lean_inc(v_snd_1200_);
v___x_1239_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_isTypeAt(v_srcOffset_1072_, v_snd_1200_, v_fst_1199_, v_type_1233_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1239_) == 0)
{
lean_object* v___x_1240_; 
lean_dec_ref_known(v___x_1239_, 1);
lean_inc_ref(v_value_1234_);
v___x_1240_ = lean_infer_type(v_value_1234_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1240_) == 0)
{
lean_object* v_a_1241_; lean_object* v___x_1242_; 
v_a_1241_ = lean_ctor_get(v___x_1240_, 0);
lean_inc_n(v_a_1241_, 2);
lean_dec_ref_known(v___x_1240_, 1);
lean_inc_ref(v_type_1233_);
v___x_1242_ = l_Lean_Meta_isExprDefEq(v_type_1233_, v_a_1241_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1242_) == 0)
{
lean_object* v_a_1243_; uint8_t v___x_1244_; 
v_a_1243_ = lean_ctor_get(v___x_1242_, 0);
lean_inc(v_a_1243_);
lean_dec_ref_known(v___x_1242_, 1);
v___x_1244_ = lean_unbox(v_a_1243_);
lean_dec(v_a_1243_);
if (v___x_1244_ == 0)
{
lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1245_ = lean_obj_once(&l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2, &l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2_once, _init_l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___closed__2);
lean_inc_ref_n(v_value_1234_, 2);
v___x_1246_ = l_Lean_indentExpr(v_value_1234_);
v___x_1247_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1245_);
lean_ctor_set(v___x_1247_, 1, v___x_1246_);
v___x_1248_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__5);
v___x_1249_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1247_);
lean_ctor_set(v___x_1249_, 1, v___x_1248_);
v___x_1250_ = l_Lean_indentExpr(v_a_1241_);
v___x_1251_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1249_);
lean_ctor_set(v___x_1251_, 1, v___x_1250_);
v___x_1252_ = lean_obj_once(&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7, &l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7_once, _init_l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg___closed__7);
v___x_1253_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1251_);
lean_ctor_set(v___x_1253_, 1, v___x_1252_);
lean_inc_ref_n(v_type_1233_, 2);
v___x_1254_ = l_Lean_indentExpr(v_type_1233_);
v___x_1255_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1255_, 0, v___x_1253_);
lean_ctor_set(v___x_1255_, 1, v___x_1254_);
v___x_1256_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_litHint(v_value_1234_, v_type_1233_);
v___x_1257_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1255_);
lean_ctor_set(v___x_1257_, 1, v___x_1256_);
v___x_1258_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1072_, v_snd_1200_, v_fst_1199_, v___x_1257_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
if (lean_obj_tag(v___x_1258_) == 0)
{
lean_dec_ref_known(v___x_1258_, 1);
v___y_1169_ = v_type_1233_;
v___y_1170_ = v_value_1234_;
v___y_1171_ = v___f_1236_;
v___y_1172_ = v_nondep_1232_;
v___y_1173_ = v_declName_1228_;
v___y_1174_ = v_a_1081_;
v___y_1175_ = v_a_1082_;
v___y_1176_ = v_a_1083_;
v___y_1177_ = v_a_1084_;
goto v___jp_1168_;
}
else
{
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec(v_declName_1228_);
return v___x_1258_;
}
}
else
{
lean_dec(v_a_1241_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
v___y_1169_ = v_type_1233_;
v___y_1170_ = v_value_1234_;
v___y_1171_ = v___f_1236_;
v___y_1172_ = v_nondep_1232_;
v___y_1173_ = v_declName_1228_;
v___y_1174_ = v_a_1081_;
v___y_1175_ = v_a_1082_;
v___y_1176_ = v_a_1083_;
v___y_1177_ = v_a_1084_;
goto v___jp_1168_;
}
}
else
{
lean_object* v_a_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1266_; 
lean_dec(v_a_1241_);
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec(v_declName_1228_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
v_a_1259_ = lean_ctor_get(v___x_1242_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1242_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1261_ = v___x_1242_;
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_a_1259_);
lean_dec(v___x_1242_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1266_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_a_1259_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
}
else
{
lean_object* v_a_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1274_; 
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec(v_declName_1228_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
v_a_1267_ = lean_ctor_get(v___x_1240_, 0);
v_isSharedCheck_1274_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1274_ == 0)
{
v___x_1269_ = v___x_1240_;
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_a_1267_);
lean_dec(v___x_1240_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1274_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1273_; 
v_reuseFailAlloc_1273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1273_, 0, v_a_1267_);
v___x_1272_ = v_reuseFailAlloc_1273_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
return v___x_1272_;
}
}
}
}
else
{
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec(v_declName_1228_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1239_;
}
}
else
{
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec(v_declName_1228_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1238_;
}
}
else
{
lean_dec_ref(v___f_1236_);
lean_dec_ref(v_value_1234_);
lean_dec_ref(v_type_1233_);
lean_dec_ref(v_value_1230_);
lean_dec(v_declName_1228_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
lean_dec(v_srcOffset_1072_);
return v___x_1237_;
}
}
else
{
lean_dec_ref_known(v_e_1078_, 4);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
case 11:
{
if (lean_obj_tag(v_e_u2081_1079_) == 11)
{
lean_object* v_struct_1275_; lean_object* v_struct_1276_; lean_object* v___x_1277_; 
v_struct_1275_ = lean_ctor_get(v_e_1078_, 2);
lean_inc_ref(v_struct_1275_);
lean_dec_ref_known(v_e_1078_, 3);
v_struct_1276_ = lean_ctor_get(v_e_u2081_1079_, 2);
lean_inc(v_fst_1199_);
lean_inc_ref(v_struct_1276_);
lean_inc(v_snd_1200_);
lean_inc(v_srcOffset_1072_);
v___x_1277_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1072_, v_positions_1073_, v_metaUses_1074_, v_seen_1075_, v_keep_1076_, v_snd_1200_, v_struct_1275_, v_struct_1276_, v_fst_1199_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1277_) == 0)
{
lean_object* v___x_1278_; 
lean_dec_ref_known(v___x_1277_, 1);
v___x_1278_ = lean_infer_type(v_e_u2081_1079_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
if (lean_obj_tag(v___x_1278_) == 0)
{
lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1285_; 
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
v_isSharedCheck_1285_ = !lean_is_exclusive(v___x_1278_);
if (v_isSharedCheck_1285_ == 0)
{
lean_object* v_unused_1286_; 
v_unused_1286_ = lean_ctor_get(v___x_1278_, 0);
lean_dec(v_unused_1286_);
v___x_1280_ = v___x_1278_;
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
else
{
lean_dec(v___x_1278_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1285_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v___x_1283_; 
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 0, v___x_1205_);
v___x_1283_ = v___x_1280_;
goto v_reusejp_1282_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1205_);
v___x_1283_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1282_;
}
v_reusejp_1282_:
{
return v___x_1283_;
}
}
}
else
{
lean_object* v_a_1287_; lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1298_; 
v_a_1287_ = lean_ctor_get(v___x_1278_, 0);
v_isSharedCheck_1298_ = !lean_is_exclusive(v___x_1278_);
if (v_isSharedCheck_1298_ == 0)
{
v___x_1289_ = v___x_1278_;
v_isShared_1290_ = v_isSharedCheck_1298_;
goto v_resetjp_1288_;
}
else
{
lean_inc(v_a_1287_);
lean_dec(v___x_1278_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1298_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1292_; 
lean_inc(v_a_1287_);
if (v_isShared_1290_ == 0)
{
v___x_1292_ = v___x_1289_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v_a_1287_);
v___x_1292_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
uint8_t v___x_1293_; 
v___x_1293_ = l_Lean_Exception_isInterrupt(v_a_1287_);
if (v___x_1293_ == 0)
{
uint8_t v___x_1294_; 
lean_inc(v_a_1287_);
v___x_1294_ = l_Lean_Exception_isRuntime(v_a_1287_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
lean_dec_ref(v___x_1292_);
v___x_1295_ = l_Lean_Exception_toMessageData(v_a_1287_);
lean_dec(v_a_1287_);
v___x_1296_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_fail(v_srcOffset_1072_, v_snd_1200_, v_fst_1199_, v___x_1295_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1296_;
}
else
{
lean_dec(v_a_1287_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1292_;
}
}
else
{
lean_dec(v_a_1287_);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1292_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_u2081_1079_, 3);
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec(v_srcOffset_1072_);
return v___x_1277_;
}
}
else
{
lean_dec_ref_known(v_e_1078_, 3);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
case 10:
{
if (lean_obj_tag(v_e_u2081_1079_) == 10)
{
lean_object* v_expr_1299_; lean_object* v_expr_1300_; 
v_expr_1299_ = lean_ctor_get(v_e_1078_, 1);
lean_inc_ref(v_expr_1299_);
lean_dec_ref_known(v_e_1078_, 2);
v_expr_1300_ = lean_ctor_get(v_e_u2081_1079_, 1);
lean_inc_ref(v_expr_1300_);
lean_dec_ref_known(v_e_u2081_1079_, 2);
v_via_1077_ = v_snd_1200_;
v_e_1078_ = v_expr_1299_;
v_e_u2081_1079_ = v_expr_1300_;
v_p_1080_ = v_fst_1199_;
goto _start;
}
else
{
lean_dec_ref_known(v_e_1078_, 2);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
default: 
{
lean_dec_ref(v_e_1078_);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
v___y_1087_ = v_snd_1200_;
v___y_1088_ = v_fst_1199_;
v___y_1089_ = v_a_1081_;
v___y_1090_ = v_a_1082_;
v___y_1091_ = v_a_1083_;
v___y_1092_ = v_a_1084_;
goto v___jp_1086_;
}
}
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
lean_dec(v_snd_1200_);
lean_dec(v_fst_1199_);
lean_dec_ref(v_e_u2081_1079_);
lean_dec_ref(v_e_1078_);
lean_dec(v_keep_1076_);
lean_dec(v_seen_1075_);
lean_dec_ref(v_metaUses_1074_);
lean_dec_ref(v_positions_1073_);
lean_dec(v_srcOffset_1072_);
v___x_1302_ = lean_box(0);
v___x_1303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
return v___x_1303_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___lam__0(lean_object* v_b_u2081_1308_, lean_object* v_srcOffset_1309_, lean_object* v_positions_1310_, lean_object* v_metaUses_1311_, lean_object* v_seen_1312_, lean_object* v_keep_1313_, lean_object* v_snd_1314_, lean_object* v_b_1315_, lean_object* v_fst_1316_, lean_object* v_x_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_expr_instantiate1(v_b_u2081_1308_, v_x_1317_);
v___x_1324_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1309_, v_positions_1310_, v_metaUses_1311_, v_seen_1312_, v_keep_1313_, v_snd_1314_, v_b_1315_, v___x_1323_, v_fst_1316_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg___boxed(lean_object** _args){
lean_object* v___y_1325_ = _args[0];
lean_object* v___y_1326_ = _args[1];
lean_object* v_srcOffset_1327_ = _args[2];
lean_object* v_positions_1328_ = _args[3];
lean_object* v_metaUses_1329_ = _args[4];
lean_object* v_seen_1330_ = _args[5];
lean_object* v_keep_1331_ = _args[6];
lean_object* v_snd_1332_ = _args[7];
lean_object* v_fst_1333_ = _args[8];
lean_object* v_range_1334_ = _args[9];
lean_object* v_b_1335_ = _args[10];
lean_object* v_i_1336_ = _args[11];
lean_object* v___y_1337_ = _args[12];
lean_object* v___y_1338_ = _args[13];
lean_object* v___y_1339_ = _args[14];
lean_object* v___y_1340_ = _args[15];
lean_object* v___y_1341_ = _args[16];
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1325_, v___y_1326_, v_srcOffset_1327_, v_positions_1328_, v_metaUses_1329_, v_seen_1330_, v_keep_1331_, v_snd_1332_, v_fst_1333_, v_range_1334_, v_b_1335_, v_i_1336_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec_ref(v_range_1334_);
lean_dec_ref(v___y_1326_);
lean_dec_ref(v___y_1325_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go___boxed(lean_object* v_srcOffset_1343_, lean_object* v_positions_1344_, lean_object* v_metaUses_1345_, lean_object* v_seen_1346_, lean_object* v_keep_1347_, lean_object* v_via_1348_, lean_object* v_e_1349_, lean_object* v_e_u2081_1350_, lean_object* v_p_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1343_, v_positions_1344_, v_metaUses_1345_, v_seen_1346_, v_keep_1347_, v_via_1348_, v_e_1349_, v_e_u2081_1350_, v_p_1351_, v_a_1352_, v_a_1353_, v_a_1354_, v_a_1355_);
lean_dec(v_a_1355_);
lean_dec_ref(v_a_1354_);
lean_dec(v_a_1353_);
lean_dec_ref(v_a_1352_);
return v_res_1357_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(lean_object* v_00_u03b2_1358_, lean_object* v_m_1359_, size_t v_a_1360_){
_start:
{
uint8_t v___x_1361_; 
v___x_1361_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___redArg(v_m_1359_, v_a_1360_);
return v___x_1361_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1___boxed(lean_object* v_00_u03b2_1362_, lean_object* v_m_1363_, lean_object* v_a_1364_){
_start:
{
size_t v_a_boxed_1365_; uint8_t v_res_1366_; lean_object* v_r_1367_; 
v_a_boxed_1365_ = lean_unbox_usize(v_a_1364_);
lean_dec(v_a_1364_);
v_res_1366_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1(v_00_u03b2_1362_, v_m_1363_, v_a_boxed_1365_);
lean_dec_ref(v_m_1363_);
v_r_1367_ = lean_box(v_res_1366_);
return v_r_1367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(lean_object* v_00_u03b2_1368_, lean_object* v_m_1369_, size_t v_a_1370_, lean_object* v_b_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___redArg(v_m_1369_, v_a_1370_, v_b_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2___boxed(lean_object* v_00_u03b2_1373_, lean_object* v_m_1374_, lean_object* v_a_1375_, lean_object* v_b_1376_){
_start:
{
size_t v_a_boxed_1377_; lean_object* v_res_1378_; 
v_a_boxed_1377_ = lean_unbox_usize(v_a_1375_);
lean_dec(v_a_1375_);
v_res_1378_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2(v_00_u03b2_1373_, v_m_1374_, v_a_boxed_1377_, v_b_1376_);
return v_res_1378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v_srcOffset_1381_, lean_object* v_positions_1382_, lean_object* v_metaUses_1383_, lean_object* v_seen_1384_, lean_object* v_keep_1385_, lean_object* v_snd_1386_, lean_object* v_fst_1387_, lean_object* v_range_1388_, lean_object* v_b_1389_, lean_object* v_i_1390_, lean_object* v_hs_1391_, lean_object* v_hl_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_){
_start:
{
lean_object* v___x_1398_; 
v___x_1398_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___redArg(v___y_1379_, v___y_1380_, v_srcOffset_1381_, v_positions_1382_, v_metaUses_1383_, v_seen_1384_, v_keep_1385_, v_snd_1386_, v_fst_1387_, v_range_1388_, v_b_1389_, v_i_1390_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_);
return v___x_1398_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3___boxed(lean_object** _args){
lean_object* v___y_1399_ = _args[0];
lean_object* v___y_1400_ = _args[1];
lean_object* v_srcOffset_1401_ = _args[2];
lean_object* v_positions_1402_ = _args[3];
lean_object* v_metaUses_1403_ = _args[4];
lean_object* v_seen_1404_ = _args[5];
lean_object* v_keep_1405_ = _args[6];
lean_object* v_snd_1406_ = _args[7];
lean_object* v_fst_1407_ = _args[8];
lean_object* v_range_1408_ = _args[9];
lean_object* v_b_1409_ = _args[10];
lean_object* v_i_1410_ = _args[11];
lean_object* v_hs_1411_ = _args[12];
lean_object* v_hl_1412_ = _args[13];
lean_object* v___y_1413_ = _args[14];
lean_object* v___y_1414_ = _args[15];
lean_object* v___y_1415_ = _args[16];
lean_object* v___y_1416_ = _args[17];
lean_object* v___y_1417_ = _args[18];
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__3(v___y_1399_, v___y_1400_, v_srcOffset_1401_, v_positions_1402_, v_metaUses_1403_, v_seen_1404_, v_keep_1405_, v_snd_1406_, v_fst_1407_, v_range_1408_, v_b_1409_, v_i_1410_, v_hs_1411_, v_hl_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec_ref(v_range_1408_);
lean_dec_ref(v___y_1400_);
lean_dec_ref(v___y_1399_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(lean_object* v___y_1419_, lean_object* v___x_1420_, lean_object* v_srcOffset_1421_, lean_object* v_snd_1422_, lean_object* v_fst_1423_, lean_object* v_range_1424_, lean_object* v_b_1425_, lean_object* v_i_1426_, lean_object* v_hs_1427_, lean_object* v_hl_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___redArg(v___y_1419_, v___x_1420_, v_srcOffset_1421_, v_snd_1422_, v_fst_1423_, v_range_1424_, v_b_1425_, v_i_1426_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4___boxed(lean_object* v___y_1435_, lean_object* v___x_1436_, lean_object* v_srcOffset_1437_, lean_object* v_snd_1438_, lean_object* v_fst_1439_, lean_object* v_range_1440_, lean_object* v_b_1441_, lean_object* v_i_1442_, lean_object* v_hs_1443_, lean_object* v_hl_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__4(v___y_1435_, v___x_1436_, v_srcOffset_1437_, v_snd_1438_, v_fst_1439_, v_range_1440_, v_b_1441_, v_i_1442_, v_hs_1443_, v_hl_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec_ref(v_range_1440_);
lean_dec(v_fst_1439_);
lean_dec(v_srcOffset_1437_);
lean_dec_ref(v___y_1435_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6(lean_object* v_00_u03b2_1451_, lean_object* v_m_1452_, size_t v_a_1453_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___redArg(v_m_1452_, v_a_1453_);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6___boxed(lean_object* v_00_u03b2_1455_, lean_object* v_m_1456_, lean_object* v_a_1457_){
_start:
{
size_t v_a_boxed_1458_; lean_object* v_res_1459_; 
v_a_boxed_1458_ = lean_unbox_usize(v_a_1457_);
lean_dec(v_a_1457_);
v_res_1459_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6(v_00_u03b2_1455_, v_m_1456_, v_a_boxed_1458_);
lean_dec_ref(v_m_1456_);
return v_res_1459_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1(lean_object* v_00_u03b2_1460_, size_t v_a_1461_, lean_object* v_x_1462_){
_start:
{
uint8_t v___x_1463_; 
v___x_1463_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___redArg(v_a_1461_, v_x_1462_);
return v___x_1463_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1464_, lean_object* v_a_1465_, lean_object* v_x_1466_){
_start:
{
size_t v_a_boxed_1467_; uint8_t v_res_1468_; lean_object* v_r_1469_; 
v_a_boxed_1467_ = lean_unbox_usize(v_a_1465_);
lean_dec(v_a_1465_);
v_res_1468_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__1_spec__1(v_00_u03b2_1464_, v_a_boxed_1467_, v_x_1466_);
lean_dec(v_x_1466_);
v_r_1469_ = lean_box(v_res_1468_);
return v_r_1469_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3(lean_object* v_00_u03b2_1470_, lean_object* v_data_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3___redArg(v_data_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8(lean_object* v_00_u03b2_1473_, size_t v_a_1474_, lean_object* v_x_1475_){
_start:
{
lean_object* v___x_1476_; 
v___x_1476_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___redArg(v_a_1474_, v_x_1475_);
return v___x_1476_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8___boxed(lean_object* v_00_u03b2_1477_, lean_object* v_a_1478_, lean_object* v_x_1479_){
_start:
{
size_t v_a_boxed_1480_; lean_object* v_res_1481_; 
v_a_boxed_1480_ = lean_unbox_usize(v_a_1478_);
lean_dec(v_a_1478_);
v_res_1481_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__6_spec__8(v_00_u03b2_1477_, v_a_boxed_1480_, v_x_1479_);
lean_dec(v_x_1479_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_1482_, lean_object* v_i_1483_, lean_object* v_source_1484_, lean_object* v_target_1485_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5___redArg(v_i_1483_, v_source_1484_, v_target_1485_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1487_, lean_object* v_x_1488_, lean_object* v_x_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go_spec__2_spec__3_spec__5_spec__9___redArg(v_x_1488_, v_x_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0(lean_object* v___x_1491_, lean_object* v___x_1492_, lean_object* v_srcOffset_1493_, lean_object* v_positions_1494_, lean_object* v_metaUses_1495_, lean_object* v_e_1496_, lean_object* v_dflt_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1503_ = lean_st_mk_ref(v___x_1491_);
v___x_1504_ = lean_mk_empty_array_with_capacity(v___x_1492_);
v___x_1505_ = lean_st_mk_ref(v___x_1504_);
v___x_1506_ = lean_box(0);
lean_inc_ref(v_e_1496_);
v___x_1507_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_locateError_go(v_srcOffset_1493_, v_positions_1494_, v_metaUses_1495_, v___x_1503_, v___x_1505_, v___x_1506_, v_e_1496_, v_e_1496_, v_dflt_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___lam__0___boxed(lean_object* v___x_1508_, lean_object* v___x_1509_, lean_object* v_srcOffset_1510_, lean_object* v_positions_1511_, lean_object* v_metaUses_1512_, lean_object* v_e_1513_, lean_object* v_dflt_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
v_res_1520_ = l_Lean_Elab_RawTerm_locateError___lam__0(v___x_1508_, v___x_1509_, v_srcOffset_1510_, v_positions_1511_, v_metaUses_1512_, v_e_1513_, v_dflt_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec(v___x_1509_);
return v_res_1520_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_locateError___closed__0(void){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1521_ = lean_box(0);
v___x_1522_ = lean_unsigned_to_nat(16u);
v___x_1523_ = lean_mk_array(v___x_1522_, v___x_1521_);
return v___x_1523_;
}
}
static lean_object* _init_l_Lean_Elab_RawTerm_locateError___closed__1(void){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1524_ = lean_obj_once(&l_Lean_Elab_RawTerm_locateError___closed__0, &l_Lean_Elab_RawTerm_locateError___closed__0_once, _init_l_Lean_Elab_RawTerm_locateError___closed__0);
v___x_1525_ = lean_unsigned_to_nat(0u);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
lean_ctor_set(v___x_1526_, 1, v___x_1524_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError(lean_object* v_srcOffset_1527_, lean_object* v_positions_1528_, lean_object* v_metaUses_1529_, lean_object* v_e_1530_, lean_object* v_dflt_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_){
_start:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___f_1539_; lean_object* v___x_1540_; 
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = lean_obj_once(&l_Lean_Elab_RawTerm_locateError___closed__1, &l_Lean_Elab_RawTerm_locateError___closed__1_once, _init_l_Lean_Elab_RawTerm_locateError___closed__1);
v___f_1539_ = lean_alloc_closure((void*)(l_Lean_Elab_RawTerm_locateError___lam__0___boxed), 12, 7);
lean_closure_set(v___f_1539_, 0, v___x_1538_);
lean_closure_set(v___f_1539_, 1, v___x_1537_);
lean_closure_set(v___f_1539_, 2, v_srcOffset_1527_);
lean_closure_set(v___f_1539_, 3, v_positions_1528_);
lean_closure_set(v___f_1539_, 4, v_metaUses_1529_);
lean_closure_set(v___f_1539_, 5, v_e_1530_);
lean_closure_set(v___f_1539_, 6, v_dflt_1531_);
v___x_1540_ = l___private_Lean_Elab_RawTerm_Check_0__Lean_Elab_RawTerm_withCheckSettings___redArg(v___f_1539_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_);
return v___x_1540_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_RawTerm_locateError___boxed(lean_object* v_srcOffset_1541_, lean_object* v_positions_1542_, lean_object* v_metaUses_1543_, lean_object* v_e_1544_, lean_object* v_dflt_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_){
_start:
{
lean_object* v_res_1551_; 
v_res_1551_ = l_Lean_Elab_RawTerm_locateError(v_srcOffset_1541_, v_positions_1542_, v_metaUses_1543_, v_e_1544_, v_dflt_1545_, v_a_1546_, v_a_1547_, v_a_1548_, v_a_1549_);
lean_dec(v_a_1549_);
lean_dec_ref(v_a_1548_);
lean_dec(v_a_1547_);
lean_dec_ref(v_a_1546_);
return v_res_1551_;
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
