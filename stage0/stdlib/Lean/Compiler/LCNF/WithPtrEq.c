// Lean compiler output
// Module: Lean.Compiler.LCNF.WithPtrEq
// Imports: public import Lean.Meta.Basic import Lean.Meta.InferType import Lean.Meta.WHNF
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
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "withPtrEq"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(93, 231, 189, 13, 165, 136, 244, 219)}};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failed to compile definition, `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "` cannot be used at type"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__6_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nbecause "};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__9_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__11_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__13 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__13_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__15 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__15_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 275, .m_capacity = 275, .m_length = 274, .m_data = "` is implemented by a pointer equality check, which is only correct if pointer-equal values are equal. This is not the case for values that contain types or type formers, since these are erased at runtime, or functions, since closures can capture erased values. Therefore, `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__18 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__18_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 178, .m_capacity = 178, .m_length = 177, .m_data = "` can only be used at types for which the compiler can check that their values do not contain types, type formers or functions; in particular, it cannot be used polymorphically."};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__22 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__22_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "In `unsafe` code, `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__26 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__26_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "withPtrEqUnsafe"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__28 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__28_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__28_value),LEAN_SCALAR_PTR_LITERAL(192, 117, 75, 220, 77, 248, 41, 200)}};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__29 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__29_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` can be used instead."};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__32 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__32_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__36 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__36_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " (in "};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__38 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__38_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " of constructor `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__40 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__40_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`)"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__42 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__42_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "it contains values of type"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__44 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__44_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "\nwhich"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__46 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__46_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "values of this type"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__48 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__48_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "cannot be checked since the type does not reduce to an inductive type or a quotient"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "cannot be checked since `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "` is a type variable"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4;
static const lean_array_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "cannot be checked since the constructor `"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "` is not accessible"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "are erased at runtime"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "are functions"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "field `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "field #"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkWithPtrEqType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; uint8_t v_tag_18_; 
v___x_7_ = lean_st_ref_get(v___y_5_);
v_env_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_env_8_);
lean_dec(v___x_7_);
v___x_9_ = 0;
v_env_10_ = l_Lean_Environment_setRecordingDeps(v_env_8_, v___x_9_);
v___x_11_ = lean_st_ref_get(v___y_3_);
v_toCold_12_ = lean_ctor_get(v___y_4_, 0);
v_mctx_13_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_mctx_13_);
lean_dec(v___x_11_);
v_lctx_14_ = lean_ctor_get(v___y_2_, 2);
v_options_15_ = lean_ctor_get(v_toCold_12_, 2);
lean_inc_ref(v_options_15_);
lean_inc_ref(v_lctx_14_);
v___x_16_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_16_, 0, v_env_10_);
lean_ctor_set(v___x_16_, 1, v_mctx_13_);
lean_ctor_set(v___x_16_, 2, v_lctx_14_);
lean_ctor_set(v___x_16_, 3, v_options_15_);
v___x_17_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v_tag_18_ = 0;
struct lean_results_1 _res = {v___x_17_, v_tag_18_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___y_33_; uint8_t v___y_34_; lean_object* v___x_35_; uint8_t v_tag_36_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v___y_33_ = _res.v0;
v___y_34_ = _res.v1;
}
lean_inc(v_ref_32_);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_ref_32_);
lean_ctor_set(v___x_35_, 1, v___y_33_);
v_tag_36_ = 1;
struct lean_results_1 _res = {v___x_35_, v_tag_36_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg___boxed(lean_object* v_msg_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v_msg_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
return v_res_43_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2(void){
_start:
{
uint8_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = 0;
v___x_48_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__1));
v___x_49_ = l_Lean_MessageData_ofConstName(v___x_48_, v___x_47_);
return v___x_49_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__3));
v___x_52_ = l_Lean_stringToMessageData(v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_54_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4);
v___x_55_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_55_, 0, v___x_54_);
lean_ctor_set(v___x_55_, 1, v___x_53_);
return v___x_55_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__6));
v___x_58_ = l_Lean_stringToMessageData(v___x_57_);
return v___x_58_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7);
v___x_60_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5);
v___x_61_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_59_);
return v___x_61_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__9));
v___x_64_ = l_Lean_stringToMessageData(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__11));
v___x_67_ = l_Lean_stringToMessageData(v___x_66_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__13));
v___x_70_ = l_Lean_stringToMessageData(v___x_69_);
return v___x_70_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__15));
v___x_73_ = l_Lean_stringToMessageData(v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_75_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16);
v___x_76_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___x_74_);
return v___x_76_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__18));
v___x_79_ = l_Lean_stringToMessageData(v___x_78_);
return v___x_79_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19);
v___x_81_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17);
v___x_82_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v___x_80_);
return v___x_82_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_83_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_84_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20);
v___x_85_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v___x_83_);
return v___x_85_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__22));
v___x_88_ = l_Lean_stringToMessageData(v___x_87_);
return v___x_88_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23);
v___x_90_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21);
v___x_91_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v___x_89_);
return v___x_91_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25(void){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; 
v___x_92_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24);
v___x_93_ = l_Lean_MessageData_note(v___x_92_);
return v___x_93_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__26));
v___x_96_ = l_Lean_stringToMessageData(v___x_95_);
return v___x_96_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30(void){
_start:
{
uint8_t v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_100_ = 0;
v___x_101_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__29));
v___x_102_ = l_Lean_MessageData_ofConstName(v___x_101_, v___x_100_);
return v___x_102_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_103_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30);
v___x_104_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27);
v___x_105_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v___x_103_);
return v___x_105_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__32));
v___x_108_ = l_Lean_stringToMessageData(v___x_107_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33);
v___x_110_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31);
v___x_111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v___x_109_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35(void){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_112_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34);
v___x_113_ = l_Lean_MessageData_hint_x27(v___x_112_);
return v___x_113_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__36));
v___x_116_ = l_Lean_stringToMessageData(v___x_115_);
return v___x_116_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__38));
v___x_119_ = l_Lean_stringToMessageData(v___x_118_);
return v___x_119_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__40));
v___x_122_ = l_Lean_stringToMessageData(v___x_121_);
return v___x_122_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__42));
v___x_125_ = l_Lean_stringToMessageData(v___x_124_);
return v___x_125_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__44));
v___x_128_ = l_Lean_stringToMessageData(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__46));
v___x_131_ = l_Lean_stringToMessageData(v___x_130_);
return v___x_131_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__48));
v___x_134_ = l_Lean_stringToMessageData(v___x_133_);
return v___x_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(lean_object* v_type_135_, lean_object* v_reason_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_rootType_144_; lean_object* v_field_x3f_145_; lean_object* v___y_147_; lean_object* v___y_148_; lean_object* v___y_168_; 
v_rootType_144_ = lean_ctor_get(v_a_137_, 0);
v_field_x3f_145_ = lean_ctor_get(v_a_137_, 1);
if (!lean_is_scalar(v_field_x3f_145_))
{
goto v___jp_182_;
}
else
{
uint8_t v___x_188_; 
v___x_188_ = lean_expr_eqv(v_type_135_, v_rootType_144_);
if (v___x_188_ == 0)
{
goto v___jp_182_;
}
else
{
lean_object* v___x_189_; 
lean_dec_ref(v_type_135_);
v___x_189_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49);
v___y_168_ = v___x_189_;
goto v___jp_167_;
}
}
v___jp_146_:
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_149_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8);
lean_inc_ref(v_rootType_144_);
v___x_150_ = l_Lean_indentExpr(v_rootType_144_);
v___x_151_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_151_, 0, v___x_149_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v___x_152_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10);
v___x_153_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_151_);
lean_ctor_set(v___x_153_, 1, v___x_152_);
v___x_154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_153_);
lean_ctor_set(v___x_154_, 1, v___y_147_);
v___x_155_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12);
v___x_156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_154_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
v___x_157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
lean_ctor_set(v___x_157_, 1, v_reason_136_);
v___x_158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v___y_148_);
v___x_159_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14);
v___x_160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_158_);
lean_ctor_set(v___x_160_, 1, v___x_159_);
v___x_161_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25);
v___x_162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35);
v___x_164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v___x_164_, v_a_139_, v_a_140_, v_a_141_, v_a_142_);
}
v___jp_167_:
{
if (!lean_is_scalar(v_field_x3f_145_))
{
lean_object* v_val_170_; lean_object* v_fst_171_; lean_object* v_snd_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_val_170_ = lean_ctor_get(v_field_x3f_145_, 0);
v_fst_171_ = lean_ctor_get(v_val_170_, 0);
v_snd_172_ = lean_ctor_get(v_val_170_, 1);
v___x_173_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39);
lean_inc(v_snd_172_);
v___x_174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v_snd_172_);
v___x_175_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41);
v___x_176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_174_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
v___x_177_ = 0;
lean_inc(v_fst_171_);
v___x_178_ = l_Lean_MessageData_ofConstName(v_fst_171_, v___x_177_);
v___x_179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_176_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
v___x_180_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43);
v___x_181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_179_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
v___y_147_ = v___y_168_;
v___y_148_ = v___x_181_;
goto v___jp_146_;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37);
v___y_147_ = v___y_168_;
v___y_148_ = v___x_169_;
goto v___jp_146_;
}
}
v___jp_182_:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_183_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45);
v___x_184_ = l_Lean_indentExpr(v_type_135_);
v___x_185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_183_);
lean_ctor_set(v___x_185_, 1, v___x_184_);
v___x_186_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47);
v___x_187_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_187_, 0, v___x_185_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
v___y_168_ = v___x_187_;
goto v___jp_167_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___boxed(lean_object* v_type_190_, lean_object* v_reason_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_190_, v_reason_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(lean_object* v_00_u03b1_200_, lean_object* v_type_201_, lean_object* v_reason_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
return l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_201_, v_reason_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___boxed(lean_object* v_00_u03b1_212_, lean_object* v_type_213_, lean_object* v_reason_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(v_00_u03b1_212_, v_type_213_, v_reason_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
lean_dec(v_a_216_);
lean_dec_ref(v_a_215_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(lean_object* v_00_u03b1_223_, lean_object* v_msg_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v_msg_224_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___boxed(lean_object* v_00_u03b1_234_, lean_object* v_msg_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(v_00_u03b1_234_, v_msg_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
return v_res_243_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1(void){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; 
v___x_245_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0));
v___x_246_ = l_Lean_stringToMessageData(v___x_245_);
return v___x_246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(lean_object* v_type_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1);
return l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_247_, v___x_255_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___boxed(lean_object* v_type_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_258_, v_a_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
lean_dec(v_a_260_);
lean_dec_ref(v_a_259_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(lean_object* v_k_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v_b_270_, lean_object* v_c_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v___x_277_; 
lean_inc(v___y_275_);
lean_inc_ref(v___y_274_);
lean_inc(v___y_273_);
lean_inc_ref(v___y_272_);
lean_inc(v___y_269_);
lean_inc_ref(v___y_268_);
v___x_277_ = lean_apply_9(v_k_267_, v_b_270_, v_c_271_, v___y_268_, v___y_269_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_277_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_277_);
lean_dec_ref(v___x_277_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed(lean_object* v_k_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v_b_281_, lean_object* v_c_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(v_k_278_, v___y_279_, v___y_280_, v_b_281_, v_c_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(lean_object* v_type_289_, lean_object* v_maxFVars_x3f_290_, lean_object* v_k_291_, uint8_t v_cleanupAnnotations_292_, uint8_t v_whnfType_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_){
_start:
{
lean_object* v___f_301_; lean_object* v___y_302_; uint8_t v___y_303_; 
lean_inc(v___y_295_);
lean_inc_ref(v___y_294_);
v___f_301_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_301_, 0, v_k_291_);
lean_closure_set(v___f_301_, 1, v___y_294_);
lean_closure_set(v___f_301_, 2, v___y_295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_289_, v_maxFVars_x3f_290_, v___f_301_, v_cleanupAnnotations_292_, v_whnfType_293_, v___y_296_, v___y_297_, v___y_298_, v___y_299_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
struct lean_results_1 _res = {v___y_302_, v___y_303_};
return _res;
}
else
{
uint8_t v_tag_304_; 
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_302_, v_tag_304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___boxed(lean_object* v_type_305_, lean_object* v_maxFVars_x3f_306_, lean_object* v_k_307_, lean_object* v_cleanupAnnotations_308_, lean_object* v_whnfType_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_317_; uint8_t v_whnfType_boxed_318_; lean_object* v_res_319_; 
v_cleanupAnnotations_boxed_317_ = lean_unbox(v_cleanupAnnotations_308_);
v_whnfType_boxed_318_ = lean_unbox(v_whnfType_309_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v_type_305_, v_maxFVars_x3f_306_, v_k_307_, v_cleanupAnnotations_boxed_317_, v_whnfType_boxed_318_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
v_res_319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_319_, 0, _res.v0);
}
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
return v_res_319_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(lean_object* v_00_u03b1_320_, lean_object* v_type_321_, lean_object* v_maxFVars_x3f_322_, lean_object* v_k_323_, uint8_t v_cleanupAnnotations_324_, uint8_t v_whnfType_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v_type_321_, v_maxFVars_x3f_322_, v_k_323_, v_cleanupAnnotations_324_, v_whnfType_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___boxed(lean_object* v_00_u03b1_335_, lean_object* v_type_336_, lean_object* v_maxFVars_x3f_337_, lean_object* v_k_338_, lean_object* v_cleanupAnnotations_339_, lean_object* v_whnfType_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_348_; uint8_t v_whnfType_boxed_349_; lean_object* v_res_350_; 
v_cleanupAnnotations_boxed_348_ = lean_unbox(v_cleanupAnnotations_339_);
v_whnfType_boxed_349_ = lean_unbox(v_whnfType_340_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(v_00_u03b1_335_, v_type_336_, v_maxFVars_x3f_337_, v_k_338_, v_cleanupAnnotations_boxed_348_, v_whnfType_boxed_349_, v___y_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_, v___y_346_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
lean_dec_ref(v___y_343_);
lean_dec(v___y_342_);
lean_dec_ref(v___y_341_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(lean_object* v_x_351_, lean_object* v_x_352_){
_start:
{
if (!lean_is_scalar(v_x_352_))
{
lean_object* v_key_353_; lean_object* v_value_354_; lean_object* v_tail_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_378_; 
v_key_353_ = lean_ctor_get(v_x_352_, 0);
v_value_354_ = lean_ctor_get(v_x_352_, 1);
v_tail_355_ = lean_ctor_get(v_x_352_, 2);
v_isSharedCheck_378_ = !lean_is_exclusive(v_x_352_);
if (v_isSharedCheck_378_ == 0)
{
v___x_357_ = v_x_352_;
v_isShared_358_ = v_isSharedCheck_378_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_tail_355_);
lean_inc(v_value_354_);
lean_inc(v_key_353_);
lean_dec(v_x_352_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_378_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_359_; uint64_t v___x_360_; uint64_t v___x_361_; uint64_t v___x_362_; uint64_t v_fold_363_; uint64_t v___x_364_; uint64_t v___x_365_; uint64_t v___x_366_; size_t v___x_367_; size_t v___x_368_; size_t v___x_369_; size_t v___x_370_; size_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_374_; 
v___x_359_ = lean_array_get_size(v_x_351_);
v___x_360_ = l_Lean_Expr_hash(v_key_353_);
v___x_361_ = 32ULL;
v___x_362_ = lean_uint64_shift_right(v___x_360_, v___x_361_);
v_fold_363_ = lean_uint64_xor(v___x_360_, v___x_362_);
v___x_364_ = 16ULL;
v___x_365_ = lean_uint64_shift_right(v_fold_363_, v___x_364_);
v___x_366_ = lean_uint64_xor(v_fold_363_, v___x_365_);
v___x_367_ = lean_uint64_to_usize(v___x_366_);
v___x_368_ = lean_usize_of_nat(v___x_359_);
v___x_369_ = ((size_t)1ULL);
v___x_370_ = lean_usize_sub(v___x_368_, v___x_369_);
v___x_371_ = lean_usize_land(v___x_367_, v___x_370_);
v___x_372_ = lean_array_uget_borrowed(v_x_351_, v___x_371_);
lean_inc(v___x_372_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 2, v___x_372_);
v___x_374_ = v___x_357_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_key_353_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v_value_354_);
lean_ctor_set(v_reuseFailAlloc_377_, 2, v___x_372_);
v___x_374_ = v_reuseFailAlloc_377_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; 
v___x_375_ = lean_array_uset(v_x_351_, v___x_371_, v___x_374_);
v_x_351_ = v___x_375_;
v_x_352_ = v_tail_355_;
goto _start;
}
}
}
else
{
return v_x_351_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(lean_object* v_i_379_, lean_object* v_source_380_, lean_object* v_target_381_){
_start:
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = lean_array_get_size(v_source_380_);
v___x_383_ = lean_nat_dec_lt(v_i_379_, v___x_382_);
if (v___x_383_ == 0)
{
lean_dec_ref(v_source_380_);
lean_dec(v_i_379_);
return v_target_381_;
}
else
{
lean_object* v_xs_384_; lean_object* v_es_385_; lean_object* v___x_386_; lean_object* v_source_387_; lean_object* v_target_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_xs_384_ = lean_ensure_exclusive_array(v_source_380_);
v_es_385_ = lean_array_fget_borrowed(v_xs_384_, v_i_379_);
v___x_386_ = lean_box(0);
v_source_387_ = lean_array_fset_exclusive_no_dec(v_xs_384_, v_i_379_, v___x_386_);
v_target_388_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(v_target_381_, v_es_385_);
v___x_389_ = lean_unsigned_to_nat(1u);
v___x_390_ = lean_nat_add(v_i_379_, v___x_389_);
lean_dec(v_i_379_);
v_i_379_ = v___x_390_;
v_source_380_ = v_source_387_;
v_target_381_ = v_target_388_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(lean_object* v_data_392_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v_nbuckets_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_393_ = lean_array_get_size(v_data_392_);
v___x_394_ = lean_unsigned_to_nat(2u);
v_nbuckets_395_ = lean_nat_mul(v___x_393_, v___x_394_);
v___x_396_ = lean_unsigned_to_nat(0u);
v___x_397_ = lean_box(0);
v___x_398_ = lean_mk_array(v_nbuckets_395_, v___x_397_);
v___x_399_ = lean_array_propagate_mark(v_data_392_, v___x_398_);
v___x_400_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(v___x_396_, v_data_392_, v___x_399_);
return v___x_400_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(lean_object* v_a_401_, lean_object* v_x_402_){
_start:
{
if (!lean_is_scalar(v_x_402_))
{
lean_object* v_key_404_; lean_object* v_tail_405_; uint8_t v___x_406_; 
v_key_404_ = lean_ctor_get(v_x_402_, 0);
v_tail_405_ = lean_ctor_get(v_x_402_, 2);
v___x_406_ = lean_expr_eqv(v_key_404_, v_a_401_);
if (v___x_406_ == 0)
{
v_x_402_ = v_tail_405_;
goto _start;
}
else
{
return v___x_406_;
}
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg___boxed(lean_object* v_a_408_, lean_object* v_x_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_408_, v_x_409_);
lean_dec(v_x_409_);
lean_dec_ref(v_a_408_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(lean_object* v_m_412_, lean_object* v_a_413_, lean_object* v_b_414_){
_start:
{
lean_object* v_size_415_; lean_object* v_buckets_416_; lean_object* v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v_fold_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; size_t v___x_425_; size_t v___x_426_; size_t v___x_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v_bkt_430_; uint8_t v___x_431_; 
v_size_415_ = lean_ctor_get(v_m_412_, 0);
v_buckets_416_ = lean_ctor_get(v_m_412_, 1);
v___x_417_ = lean_array_get_size(v_buckets_416_);
v___x_418_ = l_Lean_Expr_hash(v_a_413_);
v___x_419_ = 32ULL;
v___x_420_ = lean_uint64_shift_right(v___x_418_, v___x_419_);
v_fold_421_ = lean_uint64_xor(v___x_418_, v___x_420_);
v___x_422_ = 16ULL;
v___x_423_ = lean_uint64_shift_right(v_fold_421_, v___x_422_);
v___x_424_ = lean_uint64_xor(v_fold_421_, v___x_423_);
v___x_425_ = lean_uint64_to_usize(v___x_424_);
v___x_426_ = lean_usize_of_nat(v___x_417_);
v___x_427_ = ((size_t)1ULL);
v___x_428_ = lean_usize_sub(v___x_426_, v___x_427_);
v___x_429_ = lean_usize_land(v___x_425_, v___x_428_);
v_bkt_430_ = lean_array_uget_borrowed(v_buckets_416_, v___x_429_);
v___x_431_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_413_, v_bkt_430_);
if (v___x_431_ == 0)
{
lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_452_; 
lean_inc_ref(v_buckets_416_);
lean_inc(v_size_415_);
v_isSharedCheck_452_ = !lean_is_exclusive(v_m_412_);
if (v_isSharedCheck_452_ == 0)
{
lean_object* v_unused_453_; lean_object* v_unused_454_; 
v_unused_453_ = lean_ctor_get(v_m_412_, 1);
lean_dec(v_unused_453_);
v_unused_454_ = lean_ctor_get(v_m_412_, 0);
lean_dec(v_unused_454_);
v___x_433_ = v_m_412_;
v_isShared_434_ = v_isSharedCheck_452_;
goto v_resetjp_432_;
}
else
{
lean_dec(v_m_412_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_452_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v_size_x27_436_; lean_object* v___x_437_; lean_object* v_buckets_x27_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v___x_444_; 
v___x_435_ = lean_unsigned_to_nat(1u);
v_size_x27_436_ = lean_nat_add(v_size_415_, v___x_435_);
lean_dec(v_size_415_);
lean_inc(v_bkt_430_);
v___x_437_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_437_, 0, v_a_413_);
lean_ctor_set(v___x_437_, 1, v_b_414_);
lean_ctor_set(v___x_437_, 2, v_bkt_430_);
v_buckets_x27_438_ = lean_array_uset(v_buckets_416_, v___x_429_, v___x_437_);
v___x_439_ = lean_unsigned_to_nat(4u);
v___x_440_ = lean_nat_mul(v_size_x27_436_, v___x_439_);
v___x_441_ = lean_unsigned_to_nat(3u);
v___x_442_ = lean_nat_div(v___x_440_, v___x_441_);
lean_dec(v___x_440_);
v___x_443_ = lean_array_get_size(v_buckets_x27_438_);
v___x_444_ = lean_nat_dec_le(v___x_442_, v___x_443_);
lean_dec(v___x_442_);
if (v___x_444_ == 0)
{
lean_object* v_val_445_; lean_object* v___x_447_; 
v_val_445_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(v_buckets_x27_438_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_val_445_);
lean_ctor_set(v___x_433_, 0, v_size_x27_436_);
v___x_447_ = v___x_433_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_448_; 
v_reuseFailAlloc_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_448_, 0, v_size_x27_436_);
lean_ctor_set(v_reuseFailAlloc_448_, 1, v_val_445_);
v___x_447_ = v_reuseFailAlloc_448_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
return v___x_447_;
}
}
else
{
lean_object* v___x_450_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_buckets_x27_438_);
lean_ctor_set(v___x_433_, 0, v_size_x27_436_);
v___x_450_ = v___x_433_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_size_x27_436_);
lean_ctor_set(v_reuseFailAlloc_451_, 1, v_buckets_x27_438_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
else
{
lean_dec(v_b_414_);
lean_dec_ref(v_a_413_);
return v_m_412_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(lean_object* v_a_455_, lean_object* v_b_456_){
_start:
{
lean_object* v_array_457_; lean_object* v_start_458_; lean_object* v_stop_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_472_; 
v_array_457_ = lean_ctor_get(v_a_455_, 0);
v_start_458_ = lean_ctor_get(v_a_455_, 1);
v_stop_459_ = lean_ctor_get(v_a_455_, 2);
v_isSharedCheck_472_ = !lean_is_exclusive(v_a_455_);
if (v_isSharedCheck_472_ == 0)
{
v___x_461_ = v_a_455_;
v_isShared_462_ = v_isSharedCheck_472_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_stop_459_);
lean_inc(v_start_458_);
lean_inc(v_array_457_);
lean_dec(v_a_455_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_472_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
uint8_t v___x_463_; 
v___x_463_ = lean_nat_dec_lt(v_start_458_, v_stop_459_);
if (v___x_463_ == 0)
{
lean_del_object(v___x_461_);
lean_dec(v_stop_459_);
lean_dec(v_start_458_);
lean_dec_ref(v_array_457_);
return v_b_456_;
}
else
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_467_; 
v___x_464_ = lean_unsigned_to_nat(1u);
v___x_465_ = lean_nat_add(v_start_458_, v___x_464_);
lean_inc_ref(v_array_457_);
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v___x_465_);
v___x_467_ = v___x_461_;
goto v_reusejp_466_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_array_457_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v___x_465_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v_stop_459_);
v___x_467_ = v_reuseFailAlloc_471_;
goto v_reusejp_466_;
}
v_reusejp_466_:
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_array_fget(v_array_457_, v_start_458_);
lean_dec(v_start_458_);
lean_dec_ref(v_array_457_);
v___x_469_ = lean_array_push(v_b_456_, v___x_468_);
v_a_455_ = v___x_467_;
v_b_456_ = v___x_469_;
goto _start;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(lean_object* v_m_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_buckets_475_; lean_object* v___x_476_; uint64_t v___x_477_; uint64_t v___x_478_; uint64_t v___x_479_; uint64_t v_fold_480_; uint64_t v___x_481_; uint64_t v___x_482_; uint64_t v___x_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; size_t v___x_487_; size_t v___x_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v_buckets_475_ = lean_ctor_get(v_m_473_, 1);
v___x_476_ = lean_array_get_size(v_buckets_475_);
v___x_477_ = l_Lean_Expr_hash(v_a_474_);
v___x_478_ = 32ULL;
v___x_479_ = lean_uint64_shift_right(v___x_477_, v___x_478_);
v_fold_480_ = lean_uint64_xor(v___x_477_, v___x_479_);
v___x_481_ = 16ULL;
v___x_482_ = lean_uint64_shift_right(v_fold_480_, v___x_481_);
v___x_483_ = lean_uint64_xor(v_fold_480_, v___x_482_);
v___x_484_ = lean_uint64_to_usize(v___x_483_);
v___x_485_ = lean_usize_of_nat(v___x_476_);
v___x_486_ = ((size_t)1ULL);
v___x_487_ = lean_usize_sub(v___x_485_, v___x_486_);
v___x_488_ = lean_usize_land(v___x_484_, v___x_487_);
v___x_489_ = lean_array_uget_borrowed(v_buckets_475_, v___x_488_);
v___x_490_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_474_, v___x_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg___boxed(lean_object* v_m_491_, lean_object* v_a_492_){
_start:
{
uint8_t v_res_493_; lean_object* v_r_494_; 
v_res_493_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v_m_491_, v_a_492_);
lean_dec_ref(v_a_492_);
lean_dec_ref(v_m_491_);
v_r_494_ = lean_box(v_res_493_);
return v_r_494_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(lean_object* v_type_495_, lean_object* v_k_496_, uint8_t v_cleanupAnnotations_497_, uint8_t v_whnfType_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_){
_start:
{
lean_object* v___f_506_; lean_object* v___y_507_; uint8_t v___y_508_; 
lean_inc(v___y_500_);
lean_inc_ref(v___y_499_);
v___f_506_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_506_, 0, v_k_496_);
lean_closure_set(v___f_506_, 1, v___y_499_);
lean_closure_set(v___f_506_, 2, v___y_500_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_495_, v___f_506_, v_cleanupAnnotations_497_, v_whnfType_498_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v___y_507_ = _res.v0;
v___y_508_ = _res.v1;
}
if (v___y_508_ == 0)
{
struct lean_results_1 _res = {v___y_507_, v___y_508_};
return _res;
}
else
{
uint8_t v_tag_509_; 
v_tag_509_ = 1;
struct lean_results_1 _res = {v___y_507_, v_tag_509_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg___boxed(lean_object* v_type_510_, lean_object* v_k_511_, lean_object* v_cleanupAnnotations_512_, lean_object* v_whnfType_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_521_; uint8_t v_whnfType_boxed_522_; lean_object* v_res_523_; 
v_cleanupAnnotations_boxed_521_ = lean_unbox(v_cleanupAnnotations_512_);
v_whnfType_boxed_522_ = lean_unbox(v_whnfType_513_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_type_510_, v_k_511_, v_cleanupAnnotations_boxed_521_, v_whnfType_boxed_522_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
lean_dec(v___y_517_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec_ref(v___y_514_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(lean_object* v_x_524_, lean_object* v_codomain_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_){
_start:
{
uint8_t v___x_533_; uint8_t v_tag_534_; lean_object* v___x_535_; 
v___x_533_ = l_Lean_Expr_isSort(v_codomain_525_);
v_tag_534_ = 0;
v___x_535_ = lean_box(v___x_533_);
struct lean_results_1 _res = {v___x_535_, v_tag_534_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0___boxed(lean_object* v_x_536_, lean_object* v_codomain_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(v_x_536_, v_codomain_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec_ref(v_codomain_537_);
lean_dec_ref(v_x_536_);
return v_res_545_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = l_Lean_maxRecDepthErrorMessage;
v___x_552_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
return v___x_552_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3);
v___x_554_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_553_);
return v___x_554_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_555_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4);
v___x_556_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2));
v___x_557_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_557_, 0, v___x_556_);
lean_ctor_set(v___x_557_, 1, v___x_555_);
return v___x_557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(lean_object* v_ref_558_){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v_tag_562_; 
v___x_560_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5);
v___x_561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_561_, 0, v_ref_558_);
lean_ctor_set(v___x_561_, 1, v___x_560_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___x_561_, v_tag_562_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___boxed(lean_object* v_ref_563_, lean_object* v___y_564_){
_start:
{
lean_object* v_res_565_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_563_);
v_res_565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_565_, 0, _res.v0);
}
return v_res_565_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1));
v___x_569_ = l_Lean_stringToMessageData(v___x_568_);
return v___x_569_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4(void){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3));
v___x_572_ = l_Lean_stringToMessageData(v___x_571_);
return v___x_572_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__0));
v___x_577_ = l_Lean_stringToMessageData(v___x_576_);
return v___x_577_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; 
v___x_579_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__2));
v___x_580_ = l_Lean_stringToMessageData(v___x_579_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0___boxed(lean_object* v_head_581_, lean_object* v___x_582_, lean_object* v_fields_583_, lean_object* v_x_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
lean_object* v_res_592_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(v_head_581_, v___x_582_, v_fields_583_, v_x_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v_res_592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_592_, 0, _res.v0);
}
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec_ref(v_x_584_);
lean_dec_ref(v_fields_583_);
return v_res_592_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(uint8_t v___x_593_, lean_object* v_type_594_, lean_object* v_us_595_, lean_object* v_params_596_, lean_object* v_as_x27_597_, lean_object* v_b_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
if (!lean_is_scalar(v_as_x27_597_))
{
lean_object* v_head_607_; lean_object* v_tail_608_; lean_object* v___x_609_; lean_object* v___y_611_; lean_object* v___y_612_; lean_object* v___y_613_; lean_object* v___y_614_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___f_624_; lean_object* v___x_625_; lean_object* v_env_626_; lean_object* v___x_627_; 
v_head_607_ = lean_ctor_get(v_as_x27_597_, 0);
v_tail_608_ = lean_ctor_get(v_as_x27_597_, 1);
v___x_609_ = lean_box(0);
lean_inc(v_head_607_);
v___f_624_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0___boxed), 11, 2);
lean_closure_set(v___f_624_, 0, v_head_607_);
lean_closure_set(v___f_624_, 1, v___x_609_);
v___x_625_ = lean_st_ref_get(v___y_604_);
v_env_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_env_626_);
lean_dec(v___x_625_);
v___x_627_ = l_Lean_Environment_find_x3f(v_env_626_, v_head_607_, v___x_593_);
lean_dec_ref(v_env_626_);
if (lean_obj_tag(v___x_627_) == 1)
{
lean_object* v_val_628_; lean_object* v___x_630_; uint8_t v_isShared_631_; uint8_t v_isSharedCheck_648_; 
v_val_628_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_648_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_648_ == 0)
{
v___x_630_ = v___x_627_;
v_isShared_631_ = v_isSharedCheck_648_;
goto v_resetjp_629_;
}
else
{
lean_inc(v_val_628_);
lean_dec(v___x_627_);
v___x_630_ = lean_box(0);
v_isShared_631_ = v_isSharedCheck_648_;
goto v_resetjp_629_;
}
v_resetjp_629_:
{
if (lean_obj_tag(v_val_628_) == 6)
{
lean_object* v_val_632_; lean_object* v_toConstantVal_633_; lean_object* v_numFields_634_; lean_object* v_levelParams_635_; lean_object* v_type_636_; lean_object* v___x_637_; lean_object* v___y_638_; uint8_t v___y_639_; 
v_val_632_ = lean_ctor_get(v_val_628_, 0);
lean_inc_ref(v_val_632_);
lean_dec_ref_known(v_val_628_, 1);
v_toConstantVal_633_ = lean_ctor_get(v_val_632_, 0);
lean_inc_ref(v_toConstantVal_633_);
v_numFields_634_ = lean_ctor_get(v_val_632_, 4);
lean_inc(v_numFields_634_);
lean_dec_ref(v_val_632_);
v_levelParams_635_ = lean_ctor_get(v_toConstantVal_633_, 1);
lean_inc(v_levelParams_635_);
v_type_636_ = lean_ctor_get(v_toConstantVal_633_, 2);
lean_inc_ref(v_type_636_);
lean_dec_ref(v_toConstantVal_633_);
v___x_637_ = l_Lean_Expr_instantiateLevelParams(v_type_636_, v_levelParams_635_, v_us_595_);
lean_dec(v_levelParams_635_);
lean_dec_ref(v_type_636_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v___x_637_, v_params_596_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
if (v___y_639_ == 0)
{
lean_object* v___x_641_; 
if (v_isShared_631_ == 0)
{
lean_ctor_set(v___x_630_, 0, v_numFields_634_);
v___x_641_ = v___x_630_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_numFields_634_);
v___x_641_ = v_reuseFailAlloc_646_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___y_642_; uint8_t v___y_643_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v___y_638_, v___x_641_, v___f_624_, v___x_593_, v___x_593_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
if (v___y_643_ == 0)
{
lean_dec(v___y_642_);
v_as_x27_597_ = v_tail_608_;
v_b_598_ = v___x_609_;
goto _start;
}
else
{
lean_dec_ref(v_type_594_);
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
}
}
else
{
uint8_t v_tag_647_; 
lean_dec(v_numFields_634_);
lean_del_object(v___x_630_);
lean_dec_ref(v___f_624_);
lean_dec_ref(v_type_594_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_638_, v_tag_647_};
return _res;
}
}
else
{
lean_del_object(v___x_630_);
lean_dec(v_val_628_);
lean_dec_ref(v___f_624_);
v___y_611_ = v___y_599_;
v___y_612_ = v___y_600_;
v___y_613_ = v___y_601_;
v___y_614_ = v___y_602_;
v___y_615_ = v___y_603_;
v___y_616_ = v___y_604_;
goto v___jp_610_;
}
}
}
else
{
lean_dec(v___x_627_);
lean_dec_ref(v___f_624_);
v___y_611_ = v___y_599_;
v___y_612_ = v___y_600_;
v___y_613_ = v___y_601_;
v___y_614_ = v___y_602_;
v___y_615_ = v___y_603_;
v___y_616_ = v___y_604_;
goto v___jp_610_;
}
v___jp_610_:
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_617_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1);
lean_inc(v_head_607_);
v___x_618_ = l_Lean_MessageData_ofConstName(v_head_607_, v___x_593_);
v___x_619_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_617_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
v___x_620_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3);
v___x_621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_619_);
lean_ctor_set(v___x_621_, 1, v___x_620_);
return l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_594_, v___x_621_, v___y_611_, v___y_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
}
}
else
{
uint8_t v_tag_606_; 
lean_dec_ref(v_type_594_);
v_tag_606_ = 0;
struct lean_results_1 _res = {v_b_598_, v_tag_606_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(lean_object* v_type_649_, lean_object* v_val_650_, lean_object* v_us_651_, lean_object* v_args_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_){
_start:
{
lean_object* v_toConstantVal_660_; lean_object* v_numParams_661_; lean_object* v_numIndices_662_; lean_object* v_ctors_663_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v___y_670_; lean_object* v___x_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_toConstantVal_660_ = lean_ctor_get(v_val_650_, 0);
lean_inc_ref(v_toConstantVal_660_);
v_numParams_661_ = lean_ctor_get(v_val_650_, 1);
lean_inc(v_numParams_661_);
v_numIndices_662_ = lean_ctor_get(v_val_650_, 2);
lean_inc(v_numIndices_662_);
v_ctors_663_ = lean_ctor_get(v_val_650_, 4);
lean_inc(v_ctors_663_);
lean_dec_ref(v_val_650_);
v___x_689_ = lean_array_get_size(v_args_652_);
v___x_690_ = lean_nat_add(v_numParams_661_, v_numIndices_662_);
lean_dec(v_numIndices_662_);
v___x_691_ = lean_nat_dec_eq(v___x_689_, v___x_690_);
lean_dec(v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___y_692_; uint8_t v___y_693_; 
lean_inc_ref(v_type_649_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_649_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_dec(v___y_692_);
v___y_665_ = v_a_653_;
v___y_666_ = v_a_654_;
v___y_667_ = v_a_655_;
v___y_668_ = v_a_656_;
v___y_669_ = v_a_657_;
v___y_670_ = v_a_658_;
goto v___jp_664_;
}
else
{
lean_dec(v_ctors_663_);
lean_dec(v_numParams_661_);
lean_dec_ref(v_toConstantVal_660_);
lean_dec_ref(v_args_652_);
lean_dec(v_us_651_);
lean_dec_ref(v_type_649_);
struct lean_results_1 _res = {v___y_692_, v___y_693_};
return _res;
}
}
else
{
v___y_665_ = v_a_653_;
v___y_666_ = v_a_654_;
v___y_667_ = v_a_655_;
v___y_668_ = v_a_656_;
v___y_669_ = v_a_657_;
v___y_670_ = v_a_658_;
goto v___jp_664_;
}
v___jp_664_:
{
lean_object* v_name_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v_params_675_; lean_object* v___x_676_; lean_object* v_key_677_; lean_object* v___x_678_; uint8_t v___x_679_; 
v_name_671_ = lean_ctor_get(v_toConstantVal_660_, 0);
lean_inc(v_name_671_);
lean_dec_ref(v_toConstantVal_660_);
v___x_672_ = lean_unsigned_to_nat(0u);
v___x_673_ = l_Array_toSubarray___redArg(v_args_652_, v___x_672_, v_numParams_661_);
v___x_674_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0));
v_params_675_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(v___x_673_, v___x_674_);
lean_inc(v_us_651_);
v___x_676_ = l_Lean_Expr_const___override(v_name_671_, v_us_651_);
v_key_677_ = l_Lean_mkAppN(v___x_676_, v_params_675_);
v___x_678_ = lean_st_ref_get(v___y_666_);
v___x_679_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v___x_678_, v_key_677_);
lean_dec(v___x_678_);
if (v___x_679_ == 0)
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___y_684_; uint8_t v___y_685_; 
v___x_680_ = lean_st_ref_take(v___y_666_);
v___x_681_ = lean_box(0);
v___x_682_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(v___x_680_, v_key_677_, v___x_681_);
v___x_683_ = lean_st_ref_put(v___y_666_, v___x_682_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_679_, v_type_649_, v_us_651_, v_params_675_, v_ctors_663_, v___x_681_, v___y_665_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
lean_dec(v_ctors_663_);
lean_dec_ref(v_params_675_);
lean_dec(v_us_651_);
if (v___y_685_ == 0)
{
uint8_t v_tag_686_; 
lean_dec(v___y_684_);
v_tag_686_ = 0;
struct lean_results_1 _res = {v___x_681_, v_tag_686_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_684_, v___y_685_};
return _res;
}
}
else
{
lean_object* v___x_687_; uint8_t v_tag_688_; 
lean_dec_ref(v_key_677_);
lean_dec_ref(v_params_675_);
lean_dec(v_ctors_663_);
lean_dec(v_us_651_);
lean_dec_ref(v_type_649_);
v___x_687_ = lean_box(0);
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8(void){
_start:
{
lean_object* v___x_698_; lean_object* v___x_699_; 
v___x_698_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7));
v___x_699_ = l_Lean_stringToMessageData(v___x_698_);
return v___x_699_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10(void){
_start:
{
lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_701_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9));
v___x_702_ = l_Lean_stringToMessageData(v___x_701_);
return v___x_702_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(lean_object* v_type_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v_toCold_711_; lean_object* v_currRecDepth_712_; lean_object* v_ref_713_; uint16_t v_optionFlags_714_; uint8_t v_suppressElabErrors_715_; uint8_t v_checkDeprecated_716_; uint8_t v_isRecordingDeps_717_; lean_object* v_maxRecDepth_718_; lean_object* v___f_719_; lean_object* v___x_720_; lean_object* v___y_722_; uint8_t v___y_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___x_797_; uint8_t v___x_798_; 
v_toCold_711_ = lean_ctor_get(v_a_708_, 0);
lean_inc_ref(v_toCold_711_);
v_currRecDepth_712_ = lean_ctor_get(v_a_708_, 1);
lean_inc(v_currRecDepth_712_);
v_ref_713_ = lean_ctor_get(v_a_708_, 2);
lean_inc(v_ref_713_);
v_optionFlags_714_ = lean_ctor_get_uint16(v_a_708_, sizeof(void*)*3);
v_suppressElabErrors_715_ = lean_ctor_get_uint8(v_a_708_, sizeof(void*)*3 + 2);
v_checkDeprecated_716_ = lean_ctor_get_uint8(v_a_708_, sizeof(void*)*3 + 3);
v_isRecordingDeps_717_ = lean_ctor_get_uint8(v_a_708_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_708_);
v_maxRecDepth_718_ = lean_ctor_get(v_toCold_711_, 3);
v___f_719_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0));
v___x_720_ = l_Lean_instInhabitedExpr;
v___x_797_ = lean_unsigned_to_nat(0u);
v___x_798_ = lean_nat_dec_eq(v_maxRecDepth_718_, v___x_797_);
if (v___x_798_ == 0)
{
uint8_t v___x_799_; 
v___x_799_ = lean_nat_dec_eq(v_currRecDepth_712_, v_maxRecDepth_718_);
if (v___x_799_ == 0)
{
goto v___jp_761_;
}
else
{
lean_dec(v_currRecDepth_712_);
lean_dec_ref(v_toCold_711_);
lean_dec_ref(v_type_703_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_713_);
}
}
else
{
goto v___jp_761_;
}
v___jp_721_:
{
switch(lean_ptr_tag(v___y_724_))
{
case 1:
{
lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
lean_dec_ref(v___y_725_);
v___x_726_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2);
v___x_727_ = l_Lean_MessageData_ofExpr(v___y_724_);
v___x_728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v___x_729_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4);
v___x_730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_703_, v___x_730_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_731_, v___y_732_};
return _res;
}
case 4:
{
lean_object* v_declName_733_; lean_object* v_us_734_; lean_object* v___x_735_; lean_object* v_env_736_; lean_object* v___x_737_; 
v_declName_733_ = lean_ctor_get(v___y_724_, 0);
lean_inc(v_declName_733_);
v_us_734_ = lean_ctor_get(v___y_724_, 1);
lean_inc(v_us_734_);
lean_dec_ref_known(v___y_724_, 2);
v___x_735_ = lean_st_ref_get(v_a_709_);
v_env_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc_ref(v_env_736_);
lean_dec(v___x_735_);
v___x_737_ = l_Lean_Environment_find_x3f(v_env_736_, v_declName_733_, v___y_723_);
lean_dec_ref(v_env_736_);
if (lean_obj_tag(v___x_737_) == 1)
{
lean_object* v_val_738_; 
v_val_738_ = lean_ctor_get(v___x_737_, 0);
lean_inc(v_val_738_);
lean_dec_ref_known(v___x_737_, 1);
switch(lean_obj_tag(v_val_738_))
{
case 5:
{
lean_object* v_val_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
lean_dec(v_declName_733_);
v_val_739_ = lean_ctor_get(v_val_738_, 0);
lean_inc_ref(v_val_739_);
lean_dec_ref_known(v_val_738_, 1);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(v_type_703_, v_val_739_, v_us_734_, v___y_725_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
case 4:
{
lean_object* v___x_742_; uint8_t v___x_743_; 
lean_dec_ref_known(v_val_738_, 1);
lean_dec(v_us_734_);
v___x_742_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6));
v___x_743_ = lean_name_eq(v_declName_733_, v___x_742_);
lean_dec(v_declName_733_);
if (v___x_743_ == 0)
{
lean_object* v___y_744_; uint8_t v___y_745_; 
lean_dec_ref(v___y_725_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_744_ = _res.v0;
v___y_745_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_744_, v___y_745_};
return _res;
}
else
{
lean_object* v___x_746_; lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_746_ = lean_array_get_size(v___y_725_);
v___x_747_ = lean_unsigned_to_nat(2u);
v___x_748_ = lean_nat_dec_eq(v___x_746_, v___x_747_);
if (v___x_748_ == 0)
{
lean_object* v___y_749_; uint8_t v___y_750_; 
lean_dec_ref(v___y_725_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_749_, v___y_750_};
return _res;
}
else
{
lean_object* v___x_751_; lean_object* v___x_752_; 
lean_dec_ref(v_type_703_);
v___x_751_ = lean_unsigned_to_nat(0u);
v___x_752_ = lean_array_get(v___x_720_, v___y_725_, v___x_751_);
lean_dec_ref(v___y_725_);
v_type_703_ = v___x_752_;
v_a_708_ = v___y_722_;
goto _start;
}
}
}
default: 
{
lean_object* v___y_755_; uint8_t v___y_756_; 
lean_dec(v_val_738_);
lean_dec(v_us_734_);
lean_dec(v_declName_733_);
lean_dec_ref(v___y_725_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_755_ = _res.v0;
v___y_756_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_755_, v___y_756_};
return _res;
}
}
}
else
{
lean_object* v___y_757_; uint8_t v___y_758_; 
lean_dec(v___x_737_);
lean_dec(v_us_734_);
lean_dec(v_declName_733_);
lean_dec_ref(v___y_725_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_757_, v___y_758_};
return _res;
}
}
default: 
{
lean_object* v___y_759_; uint8_t v___y_760_; 
lean_dec_ref(v___y_725_);
lean_dec_ref(v___y_724_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___y_722_, v_a_709_);
v___y_759_ = _res.v0;
v___y_760_ = _res.v1;
}
lean_dec_ref(v___y_722_);
struct lean_results_1 _res = {v___y_759_, v___y_760_};
return _res;
}
}
}
v___jp_761_:
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_762_ = lean_unsigned_to_nat(1u);
v___x_763_ = lean_nat_add(v_currRecDepth_712_, v___x_762_);
lean_dec(v_currRecDepth_712_);
v___x_764_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_764_, 0, v_toCold_711_);
lean_ctor_set(v___x_764_, 1, v___x_763_);
lean_ctor_set(v___x_764_, 2, v_ref_713_);
lean_ctor_set_uint16(v___x_764_, sizeof(void*)*3, v_optionFlags_714_);
lean_ctor_set_uint8(v___x_764_, sizeof(void*)*3 + 2, v_suppressElabErrors_715_);
lean_ctor_set_uint8(v___x_764_, sizeof(void*)*3 + 3, v_checkDeprecated_716_);
lean_ctor_set_uint8(v___x_764_, sizeof(void*)*3 + 4, v_isRecordingDeps_717_);
lean_inc_ref(v_type_703_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_703_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
if (v___y_766_ == 0)
{
uint8_t v___x_767_; 
v___x_767_ = lean_unbox(v___y_765_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; lean_object* v___x_769_; 
v___x_768_ = 1;
lean_inc_ref(v_type_703_);
v___x_769_ = lean_whnf(v_type_703_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
if (lean_ptr_tag(v___x_769_) == 0)
{
lean_object* v_a_770_; 
v_a_770_ = lean_ctor_get(v___x_769_, 0);
lean_inc(v_a_770_);
lean_dec_ref_known(v___x_769_, 1);
switch(lean_obj_tag(v_a_770_))
{
case 3:
{
lean_object* v___x_771_; lean_object* v___y_772_; uint8_t v___y_773_; 
lean_dec_ref_known(v_a_770_, 1);
lean_dec(v___y_765_);
v___x_771_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_703_, v___x_771_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
lean_dec_ref_known(v___x_764_, 3);
struct lean_results_1 _res = {v___y_772_, v___y_773_};
return _res;
}
case 7:
{
uint8_t v___x_774_; lean_object* v___y_775_; uint8_t v___y_776_; 
v___x_774_ = lean_unbox(v___y_765_);
lean_dec(v___y_765_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_a_770_, v___f_719_, v___x_774_, v___x_768_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
if (v___y_776_ == 0)
{
uint8_t v___x_777_; 
v___x_777_ = lean_unbox(v___y_775_);
lean_dec(v___y_775_);
if (v___x_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___y_779_; uint8_t v___y_780_; 
v___x_778_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_703_, v___x_778_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
lean_dec_ref_known(v___x_764_, 3);
struct lean_results_1 _res = {v___y_779_, v___y_780_};
return _res;
}
else
{
lean_object* v___x_781_; lean_object* v___y_782_; uint8_t v___y_783_; 
v___x_781_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_703_, v___x_781_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v___x_764_, v_a_709_);
v___y_782_ = _res.v0;
v___y_783_ = _res.v1;
}
lean_dec_ref_known(v___x_764_, 3);
struct lean_results_1 _res = {v___y_782_, v___y_783_};
return _res;
}
}
else
{
uint8_t v_tag_784_; 
lean_dec_ref_known(v___x_764_, 3);
lean_dec_ref(v_type_703_);
v_tag_784_ = 1;
struct lean_results_1 _res = {v___y_775_, v_tag_784_};
return _res;
}
}
default: 
{
lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_785_ = l_Lean_Expr_getAppFn(v_a_770_);
v___x_786_ = l_Lean_Expr_isApp(v_a_770_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; uint8_t v___x_788_; 
lean_dec(v_a_770_);
v___x_787_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0));
v___x_788_ = lean_unbox(v___y_765_);
lean_dec(v___y_765_);
v___y_722_ = v___x_764_;
v___y_723_ = v___x_788_;
v___y_724_ = v___x_785_;
v___y_725_ = v___x_787_;
goto v___jp_721_;
}
else
{
lean_object* v___x_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v___x_789_ = l_Lean_Expr_getAppNumArgs(v_a_770_);
v___x_790_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_789_, v_a_770_);
lean_dec(v_a_770_);
lean_dec(v___x_789_);
v___x_791_ = lean_unbox(v___y_765_);
lean_dec(v___y_765_);
v___y_722_ = v___x_764_;
v___y_723_ = v___x_791_;
v___y_724_ = v___x_785_;
v___y_725_ = v___x_790_;
goto v___jp_721_;
}
}
}
}
else
{
lean_object* v_a_792_; uint8_t v_tag_793_; 
lean_dec(v___y_765_);
lean_dec_ref_known(v___x_764_, 3);
lean_dec_ref(v_type_703_);
v_a_792_ = lean_ctor_get(v___x_769_, 0);
lean_inc(v_a_792_);
lean_dec_ref_known(v___x_769_, 1);
v_tag_793_ = 1;
struct lean_results_1 _res = {v_a_792_, v_tag_793_};
return _res;
}
}
else
{
lean_object* v___x_794_; uint8_t v_tag_795_; 
lean_dec(v___y_765_);
lean_dec_ref_known(v___x_764_, 3);
lean_dec_ref(v_type_703_);
v___x_794_ = lean_box(0);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
}
else
{
uint8_t v_tag_796_; 
lean_dec_ref_known(v___x_764_, 3);
lean_dec_ref(v_type_703_);
v_tag_796_ = 1;
struct lean_results_1 _res = {v___y_765_, v_tag_796_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0));
v___x_804_ = l_Lean_stringToMessageData(v___x_803_);
return v___x_804_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3(void){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2));
v___x_807_ = l_Lean_stringToMessageData(v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(lean_object* v_a_808_, lean_object* v_as_809_, size_t v_sz_810_, size_t v_i_811_, lean_object* v_b_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
uint8_t v___x_820_; 
v___x_820_ = lean_usize_dec_lt(v_i_811_, v_sz_810_);
if (v___x_820_ == 0)
{
uint8_t v_tag_821_; 
lean_dec(v_a_808_);
v_tag_821_ = 0;
struct lean_results_1 _res = {v_b_812_, v_tag_821_};
return _res;
}
else
{
lean_object* v_start_822_; lean_object* v_stop_823_; lean_object* v_step_824_; uint8_t v___x_825_; 
v_start_822_ = lean_ctor_get(v_b_812_, 0);
v_stop_823_ = lean_ctor_get(v_b_812_, 1);
v_step_824_ = lean_ctor_get(v_b_812_, 2);
v___x_825_ = lean_nat_dec_lt(v_start_822_, v_stop_823_);
if (v___x_825_ == 0)
{
uint8_t v_tag_826_; 
lean_dec(v_a_808_);
v_tag_826_ = 0;
struct lean_results_1 _res = {v_b_812_, v_tag_826_};
return _res;
}
else
{
lean_object* v___x_828_; uint8_t v_isShared_829_; uint8_t v_isSharedCheck_867_; 
lean_inc(v_step_824_);
lean_inc(v_stop_823_);
lean_inc(v_start_822_);
v_isSharedCheck_867_ = !lean_is_exclusive(v_b_812_);
if (v_isSharedCheck_867_ == 0)
{
lean_object* v_unused_868_; lean_object* v_unused_869_; lean_object* v_unused_870_; 
v_unused_868_ = lean_ctor_get(v_b_812_, 2);
lean_dec(v_unused_868_);
v_unused_869_ = lean_ctor_get(v_b_812_, 1);
lean_dec(v_unused_869_);
v_unused_870_ = lean_ctor_get(v_b_812_, 0);
lean_dec(v_unused_870_);
v___x_828_ = v_b_812_;
v_isShared_829_ = v_isSharedCheck_867_;
goto v_resetjp_827_;
}
else
{
lean_dec(v_b_812_);
v___x_828_ = lean_box(0);
v_isShared_829_ = v_isSharedCheck_867_;
goto v_resetjp_827_;
}
v_resetjp_827_:
{
lean_object* v_a_830_; lean_object* v___x_831_; lean_object* v___x_833_; 
v_a_830_ = lean_array_uget_borrowed(v_as_809_, v_i_811_);
v___x_831_ = lean_nat_add(v_start_822_, v_step_824_);
if (v_isShared_829_ == 0)
{
lean_ctor_set(v___x_828_, 0, v___x_831_);
v___x_833_ = v___x_828_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v___x_831_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_stop_823_);
lean_ctor_set(v_reuseFailAlloc_866_, 2, v_step_824_);
v___x_833_ = v_reuseFailAlloc_866_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
lean_object* v___x_834_; lean_object* v___y_835_; uint8_t v___y_836_; 
v___x_834_ = l_Lean_Expr_fvarId_x21(v_a_830_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_834_, v___y_815_, v___y_817_, v___y_818_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
lean_object* v___y_838_; uint8_t v___x_854_; 
v___x_854_ = l_Lean_Name_hasMacroScopes(v___y_835_);
if (v___x_854_ == 0)
{
lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; 
lean_dec(v_start_822_);
v___x_855_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1);
v___x_856_ = l_Lean_MessageData_ofName(v___y_835_);
v___x_857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_855_);
lean_ctor_set(v___x_857_, 1, v___x_856_);
v___x_858_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16);
v___x_859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_859_, 0, v___x_857_);
lean_ctor_set(v___x_859_, 1, v___x_858_);
v___y_838_ = v___x_859_;
goto v___jp_837_;
}
else
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
lean_dec(v___y_835_);
v___x_860_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3);
v___x_861_ = l_Nat_reprFast(v_start_822_);
lean_dec(v_start_822_);
v___x_862_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
v___x_863_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_863_, 0, v___x_862_);
v___x_864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_860_);
lean_ctor_set(v___x_864_, 1, v___x_863_);
v___y_838_ = v___x_864_;
goto v___jp_837_;
}
v___jp_837_:
{
lean_object* v_rootType_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
v_rootType_839_ = lean_ctor_get(v___y_813_, 0);
lean_inc(v_a_808_);
v___x_840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_840_, 0, v_a_808_);
lean_ctor_set(v___x_840_, 1, v___y_838_);
v___x_841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
lean_inc_ref(v_rootType_839_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v_rootType_839_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
lean_inc(v_a_830_);
v___x_843_ = lean_infer_type(v_a_830_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
if (lean_ptr_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___y_845_; uint8_t v___y_846_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_844_);
lean_dec_ref_known(v___x_843_, 1);
lean_inc_ref(v___y_817_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_a_844_, v___x_842_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
lean_dec_ref_known(v___x_842_, 2);
if (v___y_846_ == 0)
{
size_t v___x_847_; size_t v___x_848_; 
lean_dec(v___y_845_);
v___x_847_ = ((size_t)1ULL);
v___x_848_ = lean_usize_add(v_i_811_, v___x_847_);
v_i_811_ = v___x_848_;
v_b_812_ = v___x_833_;
goto _start;
}
else
{
uint8_t v_tag_851_; 
lean_dec_ref(v___x_833_);
lean_dec(v_a_808_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_845_, v_tag_851_};
return _res;
}
}
else
{
lean_object* v_a_852_; uint8_t v_tag_853_; 
lean_dec_ref_known(v___x_842_, 2);
lean_dec_ref(v___x_833_);
lean_dec(v_a_808_);
v_a_852_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_852_);
lean_dec_ref_known(v___x_843_, 1);
v_tag_853_ = 1;
struct lean_results_1 _res = {v_a_852_, v_tag_853_};
return _res;
}
}
}
else
{
uint8_t v_tag_865_; 
lean_dec_ref(v___x_833_);
lean_dec(v_start_822_);
lean_dec(v_a_808_);
v_tag_865_ = 1;
struct lean_results_1 _res = {v___y_835_, v_tag_865_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(lean_object* v_head_871_, lean_object* v___x_872_, lean_object* v_fields_873_, lean_object* v_x_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; size_t v_sz_886_; size_t v___x_887_; lean_object* v___y_888_; uint8_t v___y_889_; 
v___x_882_ = lean_unsigned_to_nat(1u);
v___x_883_ = lean_array_get_size(v_fields_873_);
v___x_884_ = lean_nat_add(v___x_883_, v___x_882_);
v___x_885_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_885_, 0, v___x_882_);
lean_ctor_set(v___x_885_, 1, v___x_884_);
lean_ctor_set(v___x_885_, 2, v___x_882_);
v_sz_886_ = lean_array_size(v_fields_873_);
v___x_887_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(v_head_871_, v_fields_873_, v_sz_886_, v___x_887_, v___x_885_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
uint8_t v_tag_890_; 
lean_dec(v___y_888_);
v_tag_890_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_890_};
return _res;
}
else
{
uint8_t v_tag_891_; 
v_tag_891_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_891_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___boxed(lean_object* v_type_892_, lean_object* v_val_893_, lean_object* v_us_894_, lean_object* v_args_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_res_903_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(v_type_892_, v_val_893_, v_us_894_, v_args_895_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_);
v_res_903_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_903_, 0, _res.v0);
}
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
lean_dec(v_a_899_);
lean_dec_ref(v_a_898_);
lean_dec(v_a_897_);
lean_dec_ref(v_a_896_);
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___boxed(lean_object* v___x_904_, lean_object* v_type_905_, lean_object* v_us_906_, lean_object* v_params_907_, lean_object* v_as_x27_908_, lean_object* v_b_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
uint8_t v___x_20005__boxed_917_; lean_object* v_res_918_; 
v___x_20005__boxed_917_ = lean_unbox(v___x_904_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_20005__boxed_917_, v_type_905_, v_us_906_, v_params_907_, v_as_x27_908_, v_b_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_);
v_res_918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_918_, 0, _res.v0);
}
lean_dec(v___y_915_);
lean_dec_ref(v___y_914_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v_as_x27_908_);
lean_dec_ref(v_params_907_);
lean_dec(v_us_906_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___boxed(lean_object* v_a_919_, lean_object* v_as_920_, lean_object* v_sz_921_, lean_object* v_i_922_, lean_object* v_b_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
size_t v_sz_boxed_931_; size_t v_i_boxed_932_; lean_object* v_res_933_; 
v_sz_boxed_931_ = lean_unbox_usize(v_sz_921_);
lean_dec(v_sz_921_);
v_i_boxed_932_ = lean_unbox_usize(v_i_922_);
lean_dec(v_i_922_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(v_a_919_, v_as_920_, v_sz_boxed_931_, v_i_boxed_932_, v_b_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
v_res_933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_933_, 0, _res.v0);
}
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec_ref(v_as_920_);
return v_res_933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___boxed(lean_object* v_type_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_){
_start:
{
lean_object* v_res_942_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_type_934_, v_a_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_);
v_res_942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_942_, 0, _res.v0);
}
lean_dec(v_a_940_);
lean_dec(v_a_938_);
lean_dec_ref(v_a_937_);
lean_dec(v_a_936_);
lean_dec_ref(v_a_935_);
return v_res_942_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(lean_object* v_00_u03b1_943_, lean_object* v_type_944_, lean_object* v_k_945_, uint8_t v_cleanupAnnotations_946_, uint8_t v_whnfType_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_type_944_, v_k_945_, v_cleanupAnnotations_946_, v_whnfType_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___boxed(lean_object* v_00_u03b1_957_, lean_object* v_type_958_, lean_object* v_k_959_, lean_object* v_cleanupAnnotations_960_, lean_object* v_whnfType_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_969_; uint8_t v_whnfType_boxed_970_; lean_object* v_res_971_; 
v_cleanupAnnotations_boxed_969_ = lean_unbox(v_cleanupAnnotations_960_);
v_whnfType_boxed_970_ = lean_unbox(v_whnfType_961_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(v_00_u03b1_957_, v_type_958_, v_k_959_, v_cleanupAnnotations_boxed_969_, v_whnfType_boxed_970_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_, v___y_967_);
v_res_971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_971_, 0, _res.v0);
}
lean_dec(v___y_967_);
lean_dec_ref(v___y_966_);
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(lean_object* v_00_u03b1_972_, lean_object* v_ref_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_973_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___boxed(lean_object* v_00_u03b1_983_, lean_object* v_ref_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(v_00_u03b1_983_, v_ref_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0(lean_object* v_inst_993_, lean_object* v_R_994_, lean_object* v_a_995_, lean_object* v_b_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(v_a_995_, v_b_996_);
return v___x_997_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(lean_object* v_00_u03b2_998_, lean_object* v_m_999_, lean_object* v_a_1000_){
_start:
{
uint8_t v___x_1001_; 
v___x_1001_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v_m_999_, v_a_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___boxed(lean_object* v_00_u03b2_1002_, lean_object* v_m_1003_, lean_object* v_a_1004_){
_start:
{
uint8_t v_res_1005_; lean_object* v_r_1006_; 
v_res_1005_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(v_00_u03b2_1002_, v_m_1003_, v_a_1004_);
lean_dec_ref(v_a_1004_);
lean_dec_ref(v_m_1003_);
v_r_1006_ = lean_box(v_res_1005_);
return v_r_1006_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2(lean_object* v_00_u03b2_1007_, lean_object* v_m_1008_, lean_object* v_a_1009_, lean_object* v_b_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(v_m_1008_, v_a_1009_, v_b_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(uint8_t v___x_1012_, lean_object* v_type_1013_, lean_object* v_us_1014_, lean_object* v_params_1015_, lean_object* v_as_1016_, lean_object* v_as_x27_1017_, lean_object* v_b_1018_, lean_object* v_a_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_1012_, v_type_1013_, v_us_1014_, v_params_1015_, v_as_x27_1017_, v_b_1018_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___boxed(lean_object* v___x_1029_, lean_object* v_type_1030_, lean_object* v_us_1031_, lean_object* v_params_1032_, lean_object* v_as_1033_, lean_object* v_as_x27_1034_, lean_object* v_b_1035_, lean_object* v_a_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
uint8_t v___x_20566__boxed_1044_; lean_object* v_res_1045_; 
v___x_20566__boxed_1044_ = lean_unbox(v___x_1029_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(v___x_20566__boxed_1044_, v_type_1030_, v_us_1031_, v_params_1032_, v_as_1033_, v_as_x27_1034_, v_b_1035_, v_a_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v_as_x27_1034_);
lean_dec(v_as_1033_);
lean_dec_ref(v_params_1032_);
lean_dec(v_us_1031_);
return v_res_1045_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(lean_object* v_00_u03b2_1046_, lean_object* v_a_1047_, lean_object* v_x_1048_){
_start:
{
uint8_t v___x_1049_; 
v___x_1049_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_1047_, v_x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1050_, lean_object* v_a_1051_, lean_object* v_x_1052_){
_start:
{
uint8_t v_res_1053_; lean_object* v_r_1054_; 
v_res_1053_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(v_00_u03b2_1050_, v_a_1051_, v_x_1052_);
lean_dec(v_x_1052_);
lean_dec_ref(v_a_1051_);
v_r_1054_ = lean_box(v_res_1053_);
return v_r_1054_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3(lean_object* v_00_u03b2_1055_, lean_object* v_data_1056_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(v_data_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8(lean_object* v_00_u03b2_1058_, lean_object* v_i_1059_, lean_object* v_source_1060_, lean_object* v_target_1061_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(v_i_1059_, v_source_1060_, v_target_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11(lean_object* v_00_u03b2_1063_, lean_object* v_x_1064_, lean_object* v_x_1065_){
_start:
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(v_x_1064_, v_x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(lean_object* v___x_1067_, lean_object* v_type_1068_, lean_object* v___x_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
lean_object* v___x_1075_; lean_object* v___y_1076_; uint8_t v___y_1077_; 
v___x_1075_ = lean_st_mk_ref(v___x_1067_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_type_1068_, v___x_1069_, v___x_1075_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
v___y_1076_ = _res.v0;
v___y_1077_ = _res.v1;
}
if (v___y_1077_ == 0)
{
lean_object* v___x_1078_; uint8_t v_tag_1079_; 
v___x_1078_ = lean_st_ref_get(v___x_1075_);
lean_dec(v___x_1075_);
lean_dec(v___x_1078_);
v_tag_1079_ = 0;
struct lean_results_1 _res = {v___y_1076_, v_tag_1079_};
return _res;
}
else
{
lean_dec(v___x_1075_);
struct lean_results_1 _res = {v___y_1076_, v___y_1077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0___boxed(lean_object* v___x_1080_, lean_object* v_type_1081_, lean_object* v___x_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
lean_object* v_res_1088_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1080_, v_type_1081_, v___x_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec_ref(v___x_1082_);
return v_res_1088_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_unsigned_to_nat(16u);
v___x_1091_ = lean_mk_array(v___x_1090_, v___x_1089_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1092_ = lean_obj_once(&l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0, &l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0_once, _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0);
v___x_1093_ = lean_unsigned_to_nat(0u);
v___x_1094_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
lean_ctor_set(v___x_1094_, 1, v___x_1092_);
return v___x_1094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_checkWithPtrEqType(lean_object* v_type_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_){
_start:
{
lean_object* v___y_1102_; lean_object* v___x_1107_; uint8_t v_transparency_1108_; uint8_t v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
v___x_1107_ = l_Lean_Meta_Context_config(v_a_1096_);
v_transparency_1108_ = lean_ctor_get_uint8(v___x_1107_, 9);
lean_dec_ref(v___x_1107_);
v___x_1109_ = 0;
v___x_1110_ = lean_box(0);
lean_inc_ref(v_type_1095_);
v___x_1111_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1111_, 0, v_type_1095_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_obj_once(&l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1, &l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1_once, _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1);
v___x_1113_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1108_, v___x_1109_);
if (v___x_1113_ == 0)
{
lean_object* v_keyedConfig_1114_; uint8_t v_trackZetaDelta_1115_; lean_object* v_zetaDeltaSet_1116_; lean_object* v_lctx_1117_; lean_object* v_localInstances_1118_; lean_object* v_defEqCtx_x3f_1119_; lean_object* v_synthPendingDepth_1120_; lean_object* v_customCanUnfoldPredicate_x3f_1121_; uint8_t v_univApprox_1122_; uint8_t v_inTypeClassResolution_1123_; uint8_t v_cacheInferType_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v_keyedConfig_1114_ = lean_ctor_get(v_a_1096_, 0);
v_trackZetaDelta_1115_ = lean_ctor_get_uint8(v_a_1096_, sizeof(void*)*7);
v_zetaDeltaSet_1116_ = lean_ctor_get(v_a_1096_, 1);
v_lctx_1117_ = lean_ctor_get(v_a_1096_, 2);
v_localInstances_1118_ = lean_ctor_get(v_a_1096_, 3);
v_defEqCtx_x3f_1119_ = lean_ctor_get(v_a_1096_, 4);
v_synthPendingDepth_1120_ = lean_ctor_get(v_a_1096_, 5);
v_customCanUnfoldPredicate_x3f_1121_ = lean_ctor_get(v_a_1096_, 6);
v_univApprox_1122_ = lean_ctor_get_uint8(v_a_1096_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1123_ = lean_ctor_get_uint8(v_a_1096_, sizeof(void*)*7 + 2);
v_cacheInferType_1124_ = lean_ctor_get_uint8(v_a_1096_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1114_);
v___x_1125_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1109_, v_keyedConfig_1114_);
lean_inc(v_customCanUnfoldPredicate_x3f_1121_);
lean_inc(v_synthPendingDepth_1120_);
lean_inc(v_defEqCtx_x3f_1119_);
lean_inc_ref(v_localInstances_1118_);
lean_inc_ref(v_lctx_1117_);
lean_inc(v_zetaDeltaSet_1116_);
v___x_1126_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
lean_ctor_set(v___x_1126_, 1, v_zetaDeltaSet_1116_);
lean_ctor_set(v___x_1126_, 2, v_lctx_1117_);
lean_ctor_set(v___x_1126_, 3, v_localInstances_1118_);
lean_ctor_set(v___x_1126_, 4, v_defEqCtx_x3f_1119_);
lean_ctor_set(v___x_1126_, 5, v_synthPendingDepth_1120_);
lean_ctor_set(v___x_1126_, 6, v_customCanUnfoldPredicate_x3f_1121_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*7, v_trackZetaDelta_1115_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*7 + 1, v_univApprox_1122_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1123_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*7 + 3, v_cacheInferType_1124_);
lean_inc_ref(v_a_1098_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1112_, v_type_1095_, v___x_1111_, v___x_1126_, v_a_1097_, v_a_1098_, v_a_1099_);
v___x_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1127_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1126_, 7);
lean_dec_ref_known(v___x_1111_, 2);
v___y_1102_ = v___x_1127_;
goto v___jp_1101_;
}
else
{
lean_object* v___x_1128_; 
lean_inc_ref(v_a_1098_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1112_, v_type_1095_, v___x_1111_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
v___x_1128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1128_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1111_, 2);
v___y_1102_ = v___x_1128_;
goto v___jp_1101_;
}
v___jp_1101_:
{
if (lean_ptr_tag(v___y_1102_) == 0)
{
lean_object* v_a_1103_; uint8_t v_tag_1104_; 
v_a_1103_ = lean_ctor_get(v___y_1102_, 0);
lean_inc(v_a_1103_);
lean_dec_ref_known(v___y_1102_, 1);
v_tag_1104_ = 0;
struct lean_results_1 _res = {v_a_1103_, v_tag_1104_};
return _res;
}
else
{
lean_object* v_a_1105_; uint8_t v_tag_1106_; 
v_a_1105_ = lean_ctor_get(v___y_1102_, 0);
lean_inc(v_a_1105_);
lean_dec_ref_known(v___y_1102_, 1);
v_tag_1106_ = 1;
struct lean_results_1 _res = {v_a_1105_, v_tag_1106_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___boxed(lean_object* v_type_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_checkWithPtrEqType(v_type_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
return v_res_1135_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_WithPtrEq(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_WithPtrEq(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_WithPtrEq(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_WithPtrEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_WithPtrEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_WithPtrEq(builtin);
}
#ifdef __cplusplus
}
#endif
