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
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "cannot be checked since the type does not reduce to an inductive type or a quotient"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "are erased at runtime"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "are functions"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "cannot be checked since `"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6;
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "` is a type variable"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9;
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__10_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "field `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "field #"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(lean_object* v_msgData_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; lean_object* v_env_8_; uint8_t v___x_9_; lean_object* v_env_10_; lean_object* v___x_11_; lean_object* v_toCold_12_; lean_object* v_mctx_13_; lean_object* v_lctx_14_; lean_object* v_options_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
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
v___x_17_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_16_);
lean_ctor_set(v___x_17_, 1, v_msgData_1_);
v___x_18_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0___boxed(lean_object* v_msgData_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(v_msgData_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(lean_object* v_msg_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_ref_32_; lean_object* v___x_33_; lean_object* v_a_34_; lean_object* v___x_36_; uint8_t v_isShared_37_; uint8_t v_isSharedCheck_42_; 
v_ref_32_ = lean_ctor_get(v___y_29_, 2);
v___x_33_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0_spec__0(v_msg_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_a_34_ = lean_ctor_get(v___x_33_, 0);
v_isSharedCheck_42_ = !lean_is_exclusive(v___x_33_);
if (v_isSharedCheck_42_ == 0)
{
v___x_36_ = v___x_33_;
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
else
{
lean_inc(v_a_34_);
lean_dec(v___x_33_);
v___x_36_ = lean_box(0);
v_isShared_37_ = v_isSharedCheck_42_;
goto v_resetjp_35_;
}
v_resetjp_35_:
{
lean_object* v___x_38_; lean_object* v___x_40_; 
lean_inc(v_ref_32_);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v_ref_32_);
lean_ctor_set(v___x_38_, 1, v_a_34_);
if (v_isShared_37_ == 0)
{
lean_ctor_set_tag(v___x_36_, 1);
lean_ctor_set(v___x_36_, 0, v___x_38_);
v___x_40_ = v___x_36_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___x_38_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg___boxed(lean_object* v_msg_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v_msg_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
return v_res_49_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2(void){
_start:
{
uint8_t v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = 0;
v___x_54_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__1));
v___x_55_ = l_Lean_MessageData_ofConstName(v___x_54_, v___x_53_);
return v___x_55_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_57_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__3));
v___x_58_ = l_Lean_stringToMessageData(v___x_57_);
return v___x_58_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_60_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__4);
v___x_61_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_59_);
return v___x_61_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__6));
v___x_64_ = l_Lean_stringToMessageData(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__7);
v___x_66_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__5);
v___x_67_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__9));
v___x_70_ = l_Lean_stringToMessageData(v___x_69_);
return v___x_70_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_72_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__11));
v___x_73_ = l_Lean_stringToMessageData(v___x_72_);
return v___x_73_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14(void){
_start:
{
lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_75_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__13));
v___x_76_ = l_Lean_stringToMessageData(v___x_75_);
return v___x_76_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__15));
v___x_79_ = l_Lean_stringToMessageData(v___x_78_);
return v___x_79_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_81_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16);
v___x_82_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set(v___x_82_, 1, v___x_80_);
return v___x_82_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_84_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__18));
v___x_85_ = l_Lean_stringToMessageData(v___x_84_);
return v___x_85_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__19);
v___x_87_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__17);
v___x_88_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v___x_86_);
return v___x_88_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_89_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__2);
v___x_90_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__20);
v___x_91_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
lean_ctor_set(v___x_91_, 1, v___x_89_);
return v___x_91_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__22));
v___x_94_ = l_Lean_stringToMessageData(v___x_93_);
return v___x_94_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__23);
v___x_96_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__21);
v___x_97_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_96_);
lean_ctor_set(v___x_97_, 1, v___x_95_);
return v___x_97_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__24);
v___x_99_ = l_Lean_MessageData_note(v___x_98_);
return v___x_99_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__26));
v___x_102_ = l_Lean_stringToMessageData(v___x_101_);
return v___x_102_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30(void){
_start:
{
uint8_t v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = 0;
v___x_107_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__29));
v___x_108_ = l_Lean_MessageData_ofConstName(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__30);
v___x_110_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__27);
v___x_111_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v___x_109_);
return v___x_111_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33(void){
_start:
{
lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_113_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__32));
v___x_114_ = l_Lean_stringToMessageData(v___x_113_);
return v___x_114_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_115_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__33);
v___x_116_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__31);
v___x_117_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
lean_ctor_set(v___x_117_, 1, v___x_115_);
return v___x_117_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__34);
v___x_119_ = l_Lean_MessageData_hint_x27(v___x_118_);
return v___x_119_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__36));
v___x_122_ = l_Lean_stringToMessageData(v___x_121_);
return v___x_122_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__38));
v___x_125_ = l_Lean_stringToMessageData(v___x_124_);
return v___x_125_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__40));
v___x_128_ = l_Lean_stringToMessageData(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__42));
v___x_131_ = l_Lean_stringToMessageData(v___x_130_);
return v___x_131_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__44));
v___x_134_ = l_Lean_stringToMessageData(v___x_133_);
return v___x_134_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__46));
v___x_137_ = l_Lean_stringToMessageData(v___x_136_);
return v___x_137_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__48));
v___x_140_ = l_Lean_stringToMessageData(v___x_139_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(lean_object* v_type_141_, lean_object* v_reason_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_rootType_150_; lean_object* v_field_x3f_151_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_173_; 
v_rootType_150_ = lean_ctor_get(v_a_143_, 0);
v_field_x3f_151_ = lean_ctor_get(v_a_143_, 1);
if (lean_obj_tag(v_field_x3f_151_) == 0)
{
uint8_t v___x_193_; 
v___x_193_ = lean_expr_eqv(v_type_141_, v_rootType_150_);
if (v___x_193_ == 0)
{
goto v___jp_187_;
}
else
{
lean_object* v___x_194_; 
lean_dec_ref(v_type_141_);
v___x_194_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__49);
v___y_173_ = v___x_194_;
goto v___jp_172_;
}
}
else
{
goto v___jp_187_;
}
v___jp_152_:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_155_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__8);
lean_inc_ref(v_rootType_150_);
v___x_156_ = l_Lean_indentExpr(v_rootType_150_);
v___x_157_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_155_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
v___x_158_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__10);
v___x_159_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_157_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
v___x_160_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
lean_ctor_set(v___x_160_, 1, v___y_153_);
v___x_161_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__12);
v___x_162_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_162_);
lean_ctor_set(v___x_163_, 1, v_reason_142_);
v___x_164_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
lean_ctor_set(v___x_164_, 1, v___y_154_);
v___x_165_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__14);
v___x_166_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_164_);
lean_ctor_set(v___x_166_, 1, v___x_165_);
v___x_167_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__25);
v___x_168_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_168_, 0, v___x_166_);
lean_ctor_set(v___x_168_, 1, v___x_167_);
v___x_169_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__35);
v___x_170_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_170_, 0, v___x_168_);
lean_ctor_set(v___x_170_, 1, v___x_169_);
v___x_171_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v___x_170_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
return v___x_171_;
}
v___jp_172_:
{
if (lean_obj_tag(v_field_x3f_151_) == 0)
{
lean_object* v___x_174_; 
v___x_174_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__37);
v___y_153_ = v___y_173_;
v___y_154_ = v___x_174_;
goto v___jp_152_;
}
else
{
lean_object* v_val_175_; lean_object* v_fst_176_; lean_object* v_snd_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; uint8_t v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_val_175_ = lean_ctor_get(v_field_x3f_151_, 0);
v_fst_176_ = lean_ctor_get(v_val_175_, 0);
v_snd_177_ = lean_ctor_get(v_val_175_, 1);
v___x_178_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__39);
lean_inc(v_snd_177_);
v___x_179_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v_snd_177_);
v___x_180_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__41);
v___x_181_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_181_, 0, v___x_179_);
lean_ctor_set(v___x_181_, 1, v___x_180_);
v___x_182_ = 0;
lean_inc(v_fst_176_);
v___x_183_ = l_Lean_MessageData_ofConstName(v_fst_176_, v___x_182_);
v___x_184_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_184_, 0, v___x_181_);
lean_ctor_set(v___x_184_, 1, v___x_183_);
v___x_185_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__43);
v___x_186_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_186_, 0, v___x_184_);
lean_ctor_set(v___x_186_, 1, v___x_185_);
v___y_153_ = v___y_173_;
v___y_154_ = v___x_186_;
goto v___jp_152_;
}
}
v___jp_187_:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_188_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__45);
v___x_189_ = l_Lean_indentExpr(v_type_141_);
v___x_190_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_190_, 0, v___x_188_);
lean_ctor_set(v___x_190_, 1, v___x_189_);
v___x_191_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__47);
v___x_192_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___y_173_ = v___x_192_;
goto v___jp_172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___boxed(lean_object* v_type_195_, lean_object* v_reason_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_res_204_; 
v_res_204_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_195_, v_reason_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(lean_object* v_00_u03b1_205_, lean_object* v_type_206_, lean_object* v_reason_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_206_, v_reason_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___boxed(lean_object* v_00_u03b1_216_, lean_object* v_type_217_, lean_object* v_reason_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported(v_00_u03b1_216_, v_type_217_, v_reason_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(lean_object* v_00_u03b1_227_, lean_object* v_msg_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___redArg(v_msg_228_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0___boxed(lean_object* v_00_u03b1_237_, lean_object* v_msg_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported_spec__0(v_00_u03b1_237_, v_msg_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_246_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__0));
v___x_249_ = l_Lean_stringToMessageData(v___x_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(lean_object* v_type_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_258_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___closed__1);
v___x_259_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_250_, v___x_258_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck___boxed(lean_object* v_type_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(lean_object* v_k_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v_b_272_, lean_object* v_c_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; 
lean_inc(v___y_277_);
lean_inc_ref(v___y_276_);
lean_inc(v___y_275_);
lean_inc_ref(v___y_274_);
lean_inc(v___y_271_);
lean_inc_ref(v___y_270_);
v___x_279_ = lean_apply_9(v_k_269_, v_b_272_, v_c_273_, v___y_270_, v___y_271_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, lean_box(0));
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed(lean_object* v_k_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v_b_283_, lean_object* v_c_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0(v_k_280_, v___y_281_, v___y_282_, v_b_283_, v_c_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(lean_object* v_type_291_, lean_object* v_maxFVars_x3f_292_, lean_object* v_k_293_, uint8_t v_cleanupAnnotations_294_, uint8_t v_whnfType_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v___f_303_; lean_object* v___x_304_; 
lean_inc(v___y_297_);
lean_inc_ref(v___y_296_);
v___f_303_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_303_, 0, v_k_293_);
lean_closure_set(v___f_303_, 1, v___y_296_);
lean_closure_set(v___f_303_, 2, v___y_297_);
v___x_304_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_291_, v_maxFVars_x3f_292_, v___f_303_, v_cleanupAnnotations_294_, v_whnfType_295_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
if (lean_obj_tag(v___x_304_) == 0)
{
return v___x_304_;
}
else
{
lean_object* v_a_305_; lean_object* v___x_307_; uint8_t v_isShared_308_; uint8_t v_isSharedCheck_312_; 
v_a_305_ = lean_ctor_get(v___x_304_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_312_ == 0)
{
v___x_307_ = v___x_304_;
v_isShared_308_ = v_isSharedCheck_312_;
goto v_resetjp_306_;
}
else
{
lean_inc(v_a_305_);
lean_dec(v___x_304_);
v___x_307_ = lean_box(0);
v_isShared_308_ = v_isSharedCheck_312_;
goto v_resetjp_306_;
}
v_resetjp_306_:
{
lean_object* v___x_310_; 
if (v_isShared_308_ == 0)
{
v___x_310_ = v___x_307_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_a_305_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
return v___x_310_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___boxed(lean_object* v_type_313_, lean_object* v_maxFVars_x3f_314_, lean_object* v_k_315_, lean_object* v_cleanupAnnotations_316_, lean_object* v_whnfType_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_325_; uint8_t v_whnfType_boxed_326_; lean_object* v_res_327_; 
v_cleanupAnnotations_boxed_325_ = lean_unbox(v_cleanupAnnotations_316_);
v_whnfType_boxed_326_ = lean_unbox(v_whnfType_317_);
v_res_327_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v_type_313_, v_maxFVars_x3f_314_, v_k_315_, v_cleanupAnnotations_boxed_325_, v_whnfType_boxed_326_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
return v_res_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(lean_object* v_00_u03b1_328_, lean_object* v_type_329_, lean_object* v_maxFVars_x3f_330_, lean_object* v_k_331_, uint8_t v_cleanupAnnotations_332_, uint8_t v_whnfType_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v_type_329_, v_maxFVars_x3f_330_, v_k_331_, v_cleanupAnnotations_332_, v_whnfType_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___boxed(lean_object* v_00_u03b1_342_, lean_object* v_type_343_, lean_object* v_maxFVars_x3f_344_, lean_object* v_k_345_, lean_object* v_cleanupAnnotations_346_, lean_object* v_whnfType_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_355_; uint8_t v_whnfType_boxed_356_; lean_object* v_res_357_; 
v_cleanupAnnotations_boxed_355_ = lean_unbox(v_cleanupAnnotations_346_);
v_whnfType_boxed_356_ = lean_unbox(v_whnfType_347_);
v_res_357_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4(v_00_u03b1_342_, v_type_343_, v_maxFVars_x3f_344_, v_k_345_, v_cleanupAnnotations_boxed_355_, v_whnfType_boxed_356_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
lean_dec(v___y_349_);
lean_dec_ref(v___y_348_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
if (lean_obj_tag(v_x_359_) == 0)
{
return v_x_358_;
}
else
{
lean_object* v_key_360_; lean_object* v_value_361_; lean_object* v_tail_362_; lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_385_; 
v_key_360_ = lean_ctor_get(v_x_359_, 0);
v_value_361_ = lean_ctor_get(v_x_359_, 1);
v_tail_362_ = lean_ctor_get(v_x_359_, 2);
v_isSharedCheck_385_ = !lean_is_exclusive(v_x_359_);
if (v_isSharedCheck_385_ == 0)
{
v___x_364_ = v_x_359_;
v_isShared_365_ = v_isSharedCheck_385_;
goto v_resetjp_363_;
}
else
{
lean_inc(v_tail_362_);
lean_inc(v_value_361_);
lean_inc(v_key_360_);
lean_dec(v_x_359_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_385_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; uint64_t v___x_367_; uint64_t v___x_368_; uint64_t v___x_369_; uint64_t v_fold_370_; uint64_t v___x_371_; uint64_t v___x_372_; uint64_t v___x_373_; size_t v___x_374_; size_t v___x_375_; size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_381_; 
v___x_366_ = lean_array_get_size(v_x_358_);
v___x_367_ = l_Lean_Expr_hash(v_key_360_);
v___x_368_ = 32ULL;
v___x_369_ = lean_uint64_shift_right(v___x_367_, v___x_368_);
v_fold_370_ = lean_uint64_xor(v___x_367_, v___x_369_);
v___x_371_ = 16ULL;
v___x_372_ = lean_uint64_shift_right(v_fold_370_, v___x_371_);
v___x_373_ = lean_uint64_xor(v_fold_370_, v___x_372_);
v___x_374_ = lean_uint64_to_usize(v___x_373_);
v___x_375_ = lean_usize_of_nat(v___x_366_);
v___x_376_ = ((size_t)1ULL);
v___x_377_ = lean_usize_sub(v___x_375_, v___x_376_);
v___x_378_ = lean_usize_land(v___x_374_, v___x_377_);
v___x_379_ = lean_array_uget_borrowed(v_x_358_, v___x_378_);
lean_inc(v___x_379_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 2, v___x_379_);
v___x_381_ = v___x_364_;
goto v_reusejp_380_;
}
else
{
lean_object* v_reuseFailAlloc_384_; 
v_reuseFailAlloc_384_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_384_, 0, v_key_360_);
lean_ctor_set(v_reuseFailAlloc_384_, 1, v_value_361_);
lean_ctor_set(v_reuseFailAlloc_384_, 2, v___x_379_);
v___x_381_ = v_reuseFailAlloc_384_;
goto v_reusejp_380_;
}
v_reusejp_380_:
{
lean_object* v___x_382_; 
v___x_382_ = lean_array_uset(v_x_358_, v___x_378_, v___x_381_);
v_x_358_ = v___x_382_;
v_x_359_ = v_tail_362_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(lean_object* v_i_386_, lean_object* v_source_387_, lean_object* v_target_388_){
_start:
{
lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_389_ = lean_array_get_size(v_source_387_);
v___x_390_ = lean_nat_dec_lt(v_i_386_, v___x_389_);
if (v___x_390_ == 0)
{
lean_dec_ref(v_source_387_);
lean_dec(v_i_386_);
return v_target_388_;
}
else
{
lean_object* v_es_391_; lean_object* v___x_392_; lean_object* v_source_393_; lean_object* v_target_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v_es_391_ = lean_array_fget(v_source_387_, v_i_386_);
v___x_392_ = lean_box(0);
v_source_393_ = lean_array_fset(v_source_387_, v_i_386_, v___x_392_);
v_target_394_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(v_target_388_, v_es_391_);
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_nat_add(v_i_386_, v___x_395_);
lean_dec(v_i_386_);
v_i_386_ = v___x_396_;
v_source_387_ = v_source_393_;
v_target_388_ = v_target_394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(lean_object* v_data_398_){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_nbuckets_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_399_ = lean_array_get_size(v_data_398_);
v___x_400_ = lean_unsigned_to_nat(2u);
v_nbuckets_401_ = lean_nat_mul(v___x_399_, v___x_400_);
v___x_402_ = lean_unsigned_to_nat(0u);
v___x_403_ = lean_box(0);
v___x_404_ = lean_mk_array(v_nbuckets_401_, v___x_403_);
v___x_405_ = lean_array_propagate_mark(v_data_398_, v___x_404_);
v___x_406_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(v___x_402_, v_data_398_, v___x_405_);
return v___x_406_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(lean_object* v_a_407_, lean_object* v_x_408_){
_start:
{
if (lean_obj_tag(v_x_408_) == 0)
{
uint8_t v___x_409_; 
v___x_409_ = 0;
return v___x_409_;
}
else
{
lean_object* v_key_410_; lean_object* v_tail_411_; uint8_t v___x_412_; 
v_key_410_ = lean_ctor_get(v_x_408_, 0);
v_tail_411_ = lean_ctor_get(v_x_408_, 2);
v___x_412_ = lean_expr_eqv(v_key_410_, v_a_407_);
if (v___x_412_ == 0)
{
v_x_408_ = v_tail_411_;
goto _start;
}
else
{
return v___x_412_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg___boxed(lean_object* v_a_414_, lean_object* v_x_415_){
_start:
{
uint8_t v_res_416_; lean_object* v_r_417_; 
v_res_416_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_414_, v_x_415_);
lean_dec(v_x_415_);
lean_dec_ref(v_a_414_);
v_r_417_ = lean_box(v_res_416_);
return v_r_417_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(lean_object* v_m_418_, lean_object* v_a_419_, lean_object* v_b_420_){
_start:
{
lean_object* v_size_421_; lean_object* v_buckets_422_; lean_object* v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v_fold_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; size_t v___x_431_; size_t v___x_432_; size_t v___x_433_; size_t v___x_434_; size_t v___x_435_; lean_object* v_bkt_436_; uint8_t v___x_437_; 
v_size_421_ = lean_ctor_get(v_m_418_, 0);
v_buckets_422_ = lean_ctor_get(v_m_418_, 1);
v___x_423_ = lean_array_get_size(v_buckets_422_);
v___x_424_ = l_Lean_Expr_hash(v_a_419_);
v___x_425_ = 32ULL;
v___x_426_ = lean_uint64_shift_right(v___x_424_, v___x_425_);
v_fold_427_ = lean_uint64_xor(v___x_424_, v___x_426_);
v___x_428_ = 16ULL;
v___x_429_ = lean_uint64_shift_right(v_fold_427_, v___x_428_);
v___x_430_ = lean_uint64_xor(v_fold_427_, v___x_429_);
v___x_431_ = lean_uint64_to_usize(v___x_430_);
v___x_432_ = lean_usize_of_nat(v___x_423_);
v___x_433_ = ((size_t)1ULL);
v___x_434_ = lean_usize_sub(v___x_432_, v___x_433_);
v___x_435_ = lean_usize_land(v___x_431_, v___x_434_);
v_bkt_436_ = lean_array_uget_borrowed(v_buckets_422_, v___x_435_);
v___x_437_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_419_, v_bkt_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_439_; uint8_t v_isShared_440_; uint8_t v_isSharedCheck_458_; 
lean_inc_ref(v_buckets_422_);
lean_inc(v_size_421_);
v_isSharedCheck_458_ = !lean_is_exclusive(v_m_418_);
if (v_isSharedCheck_458_ == 0)
{
lean_object* v_unused_459_; lean_object* v_unused_460_; 
v_unused_459_ = lean_ctor_get(v_m_418_, 1);
lean_dec(v_unused_459_);
v_unused_460_ = lean_ctor_get(v_m_418_, 0);
lean_dec(v_unused_460_);
v___x_439_ = v_m_418_;
v_isShared_440_ = v_isSharedCheck_458_;
goto v_resetjp_438_;
}
else
{
lean_dec(v_m_418_);
v___x_439_ = lean_box(0);
v_isShared_440_ = v_isSharedCheck_458_;
goto v_resetjp_438_;
}
v_resetjp_438_:
{
lean_object* v___x_441_; lean_object* v_size_x27_442_; lean_object* v___x_443_; lean_object* v_buckets_x27_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_441_ = lean_unsigned_to_nat(1u);
v_size_x27_442_ = lean_nat_add(v_size_421_, v___x_441_);
lean_dec(v_size_421_);
lean_inc(v_bkt_436_);
v___x_443_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_443_, 0, v_a_419_);
lean_ctor_set(v___x_443_, 1, v_b_420_);
lean_ctor_set(v___x_443_, 2, v_bkt_436_);
v_buckets_x27_444_ = lean_array_uset(v_buckets_422_, v___x_435_, v___x_443_);
v___x_445_ = lean_unsigned_to_nat(4u);
v___x_446_ = lean_nat_mul(v_size_x27_442_, v___x_445_);
v___x_447_ = lean_unsigned_to_nat(3u);
v___x_448_ = lean_nat_div(v___x_446_, v___x_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_array_get_size(v_buckets_x27_444_);
v___x_450_ = lean_nat_dec_le(v___x_448_, v___x_449_);
lean_dec(v___x_448_);
if (v___x_450_ == 0)
{
lean_object* v_val_451_; lean_object* v___x_453_; 
v_val_451_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(v_buckets_x27_444_);
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 1, v_val_451_);
lean_ctor_set(v___x_439_, 0, v_size_x27_442_);
v___x_453_ = v___x_439_;
goto v_reusejp_452_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_size_x27_442_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_val_451_);
v___x_453_ = v_reuseFailAlloc_454_;
goto v_reusejp_452_;
}
v_reusejp_452_:
{
return v___x_453_;
}
}
else
{
lean_object* v___x_456_; 
if (v_isShared_440_ == 0)
{
lean_ctor_set(v___x_439_, 1, v_buckets_x27_444_);
lean_ctor_set(v___x_439_, 0, v_size_x27_442_);
v___x_456_ = v___x_439_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v_size_x27_442_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v_buckets_x27_444_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
}
else
{
lean_dec(v_b_420_);
lean_dec_ref(v_a_419_);
return v_m_418_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(lean_object* v_a_461_, lean_object* v_b_462_){
_start:
{
lean_object* v_array_463_; lean_object* v_start_464_; lean_object* v_stop_465_; lean_object* v___x_467_; uint8_t v_isShared_468_; uint8_t v_isSharedCheck_478_; 
v_array_463_ = lean_ctor_get(v_a_461_, 0);
v_start_464_ = lean_ctor_get(v_a_461_, 1);
v_stop_465_ = lean_ctor_get(v_a_461_, 2);
v_isSharedCheck_478_ = !lean_is_exclusive(v_a_461_);
if (v_isSharedCheck_478_ == 0)
{
v___x_467_ = v_a_461_;
v_isShared_468_ = v_isSharedCheck_478_;
goto v_resetjp_466_;
}
else
{
lean_inc(v_stop_465_);
lean_inc(v_start_464_);
lean_inc(v_array_463_);
lean_dec(v_a_461_);
v___x_467_ = lean_box(0);
v_isShared_468_ = v_isSharedCheck_478_;
goto v_resetjp_466_;
}
v_resetjp_466_:
{
uint8_t v___x_469_; 
v___x_469_ = lean_nat_dec_lt(v_start_464_, v_stop_465_);
if (v___x_469_ == 0)
{
lean_del_object(v___x_467_);
lean_dec(v_stop_465_);
lean_dec(v_start_464_);
lean_dec_ref(v_array_463_);
return v_b_462_;
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_470_ = lean_unsigned_to_nat(1u);
v___x_471_ = lean_nat_add(v_start_464_, v___x_470_);
lean_inc_ref(v_array_463_);
if (v_isShared_468_ == 0)
{
lean_ctor_set(v___x_467_, 1, v___x_471_);
v___x_473_ = v___x_467_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v_array_463_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___x_471_);
lean_ctor_set(v_reuseFailAlloc_477_, 2, v_stop_465_);
v___x_473_ = v_reuseFailAlloc_477_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_474_; lean_object* v___x_475_; 
v___x_474_ = lean_array_fget(v_array_463_, v_start_464_);
lean_dec(v_start_464_);
lean_dec_ref(v_array_463_);
v___x_475_ = lean_array_push(v_b_462_, v___x_474_);
v_a_461_ = v___x_473_;
v_b_462_ = v___x_475_;
goto _start;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(lean_object* v_m_479_, lean_object* v_a_480_){
_start:
{
lean_object* v_buckets_481_; lean_object* v___x_482_; uint64_t v___x_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v_fold_486_; uint64_t v___x_487_; uint64_t v___x_488_; uint64_t v___x_489_; size_t v___x_490_; size_t v___x_491_; size_t v___x_492_; size_t v___x_493_; size_t v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v_buckets_481_ = lean_ctor_get(v_m_479_, 1);
v___x_482_ = lean_array_get_size(v_buckets_481_);
v___x_483_ = l_Lean_Expr_hash(v_a_480_);
v___x_484_ = 32ULL;
v___x_485_ = lean_uint64_shift_right(v___x_483_, v___x_484_);
v_fold_486_ = lean_uint64_xor(v___x_483_, v___x_485_);
v___x_487_ = 16ULL;
v___x_488_ = lean_uint64_shift_right(v_fold_486_, v___x_487_);
v___x_489_ = lean_uint64_xor(v_fold_486_, v___x_488_);
v___x_490_ = lean_uint64_to_usize(v___x_489_);
v___x_491_ = lean_usize_of_nat(v___x_482_);
v___x_492_ = ((size_t)1ULL);
v___x_493_ = lean_usize_sub(v___x_491_, v___x_492_);
v___x_494_ = lean_usize_land(v___x_490_, v___x_493_);
v___x_495_ = lean_array_uget_borrowed(v_buckets_481_, v___x_494_);
v___x_496_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_480_, v___x_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg___boxed(lean_object* v_m_497_, lean_object* v_a_498_){
_start:
{
uint8_t v_res_499_; lean_object* v_r_500_; 
v_res_499_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v_m_497_, v_a_498_);
lean_dec_ref(v_a_498_);
lean_dec_ref(v_m_497_);
v_r_500_ = lean_box(v_res_499_);
return v_r_500_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(lean_object* v_type_501_, lean_object* v_k_502_, uint8_t v_cleanupAnnotations_503_, uint8_t v_whnfType_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v___f_512_; lean_object* v___x_513_; 
lean_inc(v___y_506_);
lean_inc_ref(v___y_505_);
v___f_512_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_512_, 0, v_k_502_);
lean_closure_set(v___f_512_, 1, v___y_505_);
lean_closure_set(v___f_512_, 2, v___y_506_);
v___x_513_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_501_, v___f_512_, v_cleanupAnnotations_503_, v_whnfType_504_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_obj_tag(v___x_513_) == 0)
{
return v___x_513_;
}
else
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_521_; 
v_a_514_ = lean_ctor_get(v___x_513_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_513_);
if (v_isSharedCheck_521_ == 0)
{
v___x_516_ = v___x_513_;
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_513_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_514_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg___boxed(lean_object* v_type_522_, lean_object* v_k_523_, lean_object* v_cleanupAnnotations_524_, lean_object* v_whnfType_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_533_; uint8_t v_whnfType_boxed_534_; lean_object* v_res_535_; 
v_cleanupAnnotations_boxed_533_ = lean_unbox(v_cleanupAnnotations_524_);
v_whnfType_boxed_534_ = lean_unbox(v_whnfType_525_);
v_res_535_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_type_522_, v_k_523_, v_cleanupAnnotations_boxed_533_, v_whnfType_boxed_534_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
return v_res_535_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(lean_object* v_x_536_, lean_object* v_codomain_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_){
_start:
{
uint8_t v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_545_ = l_Lean_Expr_isSort(v_codomain_537_);
v___x_546_ = lean_box(v___x_545_);
v___x_547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0___boxed(lean_object* v_x_548_, lean_object* v_codomain_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_){
_start:
{
lean_object* v_res_557_; 
v_res_557_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___lam__0(v_x_548_, v_codomain_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec_ref(v_codomain_549_);
lean_dec_ref(v_x_548_);
return v_res_557_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = l_Lean_maxRecDepthErrorMessage;
v___x_564_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
return v___x_564_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_565_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__3);
v___x_566_ = l_Lean_MessageData_ofFormat(v___x_565_);
return v___x_566_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_567_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__4);
v___x_568_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__2));
v___x_569_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_569_, 0, v___x_568_);
lean_ctor_set(v___x_569_, 1, v___x_567_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(lean_object* v_ref_570_){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; 
v___x_572_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___closed__5);
v___x_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_573_, 0, v_ref_570_);
lean_ctor_set(v___x_573_, 1, v___x_572_);
v___x_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
return v___x_574_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg___boxed(lean_object* v_ref_575_, lean_object* v___y_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_575_);
return v_res_577_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2(void){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__1));
v___x_581_ = l_Lean_stringToMessageData(v___x_580_);
return v___x_581_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4(void){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; 
v___x_583_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__3));
v___x_584_ = l_Lean_stringToMessageData(v___x_583_);
return v___x_584_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6(void){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_586_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__5));
v___x_587_ = l_Lean_stringToMessageData(v___x_586_);
return v___x_587_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__7));
v___x_590_ = l_Lean_stringToMessageData(v___x_589_);
return v___x_590_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9(void){
_start:
{
lean_object* v___x_591_; lean_object* v_dummy_592_; 
v___x_591_ = lean_box(0);
v_dummy_592_ = l_Lean_Expr_sort___override(v___x_591_);
return v_dummy_592_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_596_; lean_object* v___x_597_; 
v___x_596_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__0));
v___x_597_ = l_Lean_stringToMessageData(v___x_596_);
return v___x_597_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
v___x_599_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__2));
v___x_600_ = l_Lean_stringToMessageData(v___x_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0___boxed(lean_object* v_head_601_, lean_object* v___x_602_, lean_object* v_fields_603_, lean_object* v_x_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_){
_start:
{
lean_object* v_res_612_; 
v_res_612_ = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(v_head_601_, v___x_602_, v_fields_603_, v_x_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
lean_dec_ref(v_x_604_);
lean_dec_ref(v_fields_603_);
return v_res_612_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(uint8_t v___x_613_, lean_object* v_type_614_, lean_object* v_us_615_, lean_object* v_params_616_, lean_object* v_as_x27_617_, lean_object* v_b_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
if (lean_obj_tag(v_as_x27_617_) == 0)
{
lean_object* v___x_626_; 
lean_dec_ref(v_type_614_);
v___x_626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_626_, 0, v_b_618_);
return v___x_626_;
}
else
{
lean_object* v_head_627_; lean_object* v_tail_628_; lean_object* v___x_629_; lean_object* v___y_631_; lean_object* v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___f_643_; lean_object* v___x_644_; lean_object* v_env_645_; lean_object* v___x_646_; 
v_head_627_ = lean_ctor_get(v_as_x27_617_, 0);
v_tail_628_ = lean_ctor_get(v_as_x27_617_, 1);
v___x_629_ = lean_box(0);
lean_inc_n(v_head_627_, 2);
v___f_643_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0___boxed), 11, 2);
lean_closure_set(v___f_643_, 0, v_head_627_);
lean_closure_set(v___f_643_, 1, v___x_629_);
v___x_644_ = lean_st_ref_get(v___y_624_);
v_env_645_ = lean_ctor_get(v___x_644_, 0);
lean_inc_ref(v_env_645_);
lean_dec(v___x_644_);
v___x_646_ = l_Lean_Environment_find_x3f(v_env_645_, v_head_627_, v___x_613_);
if (lean_obj_tag(v___x_646_) == 1)
{
lean_object* v_val_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_672_; 
v_val_647_ = lean_ctor_get(v___x_646_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_672_ == 0)
{
v___x_649_ = v___x_646_;
v_isShared_650_ = v_isSharedCheck_672_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_val_647_);
lean_dec(v___x_646_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_672_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
if (lean_obj_tag(v_val_647_) == 6)
{
lean_object* v_val_651_; lean_object* v_toConstantVal_652_; lean_object* v_numFields_653_; lean_object* v_levelParams_654_; lean_object* v_type_655_; lean_object* v___x_656_; lean_object* v___x_657_; 
v_val_651_ = lean_ctor_get(v_val_647_, 0);
lean_inc_ref(v_val_651_);
lean_dec_ref_known(v_val_647_, 1);
v_toConstantVal_652_ = lean_ctor_get(v_val_651_, 0);
lean_inc_ref(v_toConstantVal_652_);
v_numFields_653_ = lean_ctor_get(v_val_651_, 4);
lean_inc(v_numFields_653_);
lean_dec_ref(v_val_651_);
v_levelParams_654_ = lean_ctor_get(v_toConstantVal_652_, 1);
lean_inc(v_levelParams_654_);
v_type_655_ = lean_ctor_get(v_toConstantVal_652_, 2);
lean_inc_ref(v_type_655_);
lean_dec_ref(v_toConstantVal_652_);
v___x_656_ = l_Lean_Expr_instantiateLevelParams(v_type_655_, v_levelParams_654_, v_us_615_);
lean_dec(v_levelParams_654_);
lean_dec_ref(v_type_655_);
v___x_657_ = l_Lean_Meta_instantiateForall(v___x_656_, v_params_616_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
if (lean_obj_tag(v___x_657_) == 0)
{
lean_object* v_a_658_; lean_object* v___x_660_; 
v_a_658_ = lean_ctor_get(v___x_657_, 0);
lean_inc(v_a_658_);
lean_dec_ref_known(v___x_657_, 1);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 0, v_numFields_653_);
v___x_660_ = v___x_649_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_663_; 
v_reuseFailAlloc_663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_663_, 0, v_numFields_653_);
v___x_660_ = v_reuseFailAlloc_663_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__4___redArg(v_a_658_, v___x_660_, v___f_643_, v___x_613_, v___x_613_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
if (lean_obj_tag(v___x_661_) == 0)
{
lean_dec_ref_known(v___x_661_, 1);
v_as_x27_617_ = v_tail_628_;
v_b_618_ = v___x_629_;
goto _start;
}
else
{
lean_dec_ref(v_type_614_);
return v___x_661_;
}
}
}
else
{
lean_object* v_a_664_; lean_object* v___x_666_; uint8_t v_isShared_667_; uint8_t v_isSharedCheck_671_; 
lean_dec(v_numFields_653_);
lean_del_object(v___x_649_);
lean_dec_ref(v___f_643_);
lean_dec_ref(v_type_614_);
v_a_664_ = lean_ctor_get(v___x_657_, 0);
v_isSharedCheck_671_ = !lean_is_exclusive(v___x_657_);
if (v_isSharedCheck_671_ == 0)
{
v___x_666_ = v___x_657_;
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
else
{
lean_inc(v_a_664_);
lean_dec(v___x_657_);
v___x_666_ = lean_box(0);
v_isShared_667_ = v_isSharedCheck_671_;
goto v_resetjp_665_;
}
v_resetjp_665_:
{
lean_object* v___x_669_; 
if (v_isShared_667_ == 0)
{
v___x_669_ = v___x_666_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_a_664_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
return v___x_669_;
}
}
}
}
else
{
lean_del_object(v___x_649_);
lean_dec(v_val_647_);
lean_dec_ref(v___f_643_);
v___y_631_ = v___y_619_;
v___y_632_ = v___y_620_;
v___y_633_ = v___y_621_;
v___y_634_ = v___y_622_;
v___y_635_ = v___y_623_;
v___y_636_ = v___y_624_;
goto v___jp_630_;
}
}
}
else
{
lean_dec(v___x_646_);
lean_dec_ref(v___f_643_);
v___y_631_ = v___y_619_;
v___y_632_ = v___y_620_;
v___y_633_ = v___y_621_;
v___y_634_ = v___y_622_;
v___y_635_ = v___y_623_;
v___y_636_ = v___y_624_;
goto v___jp_630_;
}
v___jp_630_:
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_637_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__1);
lean_inc(v_head_627_);
v___x_638_ = l_Lean_MessageData_ofConstName(v_head_627_, v___x_613_);
v___x_639_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_639_, 0, v___x_637_);
lean_ctor_set(v___x_639_, 1, v___x_638_);
v___x_640_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___closed__3);
v___x_641_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_641_, 0, v___x_639_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v___x_642_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_614_, v___x_641_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
return v___x_642_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(lean_object* v_type_673_, lean_object* v_val_674_, lean_object* v_us_675_, lean_object* v_args_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_){
_start:
{
lean_object* v_toConstantVal_684_; lean_object* v_numParams_685_; lean_object* v_numIndices_686_; lean_object* v_ctors_687_; lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___y_694_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; 
v_toConstantVal_684_ = lean_ctor_get(v_val_674_, 0);
lean_inc_ref(v_toConstantVal_684_);
v_numParams_685_ = lean_ctor_get(v_val_674_, 1);
lean_inc(v_numParams_685_);
v_numIndices_686_ = lean_ctor_get(v_val_674_, 2);
lean_inc(v_numIndices_686_);
v_ctors_687_ = lean_ctor_get(v_val_674_, 4);
lean_inc(v_ctors_687_);
lean_dec_ref(v_val_674_);
v___x_719_ = lean_array_get_size(v_args_676_);
v___x_720_ = lean_nat_add(v_numParams_685_, v_numIndices_686_);
lean_dec(v_numIndices_686_);
v___x_721_ = lean_nat_dec_eq(v___x_719_, v___x_720_);
lean_dec(v___x_720_);
if (v___x_721_ == 0)
{
lean_object* v___x_722_; 
lean_inc_ref(v_type_673_);
v___x_722_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_673_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_, v_a_682_);
if (lean_obj_tag(v___x_722_) == 0)
{
lean_dec_ref_known(v___x_722_, 1);
v___y_689_ = v_a_677_;
v___y_690_ = v_a_678_;
v___y_691_ = v_a_679_;
v___y_692_ = v_a_680_;
v___y_693_ = v_a_681_;
v___y_694_ = v_a_682_;
goto v___jp_688_;
}
else
{
lean_dec(v_ctors_687_);
lean_dec(v_numParams_685_);
lean_dec_ref(v_toConstantVal_684_);
lean_dec_ref(v_args_676_);
lean_dec(v_us_675_);
lean_dec_ref(v_type_673_);
return v___x_722_;
}
}
else
{
v___y_689_ = v_a_677_;
v___y_690_ = v_a_678_;
v___y_691_ = v_a_679_;
v___y_692_ = v_a_680_;
v___y_693_ = v_a_681_;
v___y_694_ = v_a_682_;
goto v___jp_688_;
}
v___jp_688_:
{
lean_object* v_name_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v_params_699_; lean_object* v___x_700_; lean_object* v_key_701_; lean_object* v___x_702_; uint8_t v___x_703_; 
v_name_695_ = lean_ctor_get(v_toConstantVal_684_, 0);
lean_inc(v_name_695_);
lean_dec_ref(v_toConstantVal_684_);
v___x_696_ = lean_unsigned_to_nat(0u);
v___x_697_ = l_Array_toSubarray___redArg(v_args_676_, v___x_696_, v_numParams_685_);
v___x_698_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___closed__0));
v_params_699_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(v___x_697_, v___x_698_);
lean_inc(v_us_675_);
v___x_700_ = l_Lean_Expr_const___override(v_name_695_, v_us_675_);
v_key_701_ = l_Lean_mkAppN(v___x_700_, v_params_699_);
v___x_702_ = lean_st_ref_get(v___y_690_);
v___x_703_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v___x_702_, v_key_701_);
lean_dec(v___x_702_);
if (v___x_703_ == 0)
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_704_ = lean_st_ref_take(v___y_690_);
v___x_705_ = lean_box(0);
v___x_706_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(v___x_704_, v_key_701_, v___x_705_);
v___x_707_ = lean_st_ref_put(v___y_690_, v___x_706_);
v___x_708_ = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_703_, v_type_673_, v_us_675_, v_params_699_, v_ctors_687_, v___x_705_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
lean_dec(v_ctors_687_);
lean_dec_ref(v_params_699_);
lean_dec(v_us_675_);
if (lean_obj_tag(v___x_708_) == 0)
{
lean_object* v___x_710_; uint8_t v_isShared_711_; uint8_t v_isSharedCheck_715_; 
v_isSharedCheck_715_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_715_ == 0)
{
lean_object* v_unused_716_; 
v_unused_716_ = lean_ctor_get(v___x_708_, 0);
lean_dec(v_unused_716_);
v___x_710_ = v___x_708_;
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
else
{
lean_dec(v___x_708_);
v___x_710_ = lean_box(0);
v_isShared_711_ = v_isSharedCheck_715_;
goto v_resetjp_709_;
}
v_resetjp_709_:
{
lean_object* v___x_713_; 
if (v_isShared_711_ == 0)
{
lean_ctor_set(v___x_710_, 0, v___x_705_);
v___x_713_ = v___x_710_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_714_; 
v_reuseFailAlloc_714_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_714_, 0, v___x_705_);
v___x_713_ = v_reuseFailAlloc_714_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
return v___x_713_;
}
}
}
else
{
return v___x_708_;
}
}
else
{
lean_object* v___x_717_; lean_object* v___x_718_; 
lean_dec_ref(v_key_701_);
lean_dec_ref(v_params_699_);
lean_dec(v_ctors_687_);
lean_dec(v_us_675_);
lean_dec_ref(v_type_673_);
v___x_717_ = lean_box(0);
v___x_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
return v___x_718_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(lean_object* v_type_726_, lean_object* v_a_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
lean_object* v_toCold_734_; lean_object* v_currRecDepth_735_; lean_object* v_ref_736_; uint16_t v_optionFlags_737_; uint8_t v_suppressElabErrors_738_; uint8_t v_checkDeprecated_739_; uint8_t v_isRecordingDeps_740_; lean_object* v_maxRecDepth_741_; lean_object* v___f_742_; lean_object* v___x_743_; lean_object* v___x_830_; uint8_t v___x_831_; 
v_toCold_734_ = lean_ctor_get(v_a_731_, 0);
lean_inc_ref(v_toCold_734_);
v_currRecDepth_735_ = lean_ctor_get(v_a_731_, 1);
lean_inc(v_currRecDepth_735_);
v_ref_736_ = lean_ctor_get(v_a_731_, 2);
lean_inc(v_ref_736_);
v_optionFlags_737_ = lean_ctor_get_uint16(v_a_731_, sizeof(void*)*3);
v_suppressElabErrors_738_ = lean_ctor_get_uint8(v_a_731_, sizeof(void*)*3 + 2);
v_checkDeprecated_739_ = lean_ctor_get_uint8(v_a_731_, sizeof(void*)*3 + 3);
v_isRecordingDeps_740_ = lean_ctor_get_uint8(v_a_731_, sizeof(void*)*3 + 4);
lean_dec_ref(v_a_731_);
v_maxRecDepth_741_ = lean_ctor_get(v_toCold_734_, 3);
v___f_742_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__0));
v___x_743_ = l_Lean_instInhabitedExpr;
v___x_830_ = lean_unsigned_to_nat(0u);
v___x_831_ = lean_nat_dec_eq(v_maxRecDepth_741_, v___x_830_);
if (v___x_831_ == 0)
{
uint8_t v___x_832_; 
v___x_832_ = lean_nat_dec_eq(v_currRecDepth_735_, v_maxRecDepth_741_);
if (v___x_832_ == 0)
{
goto v___jp_744_;
}
else
{
lean_object* v___x_833_; 
lean_dec(v_currRecDepth_735_);
lean_dec_ref(v_toCold_734_);
lean_dec_ref(v_type_726_);
v___x_833_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_736_);
return v___x_833_;
}
}
else
{
goto v___jp_744_;
}
v___jp_744_:
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_745_ = lean_unsigned_to_nat(1u);
v___x_746_ = lean_nat_add(v_currRecDepth_735_, v___x_745_);
lean_dec(v_currRecDepth_735_);
v___x_747_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_747_, 0, v_toCold_734_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
lean_ctor_set(v___x_747_, 2, v_ref_736_);
lean_ctor_set_uint16(v___x_747_, sizeof(void*)*3, v_optionFlags_737_);
lean_ctor_set_uint8(v___x_747_, sizeof(void*)*3 + 2, v_suppressElabErrors_738_);
lean_ctor_set_uint8(v___x_747_, sizeof(void*)*3 + 3, v_checkDeprecated_739_);
lean_ctor_set_uint8(v___x_747_, sizeof(void*)*3 + 4, v_isRecordingDeps_740_);
lean_inc_ref(v_type_726_);
v___x_748_ = l_Lean_Meta_isProp(v_type_726_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
if (lean_obj_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_821_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_821_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_821_ == 0)
{
v___x_751_ = v___x_748_;
v_isShared_752_ = v_isSharedCheck_821_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_a_749_);
lean_dec(v___x_748_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_821_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
uint8_t v___x_753_; 
v___x_753_ = lean_unbox(v_a_749_);
if (v___x_753_ == 0)
{
uint8_t v___x_754_; lean_object* v___x_755_; 
lean_del_object(v___x_751_);
v___x_754_ = 1;
lean_inc(v_a_732_);
lean_inc_ref(v___x_747_);
lean_inc(v_a_730_);
lean_inc_ref(v_a_729_);
lean_inc_ref(v_type_726_);
v___x_755_ = lean_whnf(v_type_726_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
if (lean_obj_tag(v___x_755_) == 0)
{
lean_object* v_a_756_; 
v_a_756_ = lean_ctor_get(v___x_755_, 0);
lean_inc(v_a_756_);
lean_dec_ref_known(v___x_755_, 1);
switch(lean_obj_tag(v_a_756_))
{
case 3:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
lean_dec_ref_known(v_a_756_, 1);
lean_dec(v_a_749_);
v___x_757_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2);
v___x_758_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_726_, v___x_757_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_758_;
}
case 7:
{
uint8_t v___x_759_; lean_object* v___x_760_; 
v___x_759_ = lean_unbox(v_a_749_);
lean_dec(v_a_749_);
v___x_760_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_a_756_, v___f_742_, v___x_759_, v___x_754_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
if (lean_obj_tag(v___x_760_) == 0)
{
lean_object* v_a_761_; uint8_t v___x_762_; 
v_a_761_ = lean_ctor_get(v___x_760_, 0);
lean_inc(v_a_761_);
lean_dec_ref_known(v___x_760_, 1);
v___x_762_ = lean_unbox(v_a_761_);
lean_dec(v_a_761_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__4);
v___x_764_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_726_, v___x_763_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_764_;
}
else
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__2);
v___x_766_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_726_, v___x_765_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_766_;
}
}
else
{
lean_object* v_a_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_774_; 
lean_dec_ref_known(v___x_747_, 3);
lean_dec_ref(v_type_726_);
v_a_767_ = lean_ctor_get(v___x_760_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_760_);
if (v_isSharedCheck_774_ == 0)
{
v___x_769_ = v___x_760_;
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_a_767_);
lean_dec(v___x_760_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_774_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_772_; 
if (v_isShared_770_ == 0)
{
v___x_772_ = v___x_769_;
goto v_reusejp_771_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_a_767_);
v___x_772_ = v_reuseFailAlloc_773_;
goto v_reusejp_771_;
}
v_reusejp_771_:
{
return v___x_772_;
}
}
}
}
default: 
{
lean_object* v___x_775_; 
v___x_775_ = l_Lean_Expr_getAppFn(v_a_756_);
switch(lean_obj_tag(v___x_775_))
{
case 1:
{
lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
lean_dec(v_a_756_);
lean_dec(v_a_749_);
v___x_776_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__6);
v___x_777_ = l_Lean_MessageData_ofExpr(v___x_775_);
v___x_778_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_778_, 0, v___x_776_);
lean_ctor_set(v___x_778_, 1, v___x_777_);
v___x_779_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__8);
v___x_780_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_780_, 0, v___x_778_);
lean_ctor_set(v___x_780_, 1, v___x_779_);
v___x_781_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg(v_type_726_, v___x_780_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_781_;
}
case 4:
{
lean_object* v_declName_782_; lean_object* v_us_783_; lean_object* v_nargs_784_; lean_object* v_dummy_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v_env_790_; uint8_t v___x_791_; lean_object* v___x_792_; 
v_declName_782_ = lean_ctor_get(v___x_775_, 0);
lean_inc_n(v_declName_782_, 2);
v_us_783_ = lean_ctor_get(v___x_775_, 1);
lean_inc(v_us_783_);
lean_dec_ref_known(v___x_775_, 2);
v_nargs_784_ = l_Lean_Expr_getAppNumArgs(v_a_756_);
v_dummy_785_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__9);
lean_inc(v_nargs_784_);
v___x_786_ = lean_mk_array(v_nargs_784_, v_dummy_785_);
v___x_787_ = lean_nat_sub(v_nargs_784_, v___x_745_);
lean_dec(v_nargs_784_);
v___x_788_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_a_756_, v___x_786_, v___x_787_);
v___x_789_ = lean_st_ref_get(v_a_732_);
v_env_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc_ref(v_env_790_);
lean_dec(v___x_789_);
v___x_791_ = lean_unbox(v_a_749_);
lean_dec(v_a_749_);
v___x_792_ = l_Lean_Environment_find_x3f(v_env_790_, v_declName_782_, v___x_791_);
if (lean_obj_tag(v___x_792_) == 1)
{
lean_object* v_val_793_; 
v_val_793_ = lean_ctor_get(v___x_792_, 0);
lean_inc(v_val_793_);
lean_dec_ref_known(v___x_792_, 1);
switch(lean_obj_tag(v_val_793_))
{
case 5:
{
lean_object* v_val_794_; lean_object* v___x_795_; 
lean_dec(v_declName_782_);
v_val_794_ = lean_ctor_get(v_val_793_, 0);
lean_inc_ref(v_val_794_);
lean_dec_ref_known(v_val_793_, 1);
v___x_795_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(v_type_726_, v_val_794_, v_us_783_, v___x_788_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_795_;
}
case 4:
{
lean_object* v___x_796_; uint8_t v___x_797_; 
lean_dec_ref_known(v_val_793_, 1);
lean_dec(v_us_783_);
v___x_796_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___closed__11));
v___x_797_ = lean_name_eq(v_declName_782_, v___x_796_);
lean_dec(v_declName_782_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; 
lean_dec_ref(v___x_788_);
v___x_798_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_798_;
}
else
{
lean_object* v___x_799_; lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_799_ = lean_array_get_size(v___x_788_);
v___x_800_ = lean_unsigned_to_nat(2u);
v___x_801_ = lean_nat_dec_eq(v___x_799_, v___x_800_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; 
lean_dec_ref(v___x_788_);
v___x_802_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_802_;
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; 
lean_dec_ref(v_type_726_);
v___x_803_ = lean_unsigned_to_nat(0u);
v___x_804_ = lean_array_get(v___x_743_, v___x_788_, v___x_803_);
lean_dec_ref(v___x_788_);
v_type_726_ = v___x_804_;
v_a_731_ = v___x_747_;
goto _start;
}
}
}
default: 
{
lean_object* v___x_806_; 
lean_dec(v_val_793_);
lean_dec_ref(v___x_788_);
lean_dec(v_us_783_);
lean_dec(v_declName_782_);
v___x_806_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_806_;
}
}
}
else
{
lean_object* v___x_807_; 
lean_dec(v___x_792_);
lean_dec_ref(v___x_788_);
lean_dec(v_us_783_);
lean_dec(v_declName_782_);
v___x_807_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_807_;
}
}
default: 
{
lean_object* v___x_808_; 
lean_dec_ref(v___x_775_);
lean_dec(v_a_756_);
lean_dec(v_a_749_);
v___x_808_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_throwStuck(v_type_726_, v_a_727_, v_a_728_, v_a_729_, v_a_730_, v___x_747_, v_a_732_);
lean_dec_ref_known(v___x_747_, 3);
return v___x_808_;
}
}
}
}
}
else
{
lean_object* v_a_809_; lean_object* v___x_811_; uint8_t v_isShared_812_; uint8_t v_isSharedCheck_816_; 
lean_dec(v_a_749_);
lean_dec_ref_known(v___x_747_, 3);
lean_dec_ref(v_type_726_);
v_a_809_ = lean_ctor_get(v___x_755_, 0);
v_isSharedCheck_816_ = !lean_is_exclusive(v___x_755_);
if (v_isSharedCheck_816_ == 0)
{
v___x_811_ = v___x_755_;
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
else
{
lean_inc(v_a_809_);
lean_dec(v___x_755_);
v___x_811_ = lean_box(0);
v_isShared_812_ = v_isSharedCheck_816_;
goto v_resetjp_810_;
}
v_resetjp_810_:
{
lean_object* v___x_814_; 
if (v_isShared_812_ == 0)
{
v___x_814_ = v___x_811_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_809_);
v___x_814_ = v_reuseFailAlloc_815_;
goto v_reusejp_813_;
}
v_reusejp_813_:
{
return v___x_814_;
}
}
}
}
else
{
lean_object* v___x_817_; lean_object* v___x_819_; 
lean_dec(v_a_749_);
lean_dec_ref_known(v___x_747_, 3);
lean_dec_ref(v_type_726_);
v___x_817_ = lean_box(0);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v___x_817_);
v___x_819_ = v___x_751_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_820_; 
v_reuseFailAlloc_820_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_820_, 0, v___x_817_);
v___x_819_ = v_reuseFailAlloc_820_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
return v___x_819_;
}
}
}
}
else
{
lean_object* v_a_822_; lean_object* v___x_824_; uint8_t v_isShared_825_; uint8_t v_isSharedCheck_829_; 
lean_dec_ref_known(v___x_747_, 3);
lean_dec_ref(v_type_726_);
v_a_822_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_829_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_829_ == 0)
{
v___x_824_ = v___x_748_;
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
else
{
lean_inc(v_a_822_);
lean_dec(v___x_748_);
v___x_824_ = lean_box(0);
v_isShared_825_ = v_isSharedCheck_829_;
goto v_resetjp_823_;
}
v_resetjp_823_:
{
lean_object* v___x_827_; 
if (v_isShared_825_ == 0)
{
v___x_827_ = v___x_824_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_a_822_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1(void){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__0));
v___x_836_ = l_Lean_stringToMessageData(v___x_835_);
return v___x_836_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_838_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__2));
v___x_839_ = l_Lean_stringToMessageData(v___x_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(lean_object* v_a_840_, lean_object* v_as_841_, size_t v_sz_842_, size_t v_i_843_, lean_object* v_b_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
uint8_t v___x_852_; 
v___x_852_ = lean_usize_dec_lt(v_i_843_, v_sz_842_);
if (v___x_852_ == 0)
{
lean_object* v___x_853_; 
lean_dec(v_a_840_);
v___x_853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_853_, 0, v_b_844_);
return v___x_853_;
}
else
{
lean_object* v_start_854_; lean_object* v_stop_855_; lean_object* v_step_856_; uint8_t v___x_857_; 
v_start_854_ = lean_ctor_get(v_b_844_, 0);
v_stop_855_ = lean_ctor_get(v_b_844_, 1);
v_step_856_ = lean_ctor_get(v_b_844_, 2);
v___x_857_ = lean_nat_dec_lt(v_start_854_, v_stop_855_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; 
lean_dec(v_a_840_);
v___x_858_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_858_, 0, v_b_844_);
return v___x_858_;
}
else
{
lean_object* v___x_860_; uint8_t v_isShared_861_; uint8_t v_isSharedCheck_917_; 
lean_inc(v_step_856_);
lean_inc(v_stop_855_);
lean_inc(v_start_854_);
v_isSharedCheck_917_ = !lean_is_exclusive(v_b_844_);
if (v_isSharedCheck_917_ == 0)
{
lean_object* v_unused_918_; lean_object* v_unused_919_; lean_object* v_unused_920_; 
v_unused_918_ = lean_ctor_get(v_b_844_, 2);
lean_dec(v_unused_918_);
v_unused_919_ = lean_ctor_get(v_b_844_, 1);
lean_dec(v_unused_919_);
v_unused_920_ = lean_ctor_get(v_b_844_, 0);
lean_dec(v_unused_920_);
v___x_860_ = v_b_844_;
v_isShared_861_ = v_isSharedCheck_917_;
goto v_resetjp_859_;
}
else
{
lean_dec(v_b_844_);
v___x_860_ = lean_box(0);
v_isShared_861_ = v_isSharedCheck_917_;
goto v_resetjp_859_;
}
v_resetjp_859_:
{
lean_object* v_a_862_; lean_object* v___x_863_; lean_object* v___x_865_; 
v_a_862_ = lean_array_uget_borrowed(v_as_841_, v_i_843_);
v___x_863_ = lean_nat_add(v_start_854_, v_step_856_);
if (v_isShared_861_ == 0)
{
lean_ctor_set(v___x_860_, 0, v___x_863_);
v___x_865_ = v___x_860_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_863_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v_stop_855_);
lean_ctor_set(v_reuseFailAlloc_916_, 2, v_step_856_);
v___x_865_ = v_reuseFailAlloc_916_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = l_Lean_Expr_fvarId_x21(v_a_862_);
v___x_867_ = l_Lean_FVarId_getUserName___redArg(v___x_866_, v___y_847_, v___y_849_, v___y_850_);
if (lean_obj_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; lean_object* v___y_870_; uint8_t v___x_897_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_897_ = l_Lean_Name_hasMacroScopes(v_a_868_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; 
lean_dec(v_start_854_);
v___x_898_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__1);
v___x_899_ = l_Lean_MessageData_ofName(v_a_868_);
v___x_900_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16, &l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16_once, _init_l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_throwUnsupported___redArg___closed__16);
v___x_902_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___y_870_ = v___x_902_;
goto v___jp_869_;
}
else
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
lean_dec(v_a_868_);
v___x_903_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___closed__3);
v___x_904_ = l_Nat_reprFast(v_start_854_);
lean_dec(v_start_854_);
v___x_905_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_905_, 0, v___x_904_);
v___x_906_ = l_Lean_MessageData_ofFormat(v___x_905_);
v___x_907_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_903_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___y_870_ = v___x_907_;
goto v___jp_869_;
}
v___jp_869_:
{
lean_object* v_rootType_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v_rootType_871_ = lean_ctor_get(v___y_845_, 0);
lean_inc(v_a_840_);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v_a_840_);
lean_ctor_set(v___x_872_, 1, v___y_870_);
v___x_873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_873_, 0, v___x_872_);
lean_inc_ref(v_rootType_871_);
v___x_874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_874_, 0, v_rootType_871_);
lean_ctor_set(v___x_874_, 1, v___x_873_);
lean_inc(v___y_850_);
lean_inc_ref(v___y_849_);
lean_inc(v___y_848_);
lean_inc_ref(v___y_847_);
lean_inc(v_a_862_);
v___x_875_ = lean_infer_type(v_a_862_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
if (lean_obj_tag(v___x_875_) == 0)
{
lean_object* v_a_876_; lean_object* v___x_877_; 
v_a_876_ = lean_ctor_get(v___x_875_, 0);
lean_inc(v_a_876_);
lean_dec_ref_known(v___x_875_, 1);
lean_inc_ref(v___y_849_);
v___x_877_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_a_876_, v___x_874_, v___y_846_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
lean_dec_ref_known(v___x_874_, 2);
if (lean_obj_tag(v___x_877_) == 0)
{
size_t v___x_878_; size_t v___x_879_; 
lean_dec_ref_known(v___x_877_, 1);
v___x_878_ = ((size_t)1ULL);
v___x_879_ = lean_usize_add(v_i_843_, v___x_878_);
v_i_843_ = v___x_879_;
v_b_844_ = v___x_865_;
goto _start;
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec_ref(v___x_865_);
lean_dec(v_a_840_);
v_a_881_ = lean_ctor_get(v___x_877_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_877_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_877_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_877_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_881_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
lean_dec_ref_known(v___x_874_, 2);
lean_dec_ref(v___x_865_);
lean_dec(v_a_840_);
v_a_889_ = lean_ctor_get(v___x_875_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_875_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_875_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_875_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
}
else
{
lean_object* v_a_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_915_; 
lean_dec_ref(v___x_865_);
lean_dec(v_start_854_);
lean_dec(v_a_840_);
v_a_908_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_915_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_915_ == 0)
{
v___x_910_ = v___x_867_;
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_a_908_);
lean_dec(v___x_867_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_915_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_914_; 
v_reuseFailAlloc_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_914_, 0, v_a_908_);
v___x_913_ = v_reuseFailAlloc_914_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
return v___x_913_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___lam__0(lean_object* v_head_921_, lean_object* v___x_922_, lean_object* v_fields_923_, lean_object* v_x_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; size_t v_sz_936_; size_t v___x_937_; lean_object* v___x_938_; 
v___x_932_ = lean_unsigned_to_nat(1u);
v___x_933_ = lean_array_get_size(v_fields_923_);
v___x_934_ = lean_nat_add(v___x_933_, v___x_932_);
v___x_935_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_935_, 0, v___x_932_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
lean_ctor_set(v___x_935_, 2, v___x_932_);
v_sz_936_ = lean_array_size(v_fields_923_);
v___x_937_ = ((size_t)0ULL);
v___x_938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(v_head_921_, v_fields_923_, v_sz_936_, v___x_937_, v___x_935_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_);
if (lean_obj_tag(v___x_938_) == 0)
{
lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_945_; 
v_isSharedCheck_945_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_945_ == 0)
{
lean_object* v_unused_946_; 
v_unused_946_ = lean_ctor_get(v___x_938_, 0);
lean_dec(v_unused_946_);
v___x_940_ = v___x_938_;
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
else
{
lean_dec(v___x_938_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_945_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_943_; 
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 0, v___x_922_);
v___x_943_ = v___x_940_;
goto v_reusejp_942_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v___x_922_);
v___x_943_ = v_reuseFailAlloc_944_;
goto v_reusejp_942_;
}
v_reusejp_942_:
{
return v___x_943_;
}
}
}
else
{
lean_object* v_a_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_954_; 
v_a_947_ = lean_ctor_get(v___x_938_, 0);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_938_);
if (v_isSharedCheck_954_ == 0)
{
v___x_949_ = v___x_938_;
v_isShared_950_ = v_isSharedCheck_954_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_a_947_);
lean_dec(v___x_938_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive___boxed(lean_object* v_type_955_, lean_object* v_val_956_, lean_object* v_us_957_, lean_object* v_args_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_){
_start:
{
lean_object* v_res_966_; 
v_res_966_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive(v_type_955_, v_val_956_, v_us_957_, v_args_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_);
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
lean_dec(v_a_960_);
lean_dec_ref(v_a_959_);
return v_res_966_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg___boxed(lean_object* v___x_967_, lean_object* v_type_968_, lean_object* v_us_969_, lean_object* v_params_970_, lean_object* v_as_x27_971_, lean_object* v_b_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
uint8_t v___x_22587__boxed_980_; lean_object* v_res_981_; 
v___x_22587__boxed_980_ = lean_unbox(v___x_967_);
v_res_981_ = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_22587__boxed_980_, v_type_968_, v_us_969_, v_params_970_, v_as_x27_971_, v_b_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v_as_x27_971_);
lean_dec_ref(v_params_970_);
lean_dec(v_us_969_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3___boxed(lean_object* v_a_982_, lean_object* v_as_983_, lean_object* v_sz_984_, lean_object* v_i_985_, lean_object* v_b_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_){
_start:
{
size_t v_sz_boxed_994_; size_t v_i_boxed_995_; lean_object* v_res_996_; 
v_sz_boxed_994_ = lean_unbox_usize(v_sz_984_);
lean_dec(v_sz_984_);
v_i_boxed_995_ = lean_unbox_usize(v_i_985_);
lean_dec(v_i_985_);
v_res_996_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__3(v_a_982_, v_as_983_, v_sz_boxed_994_, v_i_boxed_995_, v_b_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec_ref(v_as_983_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check___boxed(lean_object* v_type_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_){
_start:
{
lean_object* v_res_1005_; 
v_res_1005_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_type_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_);
lean_dec(v_a_1003_);
lean_dec(v_a_1001_);
lean_dec_ref(v_a_1000_);
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(lean_object* v_00_u03b1_1006_, lean_object* v_type_1007_, lean_object* v_k_1008_, uint8_t v_cleanupAnnotations_1009_, uint8_t v_whnfType_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v___x_1018_; 
v___x_1018_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___redArg(v_type_1007_, v_k_1008_, v_cleanupAnnotations_1009_, v_whnfType_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
return v___x_1018_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7___boxed(lean_object* v_00_u03b1_1019_, lean_object* v_type_1020_, lean_object* v_k_1021_, lean_object* v_cleanupAnnotations_1022_, lean_object* v_whnfType_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1031_; uint8_t v_whnfType_boxed_1032_; lean_object* v_res_1033_; 
v_cleanupAnnotations_boxed_1031_ = lean_unbox(v_cleanupAnnotations_1022_);
v_whnfType_boxed_1032_ = lean_unbox(v_whnfType_1023_);
v_res_1033_ = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__7(v_00_u03b1_1019_, v_type_1020_, v_k_1021_, v_cleanupAnnotations_boxed_1031_, v_whnfType_boxed_1032_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(lean_object* v_00_u03b1_1034_, lean_object* v_ref_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v___x_1043_; 
v___x_1043_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___redArg(v_ref_1035_);
return v___x_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8___boxed(lean_object* v_00_u03b1_1044_, lean_object* v_ref_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_spec__8(v_00_u03b1_1044_, v_ref_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0(lean_object* v_inst_1054_, lean_object* v_R_1055_, lean_object* v_a_1056_, lean_object* v_b_1057_){
_start:
{
lean_object* v___x_1058_; 
v___x_1058_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__0___redArg(v_a_1056_, v_b_1057_);
return v___x_1058_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(lean_object* v_00_u03b2_1059_, lean_object* v_m_1060_, lean_object* v_a_1061_){
_start:
{
uint8_t v___x_1062_; 
v___x_1062_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___redArg(v_m_1060_, v_a_1061_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1___boxed(lean_object* v_00_u03b2_1063_, lean_object* v_m_1064_, lean_object* v_a_1065_){
_start:
{
uint8_t v_res_1066_; lean_object* v_r_1067_; 
v_res_1066_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1(v_00_u03b2_1063_, v_m_1064_, v_a_1065_);
lean_dec_ref(v_a_1065_);
lean_dec_ref(v_m_1064_);
v_r_1067_ = lean_box(v_res_1066_);
return v_r_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2(lean_object* v_00_u03b2_1068_, lean_object* v_m_1069_, lean_object* v_a_1070_, lean_object* v_b_1071_){
_start:
{
lean_object* v___x_1072_; 
v___x_1072_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2___redArg(v_m_1069_, v_a_1070_, v_b_1071_);
return v___x_1072_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(uint8_t v___x_1073_, lean_object* v_type_1074_, lean_object* v_us_1075_, lean_object* v_params_1076_, lean_object* v_as_1077_, lean_object* v_as_x27_1078_, lean_object* v_b_1079_, lean_object* v_a_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v___x_1088_; 
v___x_1088_ = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___redArg(v___x_1073_, v_type_1074_, v_us_1075_, v_params_1076_, v_as_x27_1078_, v_b_1079_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5___boxed(lean_object* v___x_1089_, lean_object* v_type_1090_, lean_object* v_us_1091_, lean_object* v_params_1092_, lean_object* v_as_1093_, lean_object* v_as_x27_1094_, lean_object* v_b_1095_, lean_object* v_a_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
uint8_t v___x_23241__boxed_1104_; lean_object* v_res_1105_; 
v___x_23241__boxed_1104_ = lean_unbox(v___x_1089_);
v_res_1105_ = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__5(v___x_23241__boxed_1104_, v_type_1090_, v_us_1091_, v_params_1092_, v_as_1093_, v_as_x27_1094_, v_b_1095_, v_a_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v_as_x27_1094_);
lean_dec(v_as_1093_);
lean_dec_ref(v_params_1092_);
lean_dec(v_us_1091_);
return v_res_1105_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(lean_object* v_00_u03b2_1106_, lean_object* v_a_1107_, lean_object* v_x_1108_){
_start:
{
uint8_t v___x_1109_; 
v___x_1109_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___redArg(v_a_1107_, v_x_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1110_, lean_object* v_a_1111_, lean_object* v_x_1112_){
_start:
{
uint8_t v_res_1113_; lean_object* v_r_1114_; 
v_res_1113_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__1_spec__1(v_00_u03b2_1110_, v_a_1111_, v_x_1112_);
lean_dec(v_x_1112_);
lean_dec_ref(v_a_1111_);
v_r_1114_ = lean_box(v_res_1113_);
return v_r_1114_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3(lean_object* v_00_u03b2_1115_, lean_object* v_data_1116_){
_start:
{
lean_object* v___x_1117_; 
v___x_1117_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3___redArg(v_data_1116_);
return v___x_1117_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8(lean_object* v_00_u03b2_1118_, lean_object* v_i_1119_, lean_object* v_source_1120_, lean_object* v_target_1121_){
_start:
{
lean_object* v___x_1122_; 
v___x_1122_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8___redArg(v_i_1119_, v_source_1120_, v_target_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11(lean_object* v_00_u03b2_1123_, lean_object* v_x_1124_, lean_object* v_x_1125_){
_start:
{
lean_object* v___x_1126_; 
v___x_1126_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check_checkInductive_spec__2_spec__3_spec__8_spec__11___redArg(v_x_1124_, v_x_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(lean_object* v___x_1127_, lean_object* v_type_1128_, lean_object* v___x_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = lean_st_mk_ref(v___x_1127_);
v___x_1136_ = l___private_Lean_Compiler_LCNF_WithPtrEq_0__Lean_Compiler_LCNF_WithPtrEq_check(v_type_1128_, v___x_1129_, v___x_1135_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_);
if (lean_obj_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; lean_object* v___x_1139_; uint8_t v_isShared_1140_; uint8_t v_isSharedCheck_1145_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
v_isSharedCheck_1145_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1145_ == 0)
{
v___x_1139_ = v___x_1136_;
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
else
{
lean_inc(v_a_1137_);
lean_dec(v___x_1136_);
v___x_1139_ = lean_box(0);
v_isShared_1140_ = v_isSharedCheck_1145_;
goto v_resetjp_1138_;
}
v_resetjp_1138_:
{
lean_object* v___x_1141_; lean_object* v___x_1143_; 
v___x_1141_ = lean_st_ref_get(v___x_1135_);
lean_dec(v___x_1135_);
lean_dec(v___x_1141_);
if (v_isShared_1140_ == 0)
{
v___x_1143_ = v___x_1139_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_a_1137_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
else
{
lean_dec(v___x_1135_);
return v___x_1136_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0___boxed(lean_object* v___x_1146_, lean_object* v_type_1147_, lean_object* v___x_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1146_, v_type_1147_, v___x_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_);
lean_dec(v___y_1152_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec_ref(v___x_1148_);
return v_res_1154_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0(void){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; 
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_unsigned_to_nat(16u);
v___x_1157_ = lean_mk_array(v___x_1156_, v___x_1155_);
return v___x_1157_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1(void){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; 
v___x_1158_ = lean_obj_once(&l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0, &l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0_once, _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__0);
v___x_1159_ = lean_unsigned_to_nat(0u);
v___x_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1160_, 0, v___x_1159_);
lean_ctor_set(v___x_1160_, 1, v___x_1158_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType(lean_object* v_type_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v___y_1168_; lean_object* v___x_1185_; uint8_t v_transparency_1186_; uint8_t v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; uint8_t v___x_1191_; 
v___x_1185_ = l_Lean_Meta_Context_config(v_a_1162_);
v_transparency_1186_ = lean_ctor_get_uint8(v___x_1185_, 9);
lean_dec_ref(v___x_1185_);
v___x_1187_ = 0;
v___x_1188_ = lean_box(0);
lean_inc_ref(v_type_1161_);
v___x_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1189_, 0, v_type_1161_);
lean_ctor_set(v___x_1189_, 1, v___x_1188_);
v___x_1190_ = lean_obj_once(&l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1, &l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1_once, _init_l_Lean_Compiler_LCNF_checkWithPtrEqType___closed__1);
v___x_1191_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1186_, v___x_1187_);
if (v___x_1191_ == 0)
{
lean_object* v_keyedConfig_1192_; uint8_t v_trackZetaDelta_1193_; lean_object* v_zetaDeltaSet_1194_; lean_object* v_lctx_1195_; lean_object* v_localInstances_1196_; lean_object* v_defEqCtx_x3f_1197_; lean_object* v_synthPendingDepth_1198_; lean_object* v_customCanUnfoldPredicate_x3f_1199_; uint8_t v_univApprox_1200_; uint8_t v_inTypeClassResolution_1201_; uint8_t v_cacheInferType_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v_keyedConfig_1192_ = lean_ctor_get(v_a_1162_, 0);
v_trackZetaDelta_1193_ = lean_ctor_get_uint8(v_a_1162_, sizeof(void*)*7);
v_zetaDeltaSet_1194_ = lean_ctor_get(v_a_1162_, 1);
v_lctx_1195_ = lean_ctor_get(v_a_1162_, 2);
v_localInstances_1196_ = lean_ctor_get(v_a_1162_, 3);
v_defEqCtx_x3f_1197_ = lean_ctor_get(v_a_1162_, 4);
v_synthPendingDepth_1198_ = lean_ctor_get(v_a_1162_, 5);
v_customCanUnfoldPredicate_x3f_1199_ = lean_ctor_get(v_a_1162_, 6);
v_univApprox_1200_ = lean_ctor_get_uint8(v_a_1162_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1201_ = lean_ctor_get_uint8(v_a_1162_, sizeof(void*)*7 + 2);
v_cacheInferType_1202_ = lean_ctor_get_uint8(v_a_1162_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1192_);
v___x_1203_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1187_, v_keyedConfig_1192_);
lean_inc(v_customCanUnfoldPredicate_x3f_1199_);
lean_inc(v_synthPendingDepth_1198_);
lean_inc(v_defEqCtx_x3f_1197_);
lean_inc_ref(v_localInstances_1196_);
lean_inc_ref(v_lctx_1195_);
lean_inc(v_zetaDeltaSet_1194_);
v___x_1204_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1204_, 0, v___x_1203_);
lean_ctor_set(v___x_1204_, 1, v_zetaDeltaSet_1194_);
lean_ctor_set(v___x_1204_, 2, v_lctx_1195_);
lean_ctor_set(v___x_1204_, 3, v_localInstances_1196_);
lean_ctor_set(v___x_1204_, 4, v_defEqCtx_x3f_1197_);
lean_ctor_set(v___x_1204_, 5, v_synthPendingDepth_1198_);
lean_ctor_set(v___x_1204_, 6, v_customCanUnfoldPredicate_x3f_1199_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*7, v_trackZetaDelta_1193_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*7 + 1, v_univApprox_1200_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1201_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*7 + 3, v_cacheInferType_1202_);
lean_inc_ref(v_a_1164_);
v___x_1205_ = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1190_, v_type_1161_, v___x_1189_, v___x_1204_, v_a_1163_, v_a_1164_, v_a_1165_);
lean_dec_ref_known(v___x_1204_, 7);
lean_dec_ref_known(v___x_1189_, 2);
v___y_1168_ = v___x_1205_;
goto v___jp_1167_;
}
else
{
lean_object* v___x_1206_; 
lean_inc_ref(v_a_1164_);
v___x_1206_ = l_Lean_Compiler_LCNF_checkWithPtrEqType___lam__0(v___x_1190_, v_type_1161_, v___x_1189_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_);
lean_dec_ref_known(v___x_1189_, 2);
v___y_1168_ = v___x_1206_;
goto v___jp_1167_;
}
v___jp_1167_:
{
if (lean_obj_tag(v___y_1168_) == 0)
{
lean_object* v_a_1169_; lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1176_; 
v_a_1169_ = lean_ctor_get(v___y_1168_, 0);
v_isSharedCheck_1176_ = !lean_is_exclusive(v___y_1168_);
if (v_isSharedCheck_1176_ == 0)
{
v___x_1171_ = v___y_1168_;
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
else
{
lean_inc(v_a_1169_);
lean_dec(v___y_1168_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1176_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1174_; 
if (v_isShared_1172_ == 0)
{
v___x_1174_ = v___x_1171_;
goto v_reusejp_1173_;
}
else
{
lean_object* v_reuseFailAlloc_1175_; 
v_reuseFailAlloc_1175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1175_, 0, v_a_1169_);
v___x_1174_ = v_reuseFailAlloc_1175_;
goto v_reusejp_1173_;
}
v_reusejp_1173_:
{
return v___x_1174_;
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
v_a_1177_ = lean_ctor_get(v___y_1168_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___y_1168_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___y_1168_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___y_1168_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_a_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_checkWithPtrEqType___boxed(lean_object* v_type_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_){
_start:
{
lean_object* v_res_1213_; 
v_res_1213_ = l_Lean_Compiler_LCNF_checkWithPtrEqType(v_type_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
return v_res_1213_;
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
