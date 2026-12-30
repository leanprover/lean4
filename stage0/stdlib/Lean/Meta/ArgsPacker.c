// Lean compiler output
// Module: Lean.Meta.ArgsPacker
// Imports: public import Lean.Meta.AppBuilder public import Lean.Meta.PProdN public import Lean.Meta.ArgsPacker.Basic import Init.Omega import Init.While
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
struct lean_results_1 l_Lean_Meta_PProdN_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PSigma"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_packType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_packType___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_packType___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_packType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_packType___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_packType___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Unary_packType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Unary_packType___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_packType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_packType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Lean.Meta.ArgsPacker"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Meta.ArgsPacker.0.Lean.Meta.ArgsPacker.Unary.pack.go"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "assertion violation: type.isAppOfArity ``PSigma 2\n      "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3;
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 38, .m_data = "assertion violation: β.isLambda\n      "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5;
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(248, 249, 30, 71, 49, 108, 60, 175)}};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_pack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_pack___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_pack___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_pack___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_pack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_pack___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_pack___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_pack___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_pack___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Unary_pack___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Unary_pack___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_pack(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_pack___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_unpack(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_unpack___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Meta.ArgsPacker.Unary.uncurryType"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "assertion violation: xs.size = varNames.size\n      "};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2;
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__3_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "ArgsPacker.Binary.casesOn: Expected PSigma type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__2 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(225, 129, 3, 119, 45, 252, 168, 83)}};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.ArgsPacker.Unary.uncurry"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__1_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__1_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "curryType: Expected PSigma type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "curryType: Expected forall type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "curryPSigma: Expected PSigma type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "curryPSigma: expected forall type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PSum"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_packType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_packType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Mutual.unpackType: Expected PSum type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.ArgsPacker.Mutual.pack"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__0_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: args.size == 2\n    "};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2;
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inr"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__3 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__3_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__3_value),LEAN_SCALAR_PTR_LITERAL(201, 156, 94, 164, 220, 114, 107, 70)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inl"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__5 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__5_value;
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__5_value),LEAN_SCALAR_PTR_LITERAL(14, 217, 178, 28, 107, 212, 157, 131)}};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_unpack(lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_packType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0_value_aux_0),((lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 115, 173, 38, 27, 113, 160, 8)}};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: xType.isAppOfArity ``PSum 2\n    "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "_private.Lean.Meta.ArgsPacker.0.Lean.Meta.ArgsPacker.Mutual.mkCodomain.go"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_mkCodomain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Mutual.uncurryType: Expected forall type, got "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "Mutual.uncurryTypeND: Expected equal codomains, but got "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " and "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "Mutual.uncurryTypeND: Expected non-dependent types, got "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Mutual.casesOn: Expected PSum type, got "};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__0 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Mutual.casesOn: no alternatives"};
static const lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__2 = (const lean_object*)&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Meta.ArgsPacker.Mutual.uncurryWithType"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Lean.Meta.ArgsPacker.Mutual.uncurryND"};
static const lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryND(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_curryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_curryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_numFuncs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_numFuncs___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_arities(lean_object*);
static lean_once_cell_t l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0;
LEAN_EXPORT uint8_t l_Lean_Meta_ArgsPacker_onlyOneUnary(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_onlyOneUnary___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_pack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.ArgsPacker.pack"};
static const lean_object* l_Lean_Meta_ArgsPacker_pack___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_pack___closed__0_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_pack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "assertion violation: fidx < argsPacker.numFuncs\n  "};
static const lean_object* l_Lean_Meta_ArgsPacker_pack___closed__1 = (const lean_object*)&l_Lean_Meta_ArgsPacker_pack___closed__1_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_pack___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_pack___closed__2;
static const lean_string_object l_Lean_Meta_ArgsPacker_pack___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "assertion violation: args.size == argsPacker.varNamess[fidx]!.size\n  "};
static const lean_object* l_Lean_Meta_ArgsPacker_pack___closed__3 = (const lean_object*)&l_Lean_Meta_ArgsPacker_pack___closed__3_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_pack___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_pack___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_pack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_pack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_unpack(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_unpack___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryWithType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryWithType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryND(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryND___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryProj___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryProj___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_curryProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "curryProj: index out of range"};
static const lean_object* l_Lean_Meta_ArgsPacker_curryProj___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_curryProj___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_curryProj___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_curryProj___closed__1;
static const lean_string_object l_Lean_Meta_ArgsPacker_curryProj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.ArgsPacker.curryProj"};
static const lean_object* l_Lean_Meta_ArgsPacker_curryProj___closed__2 = (const lean_object*)&l_Lean_Meta_ArgsPacker_curryProj___closed__2_value;
static const lean_string_object l_Lean_Meta_ArgsPacker_curryProj___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "curryProj: expected forall type, got {}"};
static const lean_object* l_Lean_Meta_ArgsPacker_curryProj___closed__3 = (const lean_object*)&l_Lean_Meta_ArgsPacker_curryProj___closed__3_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_curryProj___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_curryProj___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_ArgsPacker_curry___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_curry___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "curryParam: unexpected packed motive, not a forall"};
static const lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1;
static const lean_string_object l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "curryParam: expected forall, got "};
static const lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0(lean_object* v___x_4_, lean_object* v_as_5_, size_t v_sz_6_, size_t v_i_7_, lean_object* v_b_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
uint8_t v___x_14_; 
v___x_14_ = lean_usize_dec_lt(v_i_7_, v_sz_6_);
if (v___x_14_ == 0)
{
uint8_t v_tag_15_; 
v_tag_15_ = 0;
struct lean_results_1 _res = {v_b_8_, v_tag_15_};
return _res;
}
else
{
lean_object* v___x_16_; uint8_t v___x_17_; lean_object* v_a_18_; lean_object* v___x_19_; 
v___x_16_ = lean_unsigned_to_nat(0u);
v___x_17_ = lean_nat_dec_eq(v___x_4_, v___x_16_);
v_a_18_ = lean_array_uget_borrowed(v_as_5_, v_i_7_);
lean_inc(v_a_18_);
v___x_19_ = lean_infer_type(v_a_18_, v___y_9_, v___y_10_, v___y_11_, v___y_12_);
if (lean_ptr_tag(v___x_19_) == 0)
{
lean_object* v_a_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_45_; 
v_a_20_ = lean_ctor_get(v___x_19_, 0);
v_isSharedCheck_45_ = !lean_is_exclusive(v___x_19_);
if (v_isSharedCheck_45_ == 0)
{
v___x_22_ = v___x_19_;
v_isShared_23_ = v_isSharedCheck_45_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_a_20_);
lean_dec(v___x_19_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_45_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; uint8_t v___x_27_; lean_object* v___y_28_; uint8_t v___y_29_; 
v___x_24_ = lean_unsigned_to_nat(1u);
v___x_25_ = lean_mk_empty_array_with_capacity(v___x_24_);
lean_inc(v_a_18_);
v___x_26_ = lean_array_push(v___x_25_, v_a_18_);
v___x_27_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_26_, v_b_8_, v___x_17_, v___x_14_, v___x_17_, v___x_14_, v___x_27_, v___y_9_, v___y_10_, v___y_11_, v___y_12_);
v___y_28_ = _res.v0;
v___y_29_ = _res.v1;
}
lean_dec_ref(v___x_26_);
if (v___y_29_ == 0)
{
lean_object* v___x_30_; lean_object* v___x_32_; 
v___x_30_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
if (v_isShared_23_ == 0)
{
lean_ctor_set_tag(v___x_22_, 1);
v___x_32_ = v___x_22_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v_a_20_);
v___x_32_ = v_reuseFailAlloc_44_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___y_38_; uint8_t v___y_39_; 
v___x_33_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_33_, 0, v___y_28_);
v___x_34_ = lean_unsigned_to_nat(2u);
v___x_35_ = lean_mk_empty_array_with_capacity(v___x_34_);
v___x_36_ = lean_array_push(v___x_35_, v___x_32_);
v___x_37_ = lean_array_push(v___x_36_, v___x_33_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_30_, v___x_37_, v___y_9_, v___y_10_, v___y_11_, v___y_12_);
v___y_38_ = _res.v0;
v___y_39_ = _res.v1;
}
if (v___y_39_ == 0)
{
size_t v___x_40_; size_t v___x_41_; 
v___x_40_ = ((size_t)1ULL);
v___x_41_ = lean_usize_add(v_i_7_, v___x_40_);
v_i_7_ = v___x_41_;
v_b_8_ = v___y_38_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_38_, v___y_39_};
return _res;
}
}
}
else
{
lean_del_object(v___x_22_);
lean_dec(v_a_20_);
struct lean_results_1 _res = {v___y_28_, v___y_29_};
return _res;
}
}
}
else
{
lean_dec_ref(v_b_8_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_19_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_19_);
lean_dec_ref(v___x_19_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___boxed(lean_object* v___x_46_, lean_object* v_as_47_, lean_object* v_sz_48_, lean_object* v_i_49_, lean_object* v_b_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
size_t v_sz_boxed_56_; size_t v_i_boxed_57_; lean_object* v_res_58_; 
v_sz_boxed_56_ = lean_unbox_usize(v_sz_48_);
lean_dec(v_sz_48_);
v_i_boxed_57_ = lean_unbox_usize(v_i_49_);
lean_dec(v_i_49_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0(v___x_46_, v_as_47_, v_sz_boxed_56_, v_i_boxed_57_, v_b_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
lean_dec_ref(v_as_47_);
lean_dec(v___x_46_);
return v_res_58_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Unary_packType___closed__2(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_box(0);
v___x_63_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_packType___closed__1));
v___x_64_ = l_Lean_mkConst(v___x_63_, v___x_62_);
return v___x_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_packType(lean_object* v_xs_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = lean_array_get_size(v_xs_65_);
v___x_72_ = lean_unsigned_to_nat(0u);
v___x_73_ = lean_nat_dec_eq(v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_74_ = l_Lean_instInhabitedExpr;
v___x_75_ = lean_unsigned_to_nat(1u);
v___x_76_ = lean_nat_sub(v___x_71_, v___x_75_);
v___x_77_ = lean_array_get_borrowed(v___x_74_, v_xs_65_, v___x_76_);
lean_dec(v___x_76_);
lean_inc(v___x_77_);
v___x_78_ = lean_infer_type(v___x_77_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
if (lean_ptr_tag(v___x_78_) == 0)
{
lean_object* v_a_79_; lean_object* v___x_80_; lean_object* v___x_81_; size_t v_sz_82_; size_t v___x_83_; lean_object* v___y_84_; uint8_t v___y_85_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v___x_78_, 1);
v___x_80_ = lean_array_pop(v_xs_65_);
v___x_81_ = l_Array_reverse___redArg(v___x_80_);
v_sz_82_ = lean_array_size(v___x_81_);
v___x_83_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0(v___x_71_, v___x_81_, v_sz_82_, v___x_83_, v_a_79_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
lean_dec_ref(v___x_81_);
struct lean_results_1 _res = {v___y_84_, v___y_85_};
return _res;
}
else
{
lean_dec_ref(v_xs_65_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_78_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_78_);
lean_dec_ref(v___x_78_);
return _res;
}
}
else
{
lean_object* v___x_86_; uint8_t v_tag_87_; 
lean_dec_ref(v_xs_65_);
v___x_86_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_packType___closed__2, &l_Lean_Meta_ArgsPacker_Unary_packType___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_packType___closed__2);
v_tag_87_ = 0;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_packType___boxed(lean_object* v_xs_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_packType(v_xs_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go_spec__0(lean_object* v_msg_95_){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_96_ = l_Lean_instInhabitedExpr;
v___x_97_ = lean_panic_fn_borrowed(v___x_96_, v_msg_95_);
return v___x_97_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__2));
v___x_102_ = lean_unsigned_to_nat(6u);
v___x_103_ = lean_unsigned_to_nat(86u);
v___x_104_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__1));
v___x_105_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_106_ = l_mkPanicMessageWithDecl(v___x_105_, v___x_104_, v___x_103_, v___x_102_, v___x_101_);
return v___x_106_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5(void){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_108_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__4));
v___x_109_ = lean_unsigned_to_nat(6u);
v___x_110_ = lean_unsigned_to_nat(90u);
v___x_111_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__1));
v___x_112_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_113_ = l_mkPanicMessageWithDecl(v___x_112_, v___x_111_, v___x_110_, v___x_109_, v___x_108_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go(lean_object* v_args_118_, lean_object* v_i_119_, lean_object* v_type_120_){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_121_ = lean_array_get_size(v_args_118_);
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = lean_nat_sub(v___x_121_, v___x_122_);
v___x_124_ = lean_nat_dec_lt(v_i_119_, v___x_123_);
lean_dec(v___x_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = l_Lean_instInhabitedExpr;
v___x_126_ = lean_array_get_borrowed(v___x_125_, v_args_118_, v_i_119_);
lean_inc(v___x_126_);
return v___x_126_;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_127_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
v___x_128_ = lean_unsigned_to_nat(2u);
v___x_129_ = l_Lean_Expr_isAppOfArity(v_type_120_, v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__3);
v___x_131_ = l_panic___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go_spec__0(v___x_130_);
return v___x_131_;
}
else
{
lean_object* v_00_u03b2_132_; uint8_t v___x_133_; 
v_00_u03b2_132_ = l_Lean_Expr_appArg_x21(v_type_120_);
v___x_133_ = l_Lean_Expr_isLambda(v_00_u03b2_132_);
if (v___x_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___x_135_; 
lean_dec_ref(v_00_u03b2_132_);
v___x_134_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__5);
v___x_135_ = l_panic___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go_spec__0(v___x_134_);
return v___x_135_;
}
else
{
lean_object* v_arg_136_; lean_object* v___x_137_; lean_object* v_us_138_; lean_object* v___x_139_; lean_object* v_00_u03b1_140_; lean_object* v___x_141_; lean_object* v_type_142_; lean_object* v___x_143_; lean_object* v_rest_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v_arg_136_ = lean_array_fget_borrowed(v_args_118_, v_i_119_);
v___x_137_ = l_Lean_Expr_getAppFn(v_type_120_);
v_us_138_ = l_Lean_Expr_constLevels_x21(v___x_137_);
lean_dec_ref(v___x_137_);
v___x_139_ = l_Lean_Expr_appFn_x21(v_type_120_);
v_00_u03b1_140_ = l_Lean_Expr_appArg_x21(v___x_139_);
lean_dec_ref(v___x_139_);
v___x_141_ = l_Lean_Expr_bindingBody_x21(v_00_u03b2_132_);
v_type_142_ = lean_expr_instantiate1(v___x_141_, v_arg_136_);
lean_dec_ref(v___x_141_);
v___x_143_ = lean_nat_add(v_i_119_, v___x_122_);
v_rest_144_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go(v_args_118_, v___x_143_, v_type_142_);
lean_dec_ref(v_type_142_);
lean_dec(v___x_143_);
v___x_145_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7));
v___x_146_ = l_Lean_mkConst(v___x_145_, v_us_138_);
lean_inc(v_arg_136_);
v___x_147_ = l_Lean_mkApp4(v___x_146_, v_00_u03b1_140_, v_00_u03b2_132_, v_arg_136_, v_rest_144_);
return v___x_147_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___boxed(lean_object* v_args_148_, lean_object* v_i_149_, lean_object* v_type_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go(v_args_148_, v_i_149_, v_type_150_);
lean_dec_ref(v_type_150_);
lean_dec(v_i_149_);
lean_dec_ref(v_args_148_);
return v_res_151_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Unary_pack___closed__2(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_box(0);
v___x_157_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_pack___closed__1));
v___x_158_ = l_Lean_mkConst(v___x_157_, v___x_156_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_pack(lean_object* v_type_159_, lean_object* v_args_160_){
_start:
{
lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_161_ = lean_array_get_size(v_args_160_);
v___x_162_ = lean_unsigned_to_nat(0u);
v___x_163_ = lean_nat_dec_eq(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; 
v___x_164_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go(v_args_160_, v___x_162_, v_type_159_);
return v___x_164_;
}
else
{
lean_object* v___x_165_; 
v___x_165_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_pack___closed__2, &l_Lean_Meta_ArgsPacker_Unary_pack___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_pack___closed__2);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_pack___boxed(lean_object* v_type_166_, lean_object* v_args_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Meta_ArgsPacker_Unary_pack(v_type_166_, v_args_167_);
lean_dec_ref(v_args_167_);
lean_dec_ref(v_type_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg(lean_object* v_arity_169_, lean_object* v_a_170_){
_start:
{
lean_object* v_fst_171_; lean_object* v_snd_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_209_; 
v_fst_171_ = lean_ctor_get(v_a_170_, 0);
v_snd_172_ = lean_ctor_get(v_a_170_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_a_170_);
if (v_isSharedCheck_209_ == 0)
{
v___x_174_ = v_a_170_;
v_isShared_175_ = v_isSharedCheck_209_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_snd_172_);
lean_inc(v_fst_171_);
lean_dec(v_a_170_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_209_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_176_ = lean_array_get_size(v_snd_172_);
v___x_177_ = lean_unsigned_to_nat(1u);
v___x_178_ = lean_nat_add(v___x_176_, v___x_177_);
v___x_179_ = lean_nat_dec_lt(v___x_178_, v_arity_169_);
lean_dec(v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_181_; 
if (v_isShared_175_ == 0)
{
v___x_181_ = v___x_174_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v_fst_171_);
lean_ctor_set(v_reuseFailAlloc_182_, 1, v_snd_172_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
else
{
lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_183_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__7));
v___x_184_ = lean_unsigned_to_nat(4u);
v___x_185_ = l_Lean_Expr_isAppOfArity(v_fst_171_, v___x_183_, v___x_184_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_192_; 
v___x_186_ = lean_unsigned_to_nat(0u);
v___x_187_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
lean_inc(v_fst_171_);
v___x_188_ = l_Lean_Expr_proj___override(v___x_187_, v___x_186_, v_fst_171_);
v___x_189_ = lean_array_push(v_snd_172_, v___x_188_);
v___x_190_ = l_Lean_Expr_proj___override(v___x_187_, v___x_177_, v_fst_171_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 1, v___x_189_);
lean_ctor_set(v___x_174_, 0, v___x_190_);
v___x_192_ = v___x_174_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_194_; 
v_reuseFailAlloc_194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_194_, 0, v___x_190_);
lean_ctor_set(v_reuseFailAlloc_194_, 1, v___x_189_);
v___x_192_ = v_reuseFailAlloc_194_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
v_a_170_ = v___x_192_;
goto _start;
}
}
else
{
lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_195_ = lean_unsigned_to_nat(2u);
v___x_196_ = l_Lean_Expr_getAppNumArgs(v_fst_171_);
v___x_197_ = lean_nat_sub(v___x_196_, v___x_195_);
v___x_198_ = lean_nat_sub(v___x_197_, v___x_177_);
lean_dec(v___x_197_);
v___x_199_ = l_Lean_Expr_getRevArg_x21(v_fst_171_, v___x_198_);
v___x_200_ = lean_array_push(v_snd_172_, v___x_199_);
v___x_201_ = lean_unsigned_to_nat(3u);
v___x_202_ = lean_nat_sub(v___x_196_, v___x_201_);
lean_dec(v___x_196_);
v___x_203_ = lean_nat_sub(v___x_202_, v___x_177_);
lean_dec(v___x_202_);
v___x_204_ = l_Lean_Expr_getRevArg_x21(v_fst_171_, v___x_203_);
lean_dec(v_fst_171_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 1, v___x_200_);
lean_ctor_set(v___x_174_, 0, v___x_204_);
v___x_206_ = v___x_174_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v___x_200_);
v___x_206_ = v_reuseFailAlloc_208_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
v_a_170_ = v___x_206_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg___boxed(lean_object* v_arity_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg(v_arity_210_, v_a_211_);
lean_dec(v_arity_210_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_unpack(lean_object* v_arity_215_, lean_object* v_e_216_){
_start:
{
lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = lean_nat_dec_eq(v_arity_215_, v___x_217_);
if (v___x_218_ == 0)
{
lean_object* v_args_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v_fst_222_; lean_object* v_snd_223_; lean_object* v___x_224_; 
v_args_219_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v_e_216_);
lean_ctor_set(v___x_220_, 1, v_args_219_);
v___x_221_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg(v_arity_215_, v___x_220_);
v_fst_222_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_fst_222_);
v_snd_223_ = lean_ctor_get(v___x_221_, 1);
lean_inc(v_snd_223_);
lean_dec_ref(v___x_221_);
v___x_224_ = lean_array_push(v_snd_223_, v_fst_222_);
return v___x_224_;
}
else
{
lean_object* v___x_225_; 
lean_dec_ref(v_e_216_);
v___x_225_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_unpack___boxed(lean_object* v_arity_226_, lean_object* v_e_227_){
_start:
{
lean_object* v_res_228_; 
v_res_228_ = l_Lean_Meta_ArgsPacker_Unary_unpack(v_arity_226_, v_e_227_);
lean_dec(v_arity_226_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0(lean_object* v_arity_229_, lean_object* v_inst_230_, lean_object* v_a_231_){
_start:
{
lean_object* v___x_232_; 
v___x_232_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___redArg(v_arity_229_, v_a_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0___boxed(lean_object* v_arity_233_, lean_object* v_inst_234_, lean_object* v_a_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_ArgsPacker_Unary_unpack_spec__0(v_arity_233_, v_inst_234_, v_a_235_);
lean_dec(v_arity_233_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg(lean_object* v_upperBound_237_, lean_object* v_a_238_, lean_object* v_b_239_){
_start:
{
uint8_t v___x_240_; 
v___x_240_ = lean_nat_dec_lt(v_a_238_, v_upperBound_237_);
if (v___x_240_ == 0)
{
lean_dec(v_a_238_);
return v_b_239_;
}
else
{
lean_object* v_fst_241_; lean_object* v_snd_242_; lean_object* v___x_244_; uint8_t v_isShared_245_; uint8_t v_isSharedCheck_257_; 
v_fst_241_ = lean_ctor_get(v_b_239_, 0);
v_snd_242_ = lean_ctor_get(v_b_239_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_b_239_);
if (v_isSharedCheck_257_ == 0)
{
v___x_244_ = v_b_239_;
v_isShared_245_ = v_isSharedCheck_257_;
goto v_resetjp_243_;
}
else
{
lean_inc(v_snd_242_);
lean_inc(v_fst_241_);
lean_dec(v_b_239_);
v___x_244_ = lean_box(0);
v_isShared_245_ = v_isSharedCheck_257_;
goto v_resetjp_243_;
}
v_resetjp_243_:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_246_ = lean_unsigned_to_nat(0u);
v___x_247_ = lean_unsigned_to_nat(1u);
v___x_248_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
lean_inc(v_snd_242_);
v___x_249_ = l_Lean_mkProj(v___x_248_, v___x_246_, v_snd_242_);
v___x_250_ = lean_array_push(v_fst_241_, v___x_249_);
v___x_251_ = l_Lean_mkProj(v___x_248_, v___x_247_, v_snd_242_);
if (v_isShared_245_ == 0)
{
lean_ctor_set(v___x_244_, 1, v___x_251_);
lean_ctor_set(v___x_244_, 0, v___x_250_);
v___x_253_ = v___x_244_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v___x_251_);
v___x_253_ = v_reuseFailAlloc_256_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; 
v___x_254_ = lean_nat_add(v_a_238_, v___x_247_);
lean_dec(v_a_238_);
v_a_238_ = v___x_254_;
v_b_239_ = v___x_253_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg___boxed(lean_object* v_upperBound_258_, lean_object* v_a_259_, lean_object* v_b_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg(v_upperBound_258_, v_a_259_, v_b_260_);
lean_dec(v_upperBound_258_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems(lean_object* v_t_262_, lean_object* v_arity_263_){
_start:
{
lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_nat_dec_eq(v_arity_263_, v___x_264_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v_result_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v_fst_271_; lean_object* v_snd_272_; lean_object* v___x_273_; 
v___x_266_ = lean_unsigned_to_nat(1u);
v___x_267_ = lean_nat_sub(v_arity_263_, v___x_266_);
v_result_268_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v_result_268_);
lean_ctor_set(v___x_269_, 1, v_t_262_);
v___x_270_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg(v___x_267_, v___x_264_, v___x_269_);
lean_dec(v___x_267_);
v_fst_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_fst_271_);
v_snd_272_ = lean_ctor_get(v___x_270_, 1);
lean_inc(v_snd_272_);
lean_dec_ref(v___x_270_);
v___x_273_ = lean_array_push(v_fst_271_, v_snd_272_);
return v___x_273_;
}
else
{
lean_object* v___x_274_; 
lean_dec_ref(v_t_262_);
v___x_274_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems___boxed(lean_object* v_t_275_, lean_object* v_arity_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems(v_t_275_, v_arity_276_);
lean_dec(v_arity_276_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0(lean_object* v_upperBound_278_, lean_object* v_inst_279_, lean_object* v_R_280_, lean_object* v_a_281_, lean_object* v_b_282_, lean_object* v_c_283_){
_start:
{
lean_object* v___x_284_; 
v___x_284_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___redArg(v_upperBound_278_, v_a_281_, v_b_282_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0___boxed(lean_object* v_upperBound_285_, lean_object* v_inst_286_, lean_object* v_R_287_, lean_object* v_a_288_, lean_object* v_b_289_, lean_object* v_c_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems_spec__0(v_upperBound_285_, v_inst_286_, v_R_287_, v_a_288_, v_b_289_, v_c_290_);
lean_dec(v_upperBound_285_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(lean_object* v_msg_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
lean_object* v___f_299_; lean_object* v___x_424__overap_300_; lean_object* v___x_301_; 
v___f_299_ = ((lean_object*)(l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___closed__0));
v___x_424__overap_300_ = lean_panic_fn_borrowed(v___f_299_, v_msg_293_);
lean_inc(v___y_297_);
lean_inc_ref(v___y_296_);
lean_inc(v___y_295_);
lean_inc_ref(v___y_294_);
v___x_301_ = lean_apply_5(v___x_424__overap_300_, v___y_294_, v___y_295_, v___y_296_, v___y_297_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_301_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_301_);
lean_dec_ref(v___x_301_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___boxed(lean_object* v_msg_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v_msg_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0(lean_object* v_k_309_, lean_object* v_b_310_, lean_object* v_c_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
lean_object* v___x_317_; 
lean_inc(v___y_315_);
lean_inc_ref(v___y_314_);
lean_inc(v___y_313_);
lean_inc_ref(v___y_312_);
v___x_317_ = lean_apply_7(v_k_309_, v_b_310_, v_c_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_317_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_317_);
lean_dec_ref(v___x_317_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0___boxed(lean_object* v_k_318_, lean_object* v_b_319_, lean_object* v_c_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0(v_k_318_, v_b_319_, v_c_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v_res_326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_326_, 0, _res.v0);
}
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
return v_res_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(lean_object* v_type_327_, lean_object* v_maxFVars_x3f_328_, lean_object* v_k_329_, uint8_t v_cleanupAnnotations_330_, uint8_t v_whnfType_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
lean_object* v___f_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v___f_337_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_337_, 0, v_k_329_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_327_, v_maxFVars_x3f_328_, v___f_337_, v_cleanupAnnotations_330_, v_whnfType_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
uint8_t v_tag_340_; 
v_tag_340_ = 0;
struct lean_results_1 _res = {v___y_338_, v_tag_340_};
return _res;
}
else
{
uint8_t v_tag_341_; 
v_tag_341_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg___boxed(lean_object* v_type_342_, lean_object* v_maxFVars_x3f_343_, lean_object* v_k_344_, lean_object* v_cleanupAnnotations_345_, lean_object* v_whnfType_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_352_; uint8_t v_whnfType_boxed_353_; lean_object* v_res_354_; 
v_cleanupAnnotations_boxed_352_ = lean_unbox(v_cleanupAnnotations_345_);
v_whnfType_boxed_353_ = lean_unbox(v_whnfType_346_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v_type_342_, v_maxFVars_x3f_343_, v_k_344_, v_cleanupAnnotations_boxed_352_, v_whnfType_boxed_353_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2(lean_object* v_00_u03b1_355_, lean_object* v_type_356_, lean_object* v_maxFVars_x3f_357_, lean_object* v_k_358_, uint8_t v_cleanupAnnotations_359_, uint8_t v_whnfType_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v_type_356_, v_maxFVars_x3f_357_, v_k_358_, v_cleanupAnnotations_359_, v_whnfType_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___boxed(lean_object* v_00_u03b1_368_, lean_object* v_type_369_, lean_object* v_maxFVars_x3f_370_, lean_object* v_k_371_, lean_object* v_cleanupAnnotations_372_, lean_object* v_whnfType_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_379_; uint8_t v_whnfType_boxed_380_; lean_object* v_res_381_; 
v_cleanupAnnotations_boxed_379_ = lean_unbox(v_cleanupAnnotations_372_);
v_whnfType_boxed_380_ = lean_unbox(v_whnfType_373_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2(v_00_u03b1_368_, v_type_369_, v_maxFVars_x3f_370_, v_k_371_, v_cleanupAnnotations_boxed_379_, v_whnfType_boxed_380_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0(lean_object* v___x_382_, lean_object* v_type_383_, uint8_t v___x_384_, uint8_t v___x_385_, lean_object* v_tuple_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v___x_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
lean_inc_ref(v_tuple_386_);
v___x_392_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_mkTupleElems(v_tuple_386_, v___x_382_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_383_, v___x_392_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
lean_dec_ref(v___x_392_);
if (v___y_394_ == 0)
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; lean_object* v___y_399_; uint8_t v___y_400_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = lean_mk_empty_array_with_capacity(v___x_395_);
v___x_397_ = lean_array_push(v___x_396_, v_tuple_386_);
v___x_398_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_397_, v___y_393_, v___x_384_, v___x_385_, v___x_385_, v___x_398_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
lean_dec_ref(v___x_397_);
struct lean_results_1 _res = {v___y_399_, v___y_400_};
return _res;
}
else
{
lean_dec_ref(v_tuple_386_);
struct lean_results_1 _res = {v___y_393_, v___y_394_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0___boxed(lean_object* v___x_401_, lean_object* v_type_402_, lean_object* v___x_403_, lean_object* v___x_404_, lean_object* v_tuple_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_){
_start:
{
uint8_t v___x_1021__boxed_411_; uint8_t v___x_1022__boxed_412_; lean_object* v_res_413_; 
v___x_1021__boxed_411_ = lean_unbox(v___x_403_);
v___x_1022__boxed_412_ = lean_unbox(v___x_404_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0(v___x_401_, v_type_402_, v___x_1021__boxed_411_, v___x_1022__boxed_412_, v_tuple_405_, v___y_406_, v___y_407_, v___y_408_, v___y_409_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
lean_dec_ref(v___y_406_);
lean_dec(v___x_401_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0(lean_object* v_k_414_, lean_object* v_b_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v___x_421_; 
lean_inc(v___y_419_);
lean_inc_ref(v___y_418_);
lean_inc(v___y_417_);
lean_inc_ref(v___y_416_);
v___x_421_ = lean_apply_6(v_k_414_, v_b_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_421_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_421_);
lean_dec_ref(v___x_421_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_k_422_, lean_object* v_b_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v_res_429_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0(v_k_422_, v_b_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v_res_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_429_, 0, _res.v0);
}
lean_dec(v___y_427_);
lean_dec_ref(v___y_426_);
lean_dec(v___y_425_);
lean_dec_ref(v___y_424_);
return v_res_429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg(lean_object* v_name_430_, uint8_t v_bi_431_, lean_object* v_type_432_, lean_object* v_k_433_, uint8_t v_kind_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v___f_440_; lean_object* v___y_441_; uint8_t v___y_442_; 
v___f_440_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_440_, 0, v_k_433_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_430_, v_bi_431_, v_type_432_, v___f_440_, v_kind_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
if (v___y_442_ == 0)
{
uint8_t v_tag_443_; 
v_tag_443_ = 0;
struct lean_results_1 _res = {v___y_441_, v_tag_443_};
return _res;
}
else
{
uint8_t v_tag_444_; 
v_tag_444_ = 1;
struct lean_results_1 _res = {v___y_441_, v_tag_444_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg___boxed(lean_object* v_name_445_, lean_object* v_bi_446_, lean_object* v_type_447_, lean_object* v_k_448_, lean_object* v_kind_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
uint8_t v_bi_boxed_455_; uint8_t v_kind_boxed_456_; lean_object* v_res_457_; 
v_bi_boxed_455_ = lean_unbox(v_bi_446_);
v_kind_boxed_456_ = lean_unbox(v_kind_449_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg(v_name_445_, v_bi_boxed_455_, v_type_447_, v_k_448_, v_kind_boxed_456_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v_res_457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_457_, 0, _res.v0);
}
lean_dec(v___y_453_);
lean_dec_ref(v___y_452_);
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
return v_res_457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(lean_object* v_name_458_, lean_object* v_type_459_, lean_object* v_k_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
uint8_t v___x_466_; uint8_t v___x_467_; 
v___x_466_ = 0;
v___x_467_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg(v_name_458_, v___x_466_, v_type_459_, v_k_460_, v___x_467_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg___boxed(lean_object* v_name_470_, lean_object* v_type_471_, lean_object* v_k_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
lean_object* v_res_478_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_name_470_, v_type_471_, v_k_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
return v_res_478_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2(void){
_start:
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_481_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__1));
v___x_482_ = lean_unsigned_to_nat(6u);
v___x_483_ = lean_unsigned_to_nat(142u);
v___x_484_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__0));
v___x_485_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_486_ = l_mkPanicMessageWithDecl(v___x_485_, v___x_484_, v___x_483_, v___x_482_, v___x_481_);
return v___x_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1(lean_object* v___x_490_, lean_object* v_type_491_, uint8_t v___x_492_, uint8_t v___x_493_, lean_object* v___x_494_, lean_object* v_varNames_495_, lean_object* v___x_496_, lean_object* v_xs_497_, lean_object* v_x_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_array_get_size(v_xs_497_);
v___x_505_ = lean_nat_dec_eq(v___x_504_, v___x_490_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; 
lean_dec_ref(v_xs_497_);
lean_dec_ref(v_type_491_);
v___x_506_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2, &l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__2);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_506_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___f_511_; lean_object* v___y_512_; uint8_t v___y_513_; 
v___x_509_ = lean_box(v___x_492_);
v___x_510_ = lean_box(v___x_493_);
v___f_511_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__0___boxed), 10, 4);
lean_closure_set(v___f_511_, 0, v___x_504_);
lean_closure_set(v___f_511_, 1, v_type_491_);
lean_closure_set(v___f_511_, 2, v___x_509_);
lean_closure_set(v___f_511_, 3, v___x_510_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_packType(v_xs_497_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v___y_512_ = _res.v0;
v___y_513_ = _res.v1;
}
if (v___y_513_ == 0)
{
lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_514_ = lean_unsigned_to_nat(1u);
v___x_515_ = lean_nat_dec_eq(v___x_504_, v___x_514_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; 
v___x_516_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4));
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___x_516_, v___y_512_, v___f_511_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
}
else
{
lean_object* v___x_519_; 
v___x_519_ = lean_array_get_borrowed(v___x_494_, v_varNames_495_, v___x_496_);
lean_inc(v___x_519_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___x_519_, v___y_512_, v___f_511_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
}
}
else
{
lean_dec_ref(v___f_511_);
struct lean_results_1 _res = {v___y_512_, v___y_513_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___boxed(lean_object* v___x_522_, lean_object* v_type_523_, lean_object* v___x_524_, lean_object* v___x_525_, lean_object* v___x_526_, lean_object* v_varNames_527_, lean_object* v___x_528_, lean_object* v_xs_529_, lean_object* v_x_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
uint8_t v___x_1165__boxed_536_; uint8_t v___x_1166__boxed_537_; lean_object* v_res_538_; 
v___x_1165__boxed_536_ = lean_unbox(v___x_524_);
v___x_1166__boxed_537_ = lean_unbox(v___x_525_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1(v___x_522_, v_type_523_, v___x_1165__boxed_536_, v___x_1166__boxed_537_, v___x_526_, v_varNames_527_, v___x_528_, v_xs_529_, v_x_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
v_res_538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_538_, 0, _res.v0);
}
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec_ref(v_x_530_);
lean_dec(v___x_528_);
lean_dec_ref(v_varNames_527_);
lean_dec(v___x_526_);
lean_dec(v___x_522_);
return v_res_538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurryType(lean_object* v_varNames_539_, lean_object* v_type_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v___x_546_ = lean_array_get_size(v_varNames_539_);
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = lean_nat_dec_eq(v___x_546_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; uint8_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___f_553_; lean_object* v___x_554_; 
v___x_549_ = lean_box(0);
v___x_550_ = 1;
v___x_551_ = lean_box(v___x_548_);
v___x_552_ = lean_box(v___x_550_);
lean_inc_ref(v_type_540_);
v___f_553_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___boxed), 14, 7);
lean_closure_set(v___f_553_, 0, v___x_546_);
lean_closure_set(v___f_553_, 1, v_type_540_);
lean_closure_set(v___f_553_, 2, v___x_551_);
lean_closure_set(v___f_553_, 3, v___x_552_);
lean_closure_set(v___f_553_, 4, v___x_549_);
lean_closure_set(v___f_553_, 5, v_varNames_539_);
lean_closure_set(v___f_553_, 6, v___x_547_);
v___x_554_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_554_, 0, v___x_546_);
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v_type_540_, v___x_554_, v___f_553_, v___x_548_, v___x_548_, v_a_541_, v_a_542_, v_a_543_, v_a_544_);
}
else
{
lean_object* v___x_557_; 
lean_dec_ref(v_varNames_539_);
v___x_557_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_packType___closed__2, &l_Lean_Meta_ArgsPacker_Unary_packType___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_packType___closed__2);
return l_Lean_mkArrow(v___x_557_, v_type_540_, v_a_543_, v_a_544_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurryType___boxed(lean_object* v_varNames_560_, lean_object* v_type_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v_res_567_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurryType(v_varNames_560_, v_type_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_);
v_res_567_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_567_, 0, _res.v0);
}
lean_dec(v_a_565_);
lean_dec_ref(v_a_564_);
lean_dec(v_a_563_);
lean_dec_ref(v_a_562_);
return v_res_567_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1(lean_object* v_00_u03b1_568_, lean_object* v_name_569_, uint8_t v_bi_570_, lean_object* v_type_571_, lean_object* v_k_572_, uint8_t v_kind_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___redArg(v_name_569_, v_bi_570_, v_type_571_, v_k_572_, v_kind_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1___boxed(lean_object* v_00_u03b1_581_, lean_object* v_name_582_, lean_object* v_bi_583_, lean_object* v_type_584_, lean_object* v_k_585_, lean_object* v_kind_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
uint8_t v_bi_boxed_592_; uint8_t v_kind_boxed_593_; lean_object* v_res_594_; 
v_bi_boxed_592_ = lean_unbox(v_bi_583_);
v_kind_boxed_593_ = lean_unbox(v_kind_586_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1_spec__1(v_00_u03b1_581_, v_name_582_, v_bi_boxed_592_, v_type_584_, v_k_585_, v_kind_boxed_593_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1(lean_object* v_00_u03b1_595_, lean_object* v_name_596_, lean_object* v_type_597_, lean_object* v_k_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_name_596_, v_type_597_, v_k_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___boxed(lean_object* v_00_u03b1_606_, lean_object* v_name_607_, lean_object* v_type_608_, lean_object* v_k_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_res_615_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1(v_00_u03b1_606_, v_name_607_, v_type_608_, v_k_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
v_res_615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_615_, 0, _res.v0);
}
lean_dec(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
return v_res_615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0(lean_object* v_msgData_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v___x_622_; lean_object* v_env_623_; uint8_t v___x_624_; lean_object* v_env_625_; lean_object* v___x_626_; lean_object* v_toCold_627_; lean_object* v_mctx_628_; lean_object* v_lctx_629_; lean_object* v_options_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v_tag_633_; 
v___x_622_ = lean_st_ref_get(v___y_620_);
v_env_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc_ref(v_env_623_);
lean_dec(v___x_622_);
v___x_624_ = 0;
v_env_625_ = l_Lean_Environment_setRecordingDeps(v_env_623_, v___x_624_);
v___x_626_ = lean_st_ref_get(v___y_618_);
v_toCold_627_ = lean_ctor_get(v___y_619_, 0);
v_mctx_628_ = lean_ctor_get(v___x_626_, 0);
lean_inc_ref(v_mctx_628_);
lean_dec(v___x_626_);
v_lctx_629_ = lean_ctor_get(v___y_617_, 2);
v_options_630_ = lean_ctor_get(v_toCold_627_, 2);
lean_inc_ref(v_options_630_);
lean_inc_ref(v_lctx_629_);
v___x_631_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_631_, 0, v_env_625_);
lean_ctor_set(v___x_631_, 1, v_mctx_628_);
lean_ctor_set(v___x_631_, 2, v_lctx_629_);
lean_ctor_set(v___x_631_, 3, v_options_630_);
v___x_632_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v_msgData_616_);
v_tag_633_ = 0;
struct lean_results_1 _res = {v___x_632_, v_tag_633_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0___boxed(lean_object* v_msgData_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v_res_640_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0(v_msgData_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(lean_object* v_msg_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_ref_647_; lean_object* v___y_648_; uint8_t v___y_649_; lean_object* v___x_650_; uint8_t v_tag_651_; 
v_ref_647_ = lean_ctor_get(v___y_644_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0_spec__0(v_msg_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
v___y_648_ = _res.v0;
v___y_649_ = _res.v1;
}
lean_inc(v_ref_647_);
v___x_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_650_, 0, v_ref_647_);
lean_ctor_set(v___x_650_, 1, v___y_648_);
v_tag_651_ = 1;
struct lean_results_1 _res = {v___x_650_, v_tag_651_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg___boxed(lean_object* v_msg_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
lean_object* v_res_658_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v_msg_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
return v_res_658_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1(void){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__0));
v___x_661_ = l_Lean_stringToMessageData(v___x_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1___boxed(lean_object** _args){
lean_object* v___x_662_ = _args[0];
lean_object* v___x_663_ = _args[1];
lean_object* v___x_664_ = _args[2];
lean_object* v_arg_665_ = _args[3];
lean_object* v_arg_666_ = _args[4];
lean_object* v_a_667_ = _args[5];
lean_object* v_alt_668_ = _args[6];
lean_object* v_tail_669_ = _args[7];
lean_object* v_u_670_ = _args[8];
lean_object* v___x_671_ = _args[9];
lean_object* v___x_672_ = _args[10];
lean_object* v___x_673_ = _args[11];
lean_object* v_head_674_ = _args[12];
lean_object* v_x_675_ = _args[13];
lean_object* v___y_676_ = _args[14];
lean_object* v___y_677_ = _args[15];
lean_object* v___y_678_ = _args[16];
lean_object* v___y_679_ = _args[17];
lean_object* v___y_680_ = _args[18];
_start:
{
uint8_t v___x_2338__boxed_681_; uint8_t v___x_2339__boxed_682_; uint8_t v___x_2340__boxed_683_; lean_object* v_res_684_; 
v___x_2338__boxed_681_ = lean_unbox(v___x_671_);
v___x_2339__boxed_682_ = lean_unbox(v___x_672_);
v___x_2340__boxed_683_ = lean_unbox(v___x_673_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1(v___x_662_, v___x_663_, v___x_664_, v_arg_665_, v_arg_666_, v_a_667_, v_alt_668_, v_tail_669_, v_u_670_, v___x_2338__boxed_681_, v___x_2339__boxed_682_, v___x_2340__boxed_683_, v_head_674_, v_x_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
return v_res_684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn(lean_object* v_varNames_689_, lean_object* v_e_690_, lean_object* v_u_691_, lean_object* v_codomain_692_, lean_object* v_alt_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_){
_start:
{
if (!lean_is_scalar(v_varNames_689_))
{
lean_object* v_tail_700_; 
v_tail_700_ = lean_ctor_get(v_varNames_689_, 1);
lean_inc(v_tail_700_);
if (!lean_is_scalar(v_tail_700_))
{
lean_object* v_head_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_757_; 
v_head_706_ = lean_ctor_get(v_varNames_689_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v_varNames_689_);
if (v_isSharedCheck_757_ == 0)
{
lean_object* v_unused_758_; 
v_unused_758_ = lean_ctor_get(v_varNames_689_, 1);
lean_dec(v_unused_758_);
v___x_708_ = v_varNames_689_;
v_isShared_709_ = v_isSharedCheck_757_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_head_706_);
lean_dec(v_varNames_689_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_757_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v_head_710_; lean_object* v___x_711_; 
v_head_710_ = lean_ctor_get(v_tail_700_, 0);
lean_inc(v_head_710_);
lean_inc_ref(v_e_690_);
v___x_711_ = lean_infer_type(v_e_690_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
if (lean_ptr_tag(v___x_711_) == 0)
{
lean_object* v_a_712_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_723_; uint8_t v___y_724_; 
v_a_712_ = lean_ctor_get(v___x_711_, 0);
lean_inc_n(v_a_712_, 2);
lean_dec_ref_known(v___x_711_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_712_, v_a_695_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_725_ = l_Lean_Expr_cleanupAnnotations(v___y_723_);
lean_dec(v___y_723_);
v___x_726_ = l_Lean_Expr_isApp(v___x_725_);
if (v___x_726_ == 0)
{
lean_dec_ref(v___x_725_);
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
v___y_714_ = v_a_694_;
v___y_715_ = v_a_695_;
v___y_716_ = v_a_696_;
v___y_717_ = v_a_697_;
goto v___jp_713_;
}
else
{
lean_object* v___x_727_; uint8_t v___x_728_; 
v___x_727_ = l_Lean_Expr_appFnCleanup___redArg(v___x_725_);
v___x_728_ = l_Lean_Expr_isApp(v___x_727_);
if (v___x_728_ == 0)
{
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_725_);
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
v___y_714_ = v_a_694_;
v___y_715_ = v_a_695_;
v___y_716_ = v_a_696_;
v___y_717_ = v_a_697_;
goto v___jp_713_;
}
else
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_729_ = l_Lean_Expr_appFnCleanup___redArg(v___x_727_);
v___x_730_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__0));
v___x_731_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
v___x_732_ = l_Lean_Expr_isConstOf(v___x_729_, v___x_731_);
lean_dec_ref(v___x_729_);
if (v___x_732_ == 0)
{
lean_dec_ref(v___x_727_);
lean_dec_ref(v___x_725_);
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
v___y_714_ = v_a_694_;
v___y_715_ = v_a_695_;
v___y_716_ = v_a_696_;
v___y_717_ = v_a_697_;
goto v___jp_713_;
}
else
{
lean_object* v_arg_733_; lean_object* v_arg_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v___x_740_; uint8_t v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v_arg_733_ = lean_ctor_get(v___x_725_, 1);
lean_inc_ref(v_arg_733_);
lean_dec_ref(v___x_725_);
v_arg_734_ = lean_ctor_get(v___x_727_, 1);
lean_inc_ref(v_arg_734_);
lean_dec_ref(v___x_727_);
v___x_735_ = l_Lean_Expr_getAppFn(v_a_712_);
lean_dec(v_a_712_);
v___x_736_ = l_Lean_Expr_constLevels_x21(v___x_735_);
lean_dec_ref(v___x_735_);
v___x_737_ = lean_unsigned_to_nat(1u);
v___x_738_ = lean_mk_empty_array_with_capacity(v___x_737_);
lean_inc_ref(v_e_690_);
lean_inc_ref(v___x_738_);
v___x_739_ = lean_array_push(v___x_738_, v_e_690_);
v___x_740_ = 0;
v___x_741_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_739_, v_codomain_692_, v___x_740_, v___x_732_, v___x_740_, v___x_732_, v___x_741_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
lean_dec_ref(v___x_739_);
if (v___y_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___f_747_; lean_object* v___y_748_; uint8_t v___y_749_; 
v___x_744_ = lean_box(v___x_740_);
v___x_745_ = lean_box(v___x_732_);
v___x_746_ = lean_box(v___x_741_);
lean_inc(v_u_691_);
lean_inc(v___y_742_);
lean_inc_ref(v_arg_733_);
lean_inc_ref_n(v_arg_734_, 2);
lean_inc(v___x_736_);
v___f_747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1___boxed), 19, 13);
lean_closure_set(v___f_747_, 0, v___x_738_);
lean_closure_set(v___f_747_, 1, v___x_730_);
lean_closure_set(v___f_747_, 2, v___x_736_);
lean_closure_set(v___f_747_, 3, v_arg_734_);
lean_closure_set(v___f_747_, 4, v_arg_733_);
lean_closure_set(v___f_747_, 5, v___y_742_);
lean_closure_set(v___f_747_, 6, v_alt_693_);
lean_closure_set(v___f_747_, 7, v_tail_700_);
lean_closure_set(v___f_747_, 8, v_u_691_);
lean_closure_set(v___f_747_, 9, v___x_744_);
lean_closure_set(v___f_747_, 10, v___x_745_);
lean_closure_set(v___f_747_, 11, v___x_746_);
lean_closure_set(v___f_747_, 12, v_head_710_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_706_, v_arg_734_, v___f_747_, v_a_694_, v_a_695_, v_a_696_, v_a_697_);
v___y_748_ = _res.v0;
v___y_749_ = _res.v1;
}
if (v___y_749_ == 0)
{
lean_object* v___x_750_; lean_object* v___x_752_; 
v___x_750_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__3));
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 1, v___x_736_);
lean_ctor_set(v___x_708_, 0, v_u_691_);
v___x_752_ = v___x_708_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v_u_691_);
lean_ctor_set(v_reuseFailAlloc_756_, 1, v___x_736_);
v___x_752_ = v_reuseFailAlloc_756_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v_tag_755_; 
v___x_753_ = l_Lean_Expr_const___override(v___x_750_, v___x_752_);
v___x_754_ = l_Lean_mkApp5(v___x_753_, v_arg_734_, v_arg_733_, v___y_742_, v_e_690_, v___y_748_);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
else
{
lean_dec(v___y_742_);
lean_dec(v___x_736_);
lean_dec_ref(v_arg_734_);
lean_dec_ref(v_arg_733_);
lean_del_object(v___x_708_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
struct lean_results_1 _res = {v___y_748_, v___y_749_};
return _res;
}
}
else
{
lean_dec_ref(v___x_738_);
lean_dec(v___x_736_);
lean_dec_ref(v_arg_734_);
lean_dec_ref(v_arg_733_);
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
struct lean_results_1 _res = {v___y_742_, v___y_743_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_a_712_);
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
struct lean_results_1 _res = {v___y_723_, v___y_724_};
return _res;
}
v___jp_713_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___closed__1);
v___x_719_ = l_Lean_MessageData_ofExpr(v_a_712_);
v___x_720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_718_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_720_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
}
}
else
{
lean_dec(v_head_710_);
lean_del_object(v___x_708_);
lean_dec(v_head_706_);
lean_dec_ref_known(v_tail_700_, 2);
lean_dec_ref(v_alt_693_);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_711_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_711_);
lean_dec_ref(v___x_711_);
return _res;
}
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v_tag_705_; 
lean_dec_ref_known(v_varNames_689_, 2);
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
v___x_701_ = lean_unsigned_to_nat(1u);
v___x_702_ = lean_mk_empty_array_with_capacity(v___x_701_);
v___x_703_ = lean_array_push(v___x_702_, v_e_690_);
v___x_704_ = l_Lean_Expr_beta(v_alt_693_, v___x_703_);
v_tag_705_ = 0;
struct lean_results_1 _res = {v___x_704_, v_tag_705_};
return _res;
}
}
else
{
uint8_t v_tag_699_; 
lean_dec_ref(v_codomain_692_);
lean_dec(v_u_691_);
lean_dec_ref(v_e_690_);
v_tag_699_ = 0;
struct lean_results_1 _res = {v_alt_693_, v_tag_699_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0(lean_object* v___x_759_, lean_object* v___x_760_, lean_object* v_arg_761_, lean_object* v_arg_762_, lean_object* v_x_763_, lean_object* v___x_764_, lean_object* v_a_765_, lean_object* v_alt_766_, lean_object* v___x_767_, lean_object* v_tail_768_, lean_object* v_u_769_, uint8_t v___x_770_, uint8_t v___x_771_, uint8_t v___x_772_, lean_object* v_y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___y_786_; uint8_t v___y_787_; 
v___x_779_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__6));
v___x_780_ = l_Lean_Name_mkStr2(v___x_759_, v___x_779_);
v___x_781_ = l_Lean_Expr_const___override(v___x_780_, v___x_760_);
lean_inc_ref_n(v_y_773_, 2);
lean_inc_ref(v_x_763_);
v___x_782_ = l_Lean_mkApp4(v___x_781_, v_arg_761_, v_arg_762_, v_x_763_, v_y_773_);
v___x_783_ = lean_array_push(v___x_764_, v___x_782_);
v___x_784_ = l_Lean_Expr_beta(v_a_765_, v___x_783_);
v___x_785_ = l_Lean_Expr_beta(v_alt_766_, v___x_767_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn(v_tail_768_, v_y_773_, v_u_769_, v___x_784_, v___x_785_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v___y_786_ = _res.v0;
v___y_787_ = _res.v1;
}
if (v___y_787_ == 0)
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___y_792_; uint8_t v___y_793_; 
v___x_788_ = lean_unsigned_to_nat(2u);
v___x_789_ = lean_mk_empty_array_with_capacity(v___x_788_);
v___x_790_ = lean_array_push(v___x_789_, v_x_763_);
v___x_791_ = lean_array_push(v___x_790_, v_y_773_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_791_, v___y_786_, v___x_770_, v___x_771_, v___x_770_, v___x_771_, v___x_772_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
lean_dec_ref(v___x_791_);
struct lean_results_1 _res = {v___y_792_, v___y_793_};
return _res;
}
else
{
lean_dec_ref(v_y_773_);
lean_dec_ref(v_x_763_);
struct lean_results_1 _res = {v___y_786_, v___y_787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0___boxed(lean_object** _args){
lean_object* v___x_794_ = _args[0];
lean_object* v___x_795_ = _args[1];
lean_object* v_arg_796_ = _args[2];
lean_object* v_arg_797_ = _args[3];
lean_object* v_x_798_ = _args[4];
lean_object* v___x_799_ = _args[5];
lean_object* v_a_800_ = _args[6];
lean_object* v_alt_801_ = _args[7];
lean_object* v___x_802_ = _args[8];
lean_object* v_tail_803_ = _args[9];
lean_object* v_u_804_ = _args[10];
lean_object* v___x_805_ = _args[11];
lean_object* v___x_806_ = _args[12];
lean_object* v___x_807_ = _args[13];
lean_object* v_y_808_ = _args[14];
lean_object* v___y_809_ = _args[15];
lean_object* v___y_810_ = _args[16];
lean_object* v___y_811_ = _args[17];
lean_object* v___y_812_ = _args[18];
lean_object* v___y_813_ = _args[19];
_start:
{
uint8_t v___x_2360__boxed_814_; uint8_t v___x_2361__boxed_815_; uint8_t v___x_2362__boxed_816_; lean_object* v_res_817_; 
v___x_2360__boxed_814_ = lean_unbox(v___x_805_);
v___x_2361__boxed_815_ = lean_unbox(v___x_806_);
v___x_2362__boxed_816_ = lean_unbox(v___x_807_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0(v___x_794_, v___x_795_, v_arg_796_, v_arg_797_, v_x_798_, v___x_799_, v_a_800_, v_alt_801_, v___x_802_, v_tail_803_, v_u_804_, v___x_2360__boxed_814_, v___x_2361__boxed_815_, v___x_2362__boxed_816_, v_y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__1(lean_object* v___x_818_, lean_object* v___x_819_, lean_object* v___x_820_, lean_object* v_arg_821_, lean_object* v_arg_822_, lean_object* v_a_823_, lean_object* v_alt_824_, lean_object* v_tail_825_, lean_object* v_u_826_, uint8_t v___x_827_, uint8_t v___x_828_, uint8_t v___x_829_, lean_object* v_head_830_, lean_object* v_x_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___f_841_; lean_object* v___x_842_; 
lean_inc_ref(v_x_831_);
lean_inc_ref(v___x_818_);
v___x_837_ = lean_array_push(v___x_818_, v_x_831_);
v___x_838_ = lean_box(v___x_827_);
v___x_839_ = lean_box(v___x_828_);
v___x_840_ = lean_box(v___x_829_);
lean_inc_ref(v___x_837_);
lean_inc_ref(v_arg_822_);
v___f_841_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___lam__0___boxed), 20, 14);
lean_closure_set(v___f_841_, 0, v___x_819_);
lean_closure_set(v___f_841_, 1, v___x_820_);
lean_closure_set(v___f_841_, 2, v_arg_821_);
lean_closure_set(v___f_841_, 3, v_arg_822_);
lean_closure_set(v___f_841_, 4, v_x_831_);
lean_closure_set(v___f_841_, 5, v___x_818_);
lean_closure_set(v___f_841_, 6, v_a_823_);
lean_closure_set(v___f_841_, 7, v_alt_824_);
lean_closure_set(v___f_841_, 8, v___x_837_);
lean_closure_set(v___f_841_, 9, v_tail_825_);
lean_closure_set(v___f_841_, 10, v_u_826_);
lean_closure_set(v___f_841_, 11, v___x_838_);
lean_closure_set(v___f_841_, 12, v___x_839_);
lean_closure_set(v___f_841_, 13, v___x_840_);
v___x_842_ = l_Lean_Expr_beta(v_arg_822_, v___x_837_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_830_, v___x_842_, v___f_841_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn___boxed(lean_object* v_varNames_845_, lean_object* v_e_846_, lean_object* v_u_847_, lean_object* v_codomain_848_, lean_object* v_alt_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn(v_varNames_845_, v_e_846_, v_u_847_, v_codomain_848_, v_alt_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
return v_res_855_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0(lean_object* v_00_u03b1_856_, lean_object* v_msg_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v_msg_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___boxed(lean_object* v_00_u03b1_865_, lean_object* v_msg_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_){
_start:
{
lean_object* v_res_872_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0(v_00_u03b1_865_, v_msg_866_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
return v_res_872_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2(void){
_start:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_875_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1));
v___x_876_ = lean_unsigned_to_nat(23u);
v___x_877_ = lean_unsigned_to_nat(184u);
v___x_878_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__0));
v___x_879_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_880_ = l_mkPanicMessageWithDecl(v___x_879_, v___x_878_, v___x_877_, v___x_876_, v___x_875_);
return v___x_880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0(lean_object* v___x_881_, lean_object* v___x_882_, lean_object* v_varNames_883_, lean_object* v_e_884_, uint8_t v___x_885_, uint8_t v___x_886_, lean_object* v_xs_887_, lean_object* v_codomain_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_){
_start:
{
lean_object* v___x_894_; uint8_t v___x_895_; 
v___x_894_ = lean_array_get_size(v_xs_887_);
v___x_895_ = lean_nat_dec_eq(v___x_894_, v___x_881_);
if (v___x_895_ == 0)
{
lean_object* v___x_896_; 
lean_dec_ref(v_codomain_888_);
lean_dec_ref(v_e_884_);
lean_dec_ref(v_varNames_883_);
v___x_896_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2, &l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__2);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_896_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
}
else
{
lean_object* v___x_899_; lean_object* v___y_900_; uint8_t v___y_901_; 
v___x_899_ = lean_array_fget_borrowed(v_xs_887_, v___x_882_);
lean_inc_ref(v_codomain_888_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_codomain_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
if (v___y_901_ == 0)
{
lean_object* v___x_902_; lean_object* v___y_903_; uint8_t v___y_904_; 
v___x_902_ = lean_array_to_list(v_varNames_883_);
lean_inc(v___x_899_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn(v___x_902_, v___x_899_, v___y_900_, v_codomain_888_, v_e_884_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; lean_object* v___y_908_; uint8_t v___y_909_; 
v___x_905_ = lean_mk_empty_array_with_capacity(v___x_881_);
lean_inc(v___x_899_);
v___x_906_ = lean_array_push(v___x_905_, v___x_899_);
v___x_907_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_906_, v___y_903_, v___x_885_, v___x_886_, v___x_885_, v___x_886_, v___x_907_, v___y_889_, v___y_890_, v___y_891_, v___y_892_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
lean_dec_ref(v___x_906_);
struct lean_results_1 _res = {v___y_908_, v___y_909_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_903_, v___y_904_};
return _res;
}
}
else
{
uint8_t v_tag_910_; 
lean_dec_ref(v_codomain_888_);
lean_dec_ref(v_e_884_);
lean_dec_ref(v_varNames_883_);
v_tag_910_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_910_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___boxed(lean_object* v___x_911_, lean_object* v___x_912_, lean_object* v_varNames_913_, lean_object* v_e_914_, lean_object* v___x_915_, lean_object* v___x_916_, lean_object* v_xs_917_, lean_object* v_codomain_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_){
_start:
{
uint8_t v___x_718__boxed_924_; uint8_t v___x_719__boxed_925_; lean_object* v_res_926_; 
v___x_718__boxed_924_ = lean_unbox(v___x_915_);
v___x_719__boxed_925_ = lean_unbox(v___x_916_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0(v___x_911_, v___x_912_, v_varNames_913_, v_e_914_, v___x_718__boxed_924_, v___x_719__boxed_925_, v_xs_917_, v_codomain_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
lean_dec(v___y_922_);
lean_dec_ref(v___y_921_);
lean_dec(v___y_920_);
lean_dec_ref(v___y_919_);
lean_dec_ref(v_xs_917_);
lean_dec(v___x_912_);
lean_dec(v___x_911_);
return v_res_926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Unary_uncurry(lean_object* v_varNames_932_, lean_object* v_e_933_, lean_object* v_a_934_, lean_object* v_a_935_, lean_object* v_a_936_, lean_object* v_a_937_){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_939_ = lean_array_get_size(v_varNames_932_);
v___x_940_ = lean_unsigned_to_nat(0u);
v___x_941_ = lean_nat_dec_eq(v___x_939_, v___x_940_);
if (v___x_941_ == 0)
{
uint8_t v___x_942_; lean_object* v___x_943_; 
v___x_942_ = 1;
lean_inc_ref(v_e_933_);
v___x_943_ = lean_infer_type(v_e_933_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
if (lean_ptr_tag(v___x_943_) == 0)
{
lean_object* v_a_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v_a_944_ = lean_ctor_get(v___x_943_, 0);
lean_inc(v_a_944_);
lean_dec_ref_known(v___x_943_, 1);
lean_inc_ref(v_varNames_932_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurryType(v_varNames_932_, v_a_944_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___f_950_; lean_object* v___x_951_; 
v___x_947_ = lean_unsigned_to_nat(1u);
v___x_948_ = lean_box(v___x_941_);
v___x_949_ = lean_box(v___x_942_);
v___f_950_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___boxed), 13, 6);
lean_closure_set(v___f_950_, 0, v___x_947_);
lean_closure_set(v___f_950_, 1, v___x_940_);
lean_closure_set(v___f_950_, 2, v_varNames_932_);
lean_closure_set(v___f_950_, 3, v_e_933_);
lean_closure_set(v___f_950_, 4, v___x_948_);
lean_closure_set(v___f_950_, 5, v___x_949_);
v___x_951_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0));
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v___y_945_, v___x_951_, v___f_950_, v___x_941_, v___x_941_, v_a_934_, v_a_935_, v_a_936_, v_a_937_);
}
else
{
lean_dec_ref(v_e_933_);
lean_dec_ref(v_varNames_932_);
struct lean_results_1 _res = {v___y_945_, v___y_946_};
return _res;
}
}
else
{
lean_dec_ref(v_e_933_);
lean_dec_ref(v_varNames_932_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_943_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_943_);
lean_dec_ref(v___x_943_);
return _res;
}
}
else
{
lean_object* v___x_954_; uint8_t v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; uint8_t v_tag_958_; 
lean_dec_ref(v_varNames_932_);
v___x_954_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2));
v___x_955_ = 0;
v___x_956_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_packType___closed__2, &l_Lean_Meta_ArgsPacker_Unary_packType___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_packType___closed__2);
v___x_957_ = l_Lean_mkLambda(v___x_954_, v___x_955_, v___x_956_, v_e_933_);
v_tag_958_ = 0;
struct lean_results_1 _res = {v___x_957_, v_tag_958_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Unary_uncurry___boxed(lean_object* v_varNames_959_, lean_object* v_e_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_, lean_object* v_a_965_){
_start:
{
lean_object* v_res_966_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurry(v_varNames_959_, v_e_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_);
v_res_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_966_, 0, _res.v0);
}
lean_dec(v_a_964_);
lean_dec_ref(v_a_963_);
lean_dec(v_a_962_);
lean_dec_ref(v_a_961_);
return v_res_966_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1(void){
_start:
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__0));
v___x_969_ = l_Lean_stringToMessageData(v___x_968_);
return v___x_969_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0(void){
_start:
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v_dummy_972_; 
v___x_970_ = lean_box(0);
v___x_971_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_packType___closed__1));
v_dummy_972_ = l_Lean_Expr_const___override(v___x_971_, v___x_970_);
return v_dummy_972_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0(lean_object* v_args_973_, lean_object* v_type_974_, lean_object* v_packedDomain_975_, lean_object* v_tail_976_, lean_object* v_x_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_){
_start:
{
lean_object* v_dummy_983_; lean_object* v___x_984_; lean_object* v___y_985_; uint8_t v___y_986_; 
v_dummy_983_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0);
lean_inc_ref(v_x_977_);
v___x_984_ = lean_array_push(v_args_973_, v_x_977_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(v_type_974_, v_packedDomain_975_, v_dummy_983_, v___x_984_, v_tail_976_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
if (v___y_986_ == 0)
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; uint8_t v___x_990_; uint8_t v___x_991_; uint8_t v___x_992_; lean_object* v___y_993_; uint8_t v___y_994_; 
v___x_987_ = lean_unsigned_to_nat(1u);
v___x_988_ = lean_mk_empty_array_with_capacity(v___x_987_);
v___x_989_ = lean_array_push(v___x_988_, v_x_977_);
v___x_990_ = 0;
v___x_991_ = 1;
v___x_992_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_989_, v___y_985_, v___x_990_, v___x_991_, v___x_991_, v___x_992_, v___y_978_, v___y_979_, v___y_980_, v___y_981_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
lean_dec_ref(v___x_989_);
struct lean_results_1 _res = {v___y_993_, v___y_994_};
return _res;
}
else
{
lean_dec_ref(v_x_977_);
struct lean_results_1 _res = {v___y_985_, v___y_986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___boxed(lean_object* v_args_995_, lean_object* v_type_996_, lean_object* v_packedDomain_997_, lean_object* v_tail_998_, lean_object* v_x_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
lean_object* v_res_1005_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0(v_args_995_, v_type_996_, v_packedDomain_997_, v_tail_998_, v_x_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_);
v_res_1005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1005_, 0, _res.v0);
}
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
return v_res_1005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1___boxed(lean_object* v_arg_1006_, lean_object* v_args_1007_, lean_object* v_type_1008_, lean_object* v_packedDomain_1009_, lean_object* v_tail_1010_, lean_object* v___x_1011_, lean_object* v_x_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
uint8_t v___x_595__boxed_1018_; lean_object* v_res_1019_; 
v___x_595__boxed_1018_ = lean_unbox(v___x_1011_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1(v_arg_1006_, v_args_1007_, v_type_1008_, v_packedDomain_1009_, v_tail_1010_, v___x_595__boxed_1018_, v_x_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
v_res_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1019_, 0, _res.v0);
}
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
return v_res_1019_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(lean_object* v_type_1020_, lean_object* v_packedDomain_1021_, lean_object* v_domain_1022_, lean_object* v_args_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_, lean_object* v_a_1028_){
_start:
{
lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1033_; lean_object* v___y_1034_; 
if (!lean_is_scalar(v_a_1024_))
{
lean_object* v_tail_1046_; 
v_tail_1046_ = lean_ctor_get(v_a_1024_, 1);
lean_inc(v_tail_1046_);
if (lean_obj_tag(v_tail_1046_) == 0)
{
lean_object* v_head_1047_; lean_object* v___f_1048_; 
v_head_1047_ = lean_ctor_get(v_a_1024_, 0);
lean_inc(v_head_1047_);
lean_dec_ref_known(v_a_1024_, 2);
v___f_1048_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1048_, 0, v_args_1023_);
lean_closure_set(v___f_1048_, 1, v_type_1020_);
lean_closure_set(v___f_1048_, 2, v_packedDomain_1021_);
lean_closure_set(v___f_1048_, 3, v_tail_1046_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_1047_, v_domain_1022_, v___f_1048_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
}
else
{
lean_object* v_head_1051_; lean_object* v___x_1052_; uint8_t v___x_1053_; 
v_head_1051_ = lean_ctor_get(v_a_1024_, 0);
lean_inc(v_head_1051_);
lean_dec_ref_known(v_a_1024_, 2);
v___x_1052_ = l_Lean_Expr_cleanupAnnotations(v_domain_1022_);
v___x_1053_ = l_Lean_Expr_isApp(v___x_1052_);
if (v___x_1053_ == 0)
{
lean_dec_ref(v___x_1052_);
lean_dec(v_head_1051_);
lean_dec(v_tail_1046_);
lean_dec_ref(v_args_1023_);
lean_dec_ref(v_packedDomain_1021_);
lean_dec_ref(v_type_1020_);
v___y_1031_ = v_a_1025_;
v___y_1032_ = v_a_1026_;
v___y_1033_ = v_a_1027_;
v___y_1034_ = v_a_1028_;
goto v___jp_1030_;
}
else
{
lean_object* v___x_1054_; uint8_t v___x_1055_; 
v___x_1054_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1052_);
v___x_1055_ = l_Lean_Expr_isApp(v___x_1054_);
if (v___x_1055_ == 0)
{
lean_dec_ref(v___x_1054_);
lean_dec_ref(v___x_1052_);
lean_dec(v_head_1051_);
lean_dec(v_tail_1046_);
lean_dec_ref(v_args_1023_);
lean_dec_ref(v_packedDomain_1021_);
lean_dec_ref(v_type_1020_);
v___y_1031_ = v_a_1025_;
v___y_1032_ = v_a_1026_;
v___y_1033_ = v_a_1027_;
v___y_1034_ = v_a_1028_;
goto v___jp_1030_;
}
else
{
lean_object* v___x_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v___x_1056_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1054_);
v___x_1057_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
v___x_1058_ = l_Lean_Expr_isConstOf(v___x_1056_, v___x_1057_);
lean_dec_ref(v___x_1056_);
if (v___x_1058_ == 0)
{
lean_dec_ref(v___x_1054_);
lean_dec_ref(v___x_1052_);
lean_dec(v_head_1051_);
lean_dec(v_tail_1046_);
lean_dec_ref(v_args_1023_);
lean_dec_ref(v_packedDomain_1021_);
lean_dec_ref(v_type_1020_);
v___y_1031_ = v_a_1025_;
v___y_1032_ = v_a_1026_;
v___y_1033_ = v_a_1027_;
v___y_1034_ = v_a_1028_;
goto v___jp_1030_;
}
else
{
lean_object* v_arg_1059_; lean_object* v_arg_1060_; lean_object* v___x_1061_; lean_object* v___f_1062_; 
lean_dec_ref(v_domain_1022_);
v_arg_1059_ = lean_ctor_get(v___x_1052_, 1);
lean_inc_ref(v_arg_1059_);
lean_dec_ref(v___x_1052_);
v_arg_1060_ = lean_ctor_get(v___x_1054_, 1);
lean_inc_ref(v_arg_1060_);
lean_dec_ref(v___x_1054_);
v___x_1061_ = lean_box(v___x_1058_);
v___f_1062_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1___boxed), 12, 6);
lean_closure_set(v___f_1062_, 0, v_arg_1059_);
lean_closure_set(v___f_1062_, 1, v_args_1023_);
lean_closure_set(v___f_1062_, 2, v_type_1020_);
lean_closure_set(v___f_1062_, 3, v_packedDomain_1021_);
lean_closure_set(v___f_1062_, 4, v_tail_1046_);
lean_closure_set(v___f_1062_, 5, v___x_1061_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_1051_, v_arg_1060_, v___f_1062_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
}
}
}
}
}
else
{
lean_object* v_packedArg_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; 
lean_dec_ref(v_domain_1022_);
v_packedArg_1040_ = l_Lean_Meta_ArgsPacker_Unary_pack(v_packedDomain_1021_, v_args_1023_);
lean_dec_ref(v_args_1023_);
lean_dec_ref(v_packedDomain_1021_);
v___x_1041_ = lean_unsigned_to_nat(1u);
v___x_1042_ = lean_mk_empty_array_with_capacity(v___x_1041_);
v___x_1043_ = lean_array_push(v___x_1042_, v_packedArg_1040_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_1020_, v___x_1043_, v_a_1025_, v_a_1026_, v_a_1027_, v_a_1028_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
lean_dec_ref(v___x_1043_);
struct lean_results_1 _res = {v___y_1044_, v___y_1045_};
return _res;
}
v___jp_1030_:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1035_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___closed__1);
v___x_1036_ = l_Lean_MessageData_ofExpr(v_domain_1022_);
v___x_1037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1035_);
lean_ctor_set(v___x_1037_, 1, v___x_1036_);
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1037_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__1(lean_object* v_arg_1065_, lean_object* v_args_1066_, lean_object* v_type_1067_, lean_object* v_packedDomain_1068_, lean_object* v_tail_1069_, uint8_t v___x_1070_, lean_object* v_x_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___y_1082_; uint8_t v___y_1083_; 
v___x_1077_ = lean_unsigned_to_nat(1u);
v___x_1078_ = lean_mk_empty_array_with_capacity(v___x_1077_);
lean_inc_ref(v_x_1071_);
v___x_1079_ = lean_array_push(v___x_1078_, v_x_1071_);
lean_inc_ref(v___x_1079_);
v___x_1080_ = l_Lean_Expr_beta(v_arg_1065_, v___x_1079_);
v___x_1081_ = lean_array_push(v_args_1066_, v_x_1071_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(v_type_1067_, v_packedDomain_1068_, v___x_1080_, v___x_1081_, v_tail_1069_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
uint8_t v___x_1084_; uint8_t v___x_1085_; lean_object* v___y_1086_; uint8_t v___y_1087_; 
v___x_1084_ = 0;
v___x_1085_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1079_, v___y_1082_, v___x_1084_, v___x_1070_, v___x_1070_, v___x_1085_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
v___y_1086_ = _res.v0;
v___y_1087_ = _res.v1;
}
lean_dec_ref(v___x_1079_);
struct lean_results_1 _res = {v___y_1086_, v___y_1087_};
return _res;
}
else
{
lean_dec_ref(v___x_1079_);
struct lean_results_1 _res = {v___y_1082_, v___y_1083_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___boxed(lean_object* v_type_1088_, lean_object* v_packedDomain_1089_, lean_object* v_domain_1090_, lean_object* v_args_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(v_type_1088_, v_packedDomain_1089_, v_domain_1090_, v_args_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_, v_a_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v_a_1096_);
lean_dec_ref(v_a_1095_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
return v_res_1098_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__0));
v___x_1101_ = l_Lean_stringToMessageData(v___x_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType(lean_object* v_varNames_1102_, lean_object* v_type_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; uint8_t v___x_1119_; 
v___x_1119_ = l_Lean_Expr_isForall(v_type_1103_);
if (v___x_1119_ == 0)
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___y_1123_; uint8_t v___y_1124_; uint8_t v_tag_1125_; 
lean_dec_ref(v_varNames_1102_);
v___x_1120_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1);
v___x_1121_ = l_Lean_MessageData_ofExpr(v_type_1103_);
v___x_1122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1122_, 0, v___x_1120_);
lean_ctor_set(v___x_1122_, 1, v___x_1121_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1122_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_);
v___y_1123_ = _res.v0;
v___y_1124_ = _res.v1;
}
v_tag_1125_ = 1;
struct lean_results_1 _res = {v___y_1123_, v_tag_1125_};
return _res;
}
else
{
v___y_1110_ = v_a_1104_;
v___y_1111_ = v_a_1105_;
v___y_1112_ = v_a_1106_;
v___y_1113_ = v_a_1107_;
goto v___jp_1109_;
}
v___jp_1109_:
{
lean_object* v_packedDomain_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v_packedDomain_1114_ = l_Lean_Expr_bindingDomain_x21(v_type_1103_);
v___x_1115_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v___x_1116_ = lean_array_to_list(v_varNames_1102_);
lean_inc_ref(v_packedDomain_1114_);
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go(v_type_1103_, v_packedDomain_1114_, v_packedDomain_1114_, v___x_1115_, v___x_1116_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___boxed(lean_object* v_varNames_1126_, lean_object* v_type_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v_res_1133_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType(v_varNames_1126_, v_type_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_);
v_res_1133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1133_, 0, _res.v0);
}
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
return v_res_1133_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1(void){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__0));
v___x_1136_ = l_Lean_stringToMessageData(v___x_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0(lean_object* v_args_1137_, lean_object* v_e_1138_, lean_object* v_packedDomain_1139_, lean_object* v_tail_1140_, lean_object* v_x_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
lean_object* v_dummy_1147_; lean_object* v___x_1148_; lean_object* v___y_1149_; uint8_t v___y_1150_; 
v_dummy_1147_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType_go___lam__0___closed__0);
lean_inc_ref(v_x_1141_);
v___x_1148_ = lean_array_push(v_args_1137_, v_x_1141_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(v_e_1138_, v_packedDomain_1139_, v_dummy_1147_, v___x_1148_, v_tail_1140_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
if (v___y_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; uint8_t v___x_1155_; uint8_t v___x_1156_; lean_object* v___y_1157_; uint8_t v___y_1158_; 
v___x_1151_ = lean_unsigned_to_nat(1u);
v___x_1152_ = lean_mk_empty_array_with_capacity(v___x_1151_);
v___x_1153_ = lean_array_push(v___x_1152_, v_x_1141_);
v___x_1154_ = 0;
v___x_1155_ = 1;
v___x_1156_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1153_, v___y_1149_, v___x_1154_, v___x_1155_, v___x_1154_, v___x_1155_, v___x_1156_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v___y_1157_ = _res.v0;
v___y_1158_ = _res.v1;
}
lean_dec_ref(v___x_1153_);
struct lean_results_1 _res = {v___y_1157_, v___y_1158_};
return _res;
}
else
{
lean_dec_ref(v_x_1141_);
struct lean_results_1 _res = {v___y_1149_, v___y_1150_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0___boxed(lean_object* v_args_1159_, lean_object* v_e_1160_, lean_object* v_packedDomain_1161_, lean_object* v_tail_1162_, lean_object* v_x_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0(v_args_1159_, v_e_1160_, v_packedDomain_1161_, v_tail_1162_, v_x_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
v_res_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1169_, 0, _res.v0);
}
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1___boxed(lean_object* v_arg_1170_, lean_object* v_args_1171_, lean_object* v_e_1172_, lean_object* v_packedDomain_1173_, lean_object* v_tail_1174_, lean_object* v___x_1175_, lean_object* v_x_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v___x_640__boxed_1182_; lean_object* v_res_1183_; 
v___x_640__boxed_1182_ = lean_unbox(v___x_1175_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1(v_arg_1170_, v_args_1171_, v_e_1172_, v_packedDomain_1173_, v_tail_1174_, v___x_640__boxed_1182_, v_x_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
return v_res_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(lean_object* v_e_1184_, lean_object* v_packedDomain_1185_, lean_object* v_domain_1186_, lean_object* v_args_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v___y_1197_; lean_object* v___y_1198_; 
if (!lean_is_scalar(v_a_1188_))
{
lean_object* v_tail_1210_; 
v_tail_1210_ = lean_ctor_get(v_a_1188_, 1);
lean_inc(v_tail_1210_);
if (lean_obj_tag(v_tail_1210_) == 0)
{
lean_object* v_head_1211_; lean_object* v___f_1212_; 
v_head_1211_ = lean_ctor_get(v_a_1188_, 0);
lean_inc(v_head_1211_);
lean_dec_ref_known(v_a_1188_, 2);
v___f_1212_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1212_, 0, v_args_1187_);
lean_closure_set(v___f_1212_, 1, v_e_1184_);
lean_closure_set(v___f_1212_, 2, v_packedDomain_1185_);
lean_closure_set(v___f_1212_, 3, v_tail_1210_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_1211_, v_domain_1186_, v___f_1212_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
}
else
{
lean_object* v_head_1215_; lean_object* v___x_1216_; uint8_t v___x_1217_; 
v_head_1215_ = lean_ctor_get(v_a_1188_, 0);
lean_inc(v_head_1215_);
lean_dec_ref_known(v_a_1188_, 2);
v___x_1216_ = l_Lean_Expr_cleanupAnnotations(v_domain_1186_);
v___x_1217_ = l_Lean_Expr_isApp(v___x_1216_);
if (v___x_1217_ == 0)
{
lean_dec_ref(v___x_1216_);
lean_dec(v_head_1215_);
lean_dec(v_tail_1210_);
lean_dec_ref(v_args_1187_);
lean_dec_ref(v_packedDomain_1185_);
lean_dec_ref(v_e_1184_);
v___y_1195_ = v_a_1189_;
v___y_1196_ = v_a_1190_;
v___y_1197_ = v_a_1191_;
v___y_1198_ = v_a_1192_;
goto v___jp_1194_;
}
else
{
lean_object* v___x_1218_; uint8_t v___x_1219_; 
v___x_1218_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1216_);
v___x_1219_ = l_Lean_Expr_isApp(v___x_1218_);
if (v___x_1219_ == 0)
{
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___x_1216_);
lean_dec(v_head_1215_);
lean_dec(v_tail_1210_);
lean_dec_ref(v_args_1187_);
lean_dec_ref(v_packedDomain_1185_);
lean_dec_ref(v_e_1184_);
v___y_1195_ = v_a_1189_;
v___y_1196_ = v_a_1190_;
v___y_1197_ = v_a_1191_;
v___y_1198_ = v_a_1192_;
goto v___jp_1194_;
}
else
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1218_);
v___x_1221_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ArgsPacker_Unary_packType_spec__0___closed__1));
v___x_1222_ = l_Lean_Expr_isConstOf(v___x_1220_, v___x_1221_);
lean_dec_ref(v___x_1220_);
if (v___x_1222_ == 0)
{
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___x_1216_);
lean_dec(v_head_1215_);
lean_dec(v_tail_1210_);
lean_dec_ref(v_args_1187_);
lean_dec_ref(v_packedDomain_1185_);
lean_dec_ref(v_e_1184_);
v___y_1195_ = v_a_1189_;
v___y_1196_ = v_a_1190_;
v___y_1197_ = v_a_1191_;
v___y_1198_ = v_a_1192_;
goto v___jp_1194_;
}
else
{
lean_object* v_arg_1223_; lean_object* v_arg_1224_; lean_object* v___x_1225_; lean_object* v___f_1226_; 
lean_dec_ref(v_domain_1186_);
v_arg_1223_ = lean_ctor_get(v___x_1216_, 1);
lean_inc_ref(v_arg_1223_);
lean_dec_ref(v___x_1216_);
v_arg_1224_ = lean_ctor_get(v___x_1218_, 1);
lean_inc_ref(v_arg_1224_);
lean_dec_ref(v___x_1218_);
v___x_1225_ = lean_box(v___x_1222_);
v___f_1226_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1___boxed), 12, 6);
lean_closure_set(v___f_1226_, 0, v_arg_1223_);
lean_closure_set(v___f_1226_, 1, v_args_1187_);
lean_closure_set(v___f_1226_, 2, v_e_1184_);
lean_closure_set(v___f_1226_, 3, v_packedDomain_1185_);
lean_closure_set(v___f_1226_, 4, v_tail_1210_);
lean_closure_set(v___f_1226_, 5, v___x_1225_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_head_1215_, v_arg_1224_, v___f_1226_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
}
}
}
}
}
else
{
lean_object* v_packedArg_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v_tag_1209_; 
lean_dec_ref(v_domain_1186_);
v_packedArg_1204_ = l_Lean_Meta_ArgsPacker_Unary_pack(v_packedDomain_1185_, v_args_1187_);
lean_dec_ref(v_args_1187_);
lean_dec_ref(v_packedDomain_1185_);
v___x_1205_ = lean_unsigned_to_nat(1u);
v___x_1206_ = lean_mk_empty_array_with_capacity(v___x_1205_);
v___x_1207_ = lean_array_push(v___x_1206_, v_packedArg_1204_);
v___x_1208_ = l_Lean_Expr_beta(v_e_1184_, v___x_1207_);
v_tag_1209_ = 0;
struct lean_results_1 _res = {v___x_1208_, v_tag_1209_};
return _res;
}
v___jp_1194_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1199_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___closed__1);
v___x_1200_ = l_Lean_MessageData_ofExpr(v_domain_1186_);
v___x_1201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1199_);
lean_ctor_set(v___x_1201_, 1, v___x_1200_);
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1201_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___lam__1(lean_object* v_arg_1229_, lean_object* v_args_1230_, lean_object* v_e_1231_, lean_object* v_packedDomain_1232_, lean_object* v_tail_1233_, uint8_t v___x_1234_, lean_object* v_x_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v___x_1241_ = lean_unsigned_to_nat(1u);
v___x_1242_ = lean_mk_empty_array_with_capacity(v___x_1241_);
lean_inc_ref(v_x_1235_);
v___x_1243_ = lean_array_push(v___x_1242_, v_x_1235_);
lean_inc_ref(v___x_1243_);
v___x_1244_ = l_Lean_Expr_beta(v_arg_1229_, v___x_1243_);
v___x_1245_ = lean_array_push(v_args_1230_, v_x_1235_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(v_e_1231_, v_packedDomain_1232_, v___x_1244_, v___x_1245_, v_tail_1233_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
uint8_t v___x_1248_; uint8_t v___x_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v___x_1248_ = 0;
v___x_1249_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1243_, v___y_1246_, v___x_1248_, v___x_1234_, v___x_1248_, v___x_1234_, v___x_1249_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
lean_dec_ref(v___x_1243_);
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
else
{
lean_dec_ref(v___x_1243_);
struct lean_results_1 _res = {v___y_1246_, v___y_1247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go___boxed(lean_object* v_e_1252_, lean_object* v_packedDomain_1253_, lean_object* v_domain_1254_, lean_object* v_args_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
lean_object* v_res_1262_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(v_e_1252_, v_packedDomain_1253_, v_domain_1254_, v_args_1255_, v_a_1256_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v_res_1262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1262_, 0, _res.v0);
}
lean_dec(v_a_1260_);
lean_dec_ref(v_a_1259_);
lean_dec(v_a_1258_);
lean_dec_ref(v_a_1257_);
return v_res_1262_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__0));
v___x_1265_ = l_Lean_stringToMessageData(v___x_1264_);
return v___x_1265_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2(void){
_start:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1266_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Unary_pack___closed__2, &l_Lean_Meta_ArgsPacker_Unary_pack___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Unary_pack___closed__2);
v___x_1267_ = lean_unsigned_to_nat(1u);
v___x_1268_ = lean_mk_empty_array_with_capacity(v___x_1267_);
v___x_1269_ = lean_array_push(v___x_1268_, v___x_1266_);
return v___x_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry(lean_object* v_varNames_1270_, lean_object* v_e_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; uint8_t v___x_1279_; 
v___x_1277_ = lean_array_get_size(v_varNames_1270_);
v___x_1278_ = lean_unsigned_to_nat(0u);
v___x_1279_ = lean_nat_dec_eq(v___x_1277_, v___x_1278_);
if (v___x_1279_ == 0)
{
lean_object* v___x_1280_; 
lean_inc_ref(v_e_1271_);
v___x_1280_ = lean_infer_type(v_e_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_);
if (lean_ptr_tag(v___x_1280_) == 0)
{
lean_object* v_a_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v_a_1281_ = lean_ctor_get(v___x_1280_, 0);
lean_inc(v_a_1281_);
lean_dec_ref_known(v___x_1280_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_a_1281_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_object* v___y_1285_; lean_object* v___y_1286_; lean_object* v___y_1287_; lean_object* v___y_1288_; uint8_t v___x_1294_; 
v___x_1294_ = l_Lean_Expr_isForall(v___y_1282_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___y_1298_; uint8_t v___y_1299_; uint8_t v_tag_1300_; 
lean_dec_ref(v_e_1271_);
lean_dec_ref(v_varNames_1270_);
v___x_1295_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__1);
v___x_1296_ = l_Lean_MessageData_ofExpr(v___y_1282_);
v___x_1297_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1297_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_);
v___y_1298_ = _res.v0;
v___y_1299_ = _res.v1;
}
v_tag_1300_ = 1;
struct lean_results_1 _res = {v___y_1298_, v_tag_1300_};
return _res;
}
else
{
v___y_1285_ = v_a_1272_;
v___y_1286_ = v_a_1273_;
v___y_1287_ = v_a_1274_;
v___y_1288_ = v_a_1275_;
goto v___jp_1284_;
}
v___jp_1284_:
{
lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1289_ = l_Lean_Expr_bindingDomain_x21(v___y_1282_);
lean_dec(v___y_1282_);
v___x_1290_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v___x_1291_ = lean_array_to_list(v_varNames_1270_);
lean_inc_ref(v___x_1289_);
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry_go(v_e_1271_, v___x_1289_, v___x_1289_, v___x_1290_, v___x_1291_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
}
}
else
{
lean_dec_ref(v_e_1271_);
lean_dec_ref(v_varNames_1270_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1271_);
lean_dec_ref(v_varNames_1270_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1280_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1280_);
lean_dec_ref(v___x_1280_);
return _res;
}
}
else
{
lean_object* v___x_1301_; lean_object* v___x_1302_; uint8_t v_tag_1303_; 
lean_dec_ref(v_varNames_1270_);
v___x_1301_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___closed__2);
v___x_1302_ = l_Lean_Expr_beta(v_e_1271_, v___x_1301_);
v_tag_1303_ = 0;
struct lean_results_1 _res = {v___x_1302_, v_tag_1303_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry___boxed(lean_object* v_varNames_1304_, lean_object* v_e_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry(v_varNames_1304_, v_e_1305_, v_a_1306_, v_a_1307_, v_a_1308_, v_a_1309_);
v_res_1311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1311_, 0, _res.v0);
}
lean_dec(v_a_1309_);
lean_dec_ref(v_a_1308_);
lean_dec(v_a_1307_);
lean_dec_ref(v_a_1306_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(lean_object* v_n_1312_){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1313_ = lean_unsigned_to_nat(1u);
v___x_1314_ = lean_nat_shiftr(v_n_1312_, v___x_1313_);
return v___x_1314_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft___boxed(lean_object* v_n_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v_n_1315_);
lean_dec(v_n_1315_);
return v_res_1316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_packType(lean_object* v_ds_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; uint8_t v___x_1328_; 
v___x_1326_ = lean_array_get_size(v_ds_1320_);
v___x_1327_ = lean_unsigned_to_nat(1u);
v___x_1328_ = lean_nat_dec_le(v___x_1326_, v___x_1327_);
if (v___x_1328_ == 0)
{
lean_object* v_k_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___y_1332_; uint8_t v___y_1333_; 
v_k_1329_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v___x_1326_);
v___x_1330_ = lean_unsigned_to_nat(0u);
lean_inc(v_k_1329_);
v___x_1331_ = l_Array_extract___redArg(v_ds_1320_, v___x_1330_, v_k_1329_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_packType(v___x_1331_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
v___y_1332_ = _res.v0;
v___y_1333_ = _res.v1;
}
lean_dec_ref(v___x_1331_);
if (v___y_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v___y_1335_; uint8_t v___y_1336_; 
v___x_1334_ = l_Array_extract___redArg(v_ds_1320_, v_k_1329_, v___x_1326_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_packType(v___x_1334_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
lean_dec_ref(v___x_1334_);
if (v___y_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1337_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1));
v___x_1338_ = lean_unsigned_to_nat(2u);
v___x_1339_ = lean_mk_empty_array_with_capacity(v___x_1338_);
v___x_1340_ = lean_array_push(v___x_1339_, v___y_1332_);
v___x_1341_ = lean_array_push(v___x_1340_, v___y_1335_);
return l_Lean_Meta_mkAppM(v___x_1337_, v___x_1341_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_);
}
else
{
lean_dec(v___y_1332_);
struct lean_results_1 _res = {v___y_1335_, v___y_1336_};
return _res;
}
}
else
{
lean_dec(v_k_1329_);
struct lean_results_1 _res = {v___y_1332_, v___y_1333_};
return _res;
}
}
else
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; uint8_t v_tag_1347_; 
v___x_1344_ = l_Lean_instInhabitedExpr;
v___x_1345_ = lean_unsigned_to_nat(0u);
v___x_1346_ = lean_array_get_borrowed(v___x_1344_, v_ds_1320_, v___x_1345_);
v_tag_1347_ = 0;
lean_inc(v___x_1346_);
struct lean_results_1 _res = {v___x_1346_, v_tag_1347_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_packType___boxed(lean_object* v_ds_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_){
_start:
{
lean_object* v_res_1354_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_packType(v_ds_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_);
v_res_1354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1354_, 0, _res.v0);
}
lean_dec(v_a_1352_);
lean_dec_ref(v_a_1351_);
lean_dec(v_a_1350_);
lean_dec_ref(v_a_1349_);
lean_dec_ref(v_ds_1348_);
return v_res_1354_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__0));
v___x_1357_ = l_Lean_stringToMessageData(v___x_1356_);
return v___x_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(lean_object* v_n_1358_, lean_object* v_type_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_){
_start:
{
lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; lean_object* v___y_1369_; lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_nat_dec_eq(v_n_1358_, v___x_1375_);
if (v___x_1376_ == 0)
{
lean_object* v___x_1377_; uint8_t v___x_1378_; 
v___x_1377_ = lean_unsigned_to_nat(1u);
v___x_1378_ = lean_nat_dec_eq(v_n_1358_, v___x_1377_);
if (v___x_1378_ == 0)
{
lean_object* v___y_1379_; uint8_t v___y_1380_; 
lean_inc_ref(v_type_1359_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_type_1359_, v_a_1361_);
v___y_1379_ = _res.v0;
v___y_1380_ = _res.v1;
}
if (v___y_1380_ == 0)
{
lean_object* v___x_1381_; uint8_t v___x_1382_; 
v___x_1381_ = l_Lean_Expr_cleanupAnnotations(v___y_1379_);
lean_dec(v___y_1379_);
v___x_1382_ = l_Lean_Expr_isApp(v___x_1381_);
if (v___x_1382_ == 0)
{
lean_dec_ref(v___x_1381_);
v___y_1366_ = v_a_1360_;
v___y_1367_ = v_a_1361_;
v___y_1368_ = v_a_1362_;
v___y_1369_ = v_a_1363_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1383_; uint8_t v___x_1384_; 
v___x_1383_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1381_);
v___x_1384_ = l_Lean_Expr_isApp(v___x_1383_);
if (v___x_1384_ == 0)
{
lean_dec_ref(v___x_1383_);
lean_dec_ref(v___x_1381_);
v___y_1366_ = v_a_1360_;
v___y_1367_ = v_a_1361_;
v___y_1368_ = v_a_1362_;
v___y_1369_ = v_a_1363_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; 
v___x_1385_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1383_);
v___x_1386_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1));
v___x_1387_ = l_Lean_Expr_isConstOf(v___x_1385_, v___x_1386_);
lean_dec_ref(v___x_1385_);
if (v___x_1387_ == 0)
{
lean_dec_ref(v___x_1383_);
lean_dec_ref(v___x_1381_);
v___y_1366_ = v_a_1360_;
v___y_1367_ = v_a_1361_;
v___y_1368_ = v_a_1362_;
v___y_1369_ = v_a_1363_;
goto v___jp_1365_;
}
else
{
lean_object* v_arg_1388_; lean_object* v_arg_1389_; lean_object* v___x_1390_; lean_object* v___y_1391_; uint8_t v___y_1392_; 
lean_dec_ref(v_type_1359_);
v_arg_1388_ = lean_ctor_get(v___x_1381_, 1);
lean_inc_ref(v_arg_1388_);
lean_dec_ref(v___x_1381_);
v_arg_1389_ = lean_ctor_get(v___x_1383_, 1);
lean_inc_ref(v_arg_1389_);
lean_dec_ref(v___x_1383_);
v___x_1390_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v_n_1358_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v___x_1390_, v_arg_1389_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
v___y_1391_ = _res.v0;
v___y_1392_ = _res.v1;
}
if (v___y_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___y_1394_; uint8_t v___y_1395_; 
v___x_1393_ = lean_nat_sub(v_n_1358_, v___x_1390_);
lean_dec(v___x_1390_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v___x_1393_, v_arg_1388_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
v___y_1394_ = _res.v0;
v___y_1395_ = _res.v1;
}
lean_dec(v___x_1393_);
if (v___y_1395_ == 0)
{
lean_object* v___x_1396_; uint8_t v_tag_1397_; 
v___x_1396_ = l_List_appendTR___redArg(v___y_1391_, v___y_1394_);
v_tag_1397_ = 0;
struct lean_results_1 _res = {v___x_1396_, v_tag_1397_};
return _res;
}
else
{
lean_dec(v___y_1391_);
struct lean_results_1 _res = {v___y_1394_, v___y_1395_};
return _res;
}
}
else
{
lean_dec(v___x_1390_);
lean_dec_ref(v_arg_1388_);
struct lean_results_1 _res = {v___y_1391_, v___y_1392_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1398_; 
lean_dec_ref(v_type_1359_);
v_tag_1398_ = 1;
struct lean_results_1 _res = {v___y_1379_, v_tag_1398_};
return _res;
}
}
else
{
lean_object* v___x_1399_; lean_object* v___x_1400_; uint8_t v_tag_1401_; 
v___x_1399_ = lean_box(0);
v___x_1400_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1400_, 0, v_type_1359_);
lean_ctor_set(v___x_1400_, 1, v___x_1399_);
v_tag_1401_ = 0;
struct lean_results_1 _res = {v___x_1400_, v_tag_1401_};
return _res;
}
}
else
{
lean_object* v___x_1402_; uint8_t v_tag_1403_; 
lean_dec_ref(v_type_1359_);
v___x_1402_ = lean_box(0);
v_tag_1403_ = 0;
struct lean_results_1 _res = {v___x_1402_, v_tag_1403_};
return _res;
}
v___jp_1365_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1370_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___closed__1);
v___x_1371_ = l_Lean_MessageData_ofExpr(v_type_1359_);
v___x_1372_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1370_);
lean_ctor_set(v___x_1372_, 1, v___x_1371_);
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1372_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType___boxed(lean_object* v_n_1404_, lean_object* v_type_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_){
_start:
{
lean_object* v_res_1411_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v_n_1404_, v_type_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v_res_1411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1411_, 0, _res.v0);
}
lean_dec(v_a_1409_);
lean_dec_ref(v_a_1408_);
lean_dec(v_a_1407_);
lean_dec_ref(v_a_1406_);
lean_dec(v_n_1404_);
return v_res_1411_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2(void){
_start:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1414_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__1));
v___x_1415_ = lean_unsigned_to_nat(4u);
v___x_1416_ = lean_unsigned_to_nat(287u);
v___x_1417_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__0));
v___x_1418_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_1419_ = l_mkPanicMessageWithDecl(v___x_1418_, v___x_1417_, v___x_1416_, v___x_1415_, v___x_1414_);
return v___x_1419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_pack(lean_object* v_numFuncs_1428_, lean_object* v_domain_1429_, lean_object* v_fidx_1430_, lean_object* v_arg_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_){
_start:
{
lean_object* v___x_1437_; uint8_t v___x_1438_; 
v___x_1437_ = lean_unsigned_to_nat(1u);
v___x_1438_ = lean_nat_dec_le(v_numFuncs_1428_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; lean_object* v_f_1441_; lean_object* v_args_1442_; lean_object* v___y_1443_; lean_object* v___y_1444_; lean_object* v___y_1445_; lean_object* v___y_1446_; lean_object* v___y_1477_; uint8_t v___y_1478_; 
v___x_1439_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_domain_1429_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1479_; uint8_t v___x_1480_; 
v___x_1479_ = l_Lean_Expr_getAppFn(v___y_1477_);
v___x_1480_ = l_Lean_Expr_isApp(v___y_1477_);
if (v___x_1480_ == 0)
{
lean_object* v___x_1481_; 
lean_dec(v___y_1477_);
v___x_1481_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v_f_1441_ = v___x_1479_;
v_args_1442_ = v___x_1481_;
v___y_1443_ = v_a_1432_;
v___y_1444_ = v_a_1433_;
v___y_1445_ = v_a_1434_;
v___y_1446_ = v_a_1435_;
goto v___jp_1440_;
}
else
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1482_ = l_Lean_Expr_getAppNumArgs(v___y_1477_);
v___x_1483_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1482_, v___y_1477_);
lean_dec(v___y_1477_);
lean_dec(v___x_1482_);
v_f_1441_ = v___x_1479_;
v_args_1442_ = v___x_1483_;
v___y_1443_ = v_a_1432_;
v___y_1444_ = v_a_1433_;
v___y_1445_ = v_a_1434_;
v___y_1446_ = v_a_1435_;
goto v___jp_1440_;
}
}
else
{
lean_dec_ref(v_arg_1431_);
struct lean_results_1 _res = {v___y_1477_, v___y_1478_};
return _res;
}
v___jp_1440_:
{
lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1447_ = lean_array_get_size(v_args_1442_);
v___x_1448_ = lean_unsigned_to_nat(2u);
v___x_1449_ = lean_nat_dec_eq(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
lean_dec_ref(v_args_1442_);
lean_dec_ref(v_f_1441_);
lean_dec_ref(v_arg_1431_);
v___x_1450_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2, &l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2_once, _init_l_Lean_Meta_ArgsPacker_Mutual_pack___closed__2);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_1450_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
}
else
{
lean_object* v___x_1453_; uint8_t v___x_1454_; 
v___x_1453_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v_numFuncs_1428_);
v___x_1454_ = lean_nat_dec_lt(v_fidx_1430_, v___x_1453_);
if (v___x_1454_ == 0)
{
lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___y_1458_; uint8_t v___y_1459_; 
v___x_1455_ = lean_nat_sub(v_numFuncs_1428_, v___x_1453_);
v___x_1456_ = lean_array_get(v___x_1439_, v_args_1442_, v___x_1437_);
v___x_1457_ = lean_nat_sub(v_fidx_1430_, v___x_1453_);
lean_dec(v___x_1453_);
lean_inc(v___x_1456_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v___x_1455_, v___x_1456_, v___x_1457_, v_arg_1431_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
lean_dec(v___x_1457_);
lean_dec(v___x_1455_);
if (v___y_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; uint8_t v_tag_1466_; 
v___x_1460_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4));
v___x_1461_ = l_Lean_Expr_constLevels_x21(v_f_1441_);
lean_dec_ref(v_f_1441_);
v___x_1462_ = l_Lean_mkConst(v___x_1460_, v___x_1461_);
v___x_1463_ = lean_unsigned_to_nat(0u);
v___x_1464_ = lean_array_get(v___x_1439_, v_args_1442_, v___x_1463_);
lean_dec_ref(v_args_1442_);
v___x_1465_ = l_Lean_mkApp3(v___x_1462_, v___x_1464_, v___x_1456_, v___y_1458_);
v_tag_1466_ = 0;
struct lean_results_1 _res = {v___x_1465_, v_tag_1466_};
return _res;
}
else
{
lean_dec(v___x_1456_);
lean_dec_ref(v_args_1442_);
lean_dec_ref(v_f_1441_);
struct lean_results_1 _res = {v___y_1458_, v___y_1459_};
return _res;
}
}
else
{
lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___y_1469_; uint8_t v___y_1470_; 
v___x_1467_ = lean_unsigned_to_nat(0u);
v___x_1468_ = lean_array_get(v___x_1439_, v_args_1442_, v___x_1467_);
lean_inc(v___x_1468_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v___x_1453_, v___x_1468_, v_fidx_1430_, v_arg_1431_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
lean_dec(v___x_1453_);
if (v___y_1470_ == 0)
{
lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v_tag_1476_; 
v___x_1471_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6));
v___x_1472_ = l_Lean_Expr_constLevels_x21(v_f_1441_);
lean_dec_ref(v_f_1441_);
v___x_1473_ = l_Lean_mkConst(v___x_1471_, v___x_1472_);
v___x_1474_ = lean_array_get(v___x_1439_, v_args_1442_, v___x_1437_);
lean_dec_ref(v_args_1442_);
v___x_1475_ = l_Lean_mkApp3(v___x_1473_, v___x_1468_, v___x_1474_, v___y_1469_);
v_tag_1476_ = 0;
struct lean_results_1 _res = {v___x_1475_, v_tag_1476_};
return _res;
}
else
{
lean_dec(v___x_1468_);
lean_dec_ref(v_args_1442_);
lean_dec_ref(v_f_1441_);
struct lean_results_1 _res = {v___y_1469_, v___y_1470_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1484_; 
lean_dec_ref(v_domain_1429_);
v_tag_1484_ = 0;
struct lean_results_1 _res = {v_arg_1431_, v_tag_1484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_pack___boxed(lean_object* v_numFuncs_1485_, lean_object* v_domain_1486_, lean_object* v_fidx_1487_, lean_object* v_arg_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_){
_start:
{
lean_object* v_res_1494_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v_numFuncs_1485_, v_domain_1486_, v_fidx_1487_, v_arg_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_);
v_res_1494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1494_, 0, _res.v0);
}
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
lean_dec(v_a_1490_);
lean_dec_ref(v_a_1489_);
lean_dec(v_fidx_1487_);
lean_dec(v_numFuncs_1485_);
return v_res_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_unpack(lean_object* v_numFuncs_1495_, lean_object* v_e_1496_){
_start:
{
lean_object* v___x_1497_; uint8_t v___x_1498_; 
v___x_1497_ = lean_unsigned_to_nat(1u);
v___x_1498_ = lean_nat_dec_le(v_numFuncs_1495_, v___x_1497_);
if (v___x_1498_ == 0)
{
lean_object* v_k_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
v_k_1499_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v_numFuncs_1495_);
v___x_1500_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6));
v___x_1501_ = lean_unsigned_to_nat(3u);
v___x_1502_ = l_Lean_Expr_isAppOfArity(v_e_1496_, v___x_1500_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4));
v___x_1504_ = l_Lean_Expr_isAppOfArity(v_e_1496_, v___x_1503_, v___x_1501_);
if (v___x_1504_ == 0)
{
lean_object* v___x_1505_; 
lean_dec(v_k_1499_);
lean_dec_ref(v_e_1496_);
lean_dec(v_numFuncs_1495_);
v___x_1505_ = lean_box(0);
return v___x_1505_;
}
else
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1506_ = lean_nat_sub(v_numFuncs_1495_, v_k_1499_);
lean_dec(v_numFuncs_1495_);
v___x_1507_ = lean_unsigned_to_nat(2u);
v___x_1508_ = l_Lean_Expr_getAppNumArgs(v_e_1496_);
v___x_1509_ = lean_nat_sub(v___x_1508_, v___x_1507_);
lean_dec(v___x_1508_);
v___x_1510_ = lean_nat_sub(v___x_1509_, v___x_1497_);
lean_dec(v___x_1509_);
v___x_1511_ = l_Lean_Expr_getRevArg_x21(v_e_1496_, v___x_1510_);
lean_dec_ref(v_e_1496_);
v___x_1512_ = l_Lean_Meta_ArgsPacker_Mutual_unpack(v___x_1506_, v___x_1511_);
if (!lean_is_scalar(v___x_1512_))
{
lean_object* v_val_1513_; lean_object* v___x_1515_; uint8_t v_isShared_1516_; uint8_t v_isSharedCheck_1530_; 
v_val_1513_ = lean_ctor_get(v___x_1512_, 0);
v_isSharedCheck_1530_ = !lean_is_exclusive(v___x_1512_);
if (v_isSharedCheck_1530_ == 0)
{
v___x_1515_ = v___x_1512_;
v_isShared_1516_ = v_isSharedCheck_1530_;
goto v_resetjp_1514_;
}
else
{
lean_inc(v_val_1513_);
lean_dec(v___x_1512_);
v___x_1515_ = lean_box(0);
v_isShared_1516_ = v_isSharedCheck_1530_;
goto v_resetjp_1514_;
}
v_resetjp_1514_:
{
lean_object* v_fst_1517_; lean_object* v_snd_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1529_; 
v_fst_1517_ = lean_ctor_get(v_val_1513_, 0);
v_snd_1518_ = lean_ctor_get(v_val_1513_, 1);
v_isSharedCheck_1529_ = !lean_is_exclusive(v_val_1513_);
if (v_isSharedCheck_1529_ == 0)
{
v___x_1520_ = v_val_1513_;
v_isShared_1521_ = v_isSharedCheck_1529_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_snd_1518_);
lean_inc(v_fst_1517_);
lean_dec(v_val_1513_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1529_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1522_; lean_object* v___x_1524_; 
v___x_1522_ = lean_nat_add(v_k_1499_, v_fst_1517_);
lean_dec(v_fst_1517_);
lean_dec(v_k_1499_);
if (v_isShared_1521_ == 0)
{
lean_ctor_set(v___x_1520_, 0, v___x_1522_);
v___x_1524_ = v___x_1520_;
goto v_reusejp_1523_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v___x_1522_);
lean_ctor_set(v_reuseFailAlloc_1528_, 1, v_snd_1518_);
v___x_1524_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1523_;
}
v_reusejp_1523_:
{
lean_object* v___x_1526_; 
if (v_isShared_1516_ == 0)
{
lean_ctor_set(v___x_1515_, 0, v___x_1524_);
v___x_1526_ = v___x_1515_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v___x_1524_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
}
else
{
lean_dec(v_k_1499_);
return v___x_1512_;
}
}
}
else
{
lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
lean_dec(v_numFuncs_1495_);
v___x_1531_ = lean_unsigned_to_nat(2u);
v___x_1532_ = l_Lean_Expr_getAppNumArgs(v_e_1496_);
v___x_1533_ = lean_nat_sub(v___x_1532_, v___x_1531_);
lean_dec(v___x_1532_);
v___x_1534_ = lean_nat_sub(v___x_1533_, v___x_1497_);
lean_dec(v___x_1533_);
v___x_1535_ = l_Lean_Expr_getRevArg_x21(v_e_1496_, v___x_1534_);
lean_dec_ref(v_e_1496_);
v_numFuncs_1495_ = v_k_1499_;
v_e_1496_ = v___x_1535_;
goto _start;
}
}
else
{
lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
lean_dec(v_numFuncs_1495_);
v___x_1537_ = lean_unsigned_to_nat(0u);
v___x_1538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v_e_1496_);
v___x_1539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
return v___x_1539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn(lean_object* v_u_1543_, lean_object* v_xType_1544_, lean_object* v_x_1545_, lean_object* v_minor1_1546_, lean_object* v_minor2_1547_){
_start:
{
lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v_r_u2081_1569_; uint8_t v___x_1570_; 
v_r_u2081_1569_ = l_Lean_Expr_bindingBody_x21(v_minor1_1546_);
v___x_1570_ = l_Lean_Expr_hasLooseBVars(v_r_u2081_1569_);
if (v___x_1570_ == 0)
{
lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1571_ = l_Lean_Expr_bindingBody_x21(v_minor2_1547_);
v___x_1572_ = lean_expr_eqv(v_r_u2081_1569_, v___x_1571_);
lean_dec_ref(v___x_1571_);
if (v___x_1572_ == 0)
{
lean_dec_ref(v_r_u2081_1569_);
goto v___jp_1554_;
}
else
{
lean_dec_ref(v_minor2_1547_);
lean_dec_ref(v_minor1_1546_);
lean_dec_ref(v_x_1545_);
lean_dec_ref(v_xType_1544_);
lean_dec(v_u_1543_);
return v_r_u2081_1569_;
}
}
else
{
lean_dec_ref(v_r_u2081_1569_);
goto v___jp_1554_;
}
v___jp_1548_:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = l_Lean_mkAppN(v___y_1550_, v___y_1551_);
lean_dec_ref(v___y_1551_);
v___x_1553_ = l_Lean_mkApp4(v___x_1552_, v___y_1549_, v_x_1545_, v_minor1_1546_, v_minor2_1547_);
return v___x_1553_;
}
v___jp_1554_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; uint8_t v___x_1557_; lean_object* v_motive_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1555_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4));
lean_inc(v_u_1543_);
v___x_1556_ = l_Lean_mkSort(v_u_1543_);
v___x_1557_ = 0;
lean_inc_ref(v_xType_1544_);
v_motive_1558_ = l_Lean_Expr_lam___override(v___x_1555_, v_xType_1544_, v___x_1556_, v___x_1557_);
v___x_1559_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0));
v___x_1560_ = l_Lean_Level_succ___override(v_u_1543_);
v___x_1561_ = l_Lean_Expr_getAppFn(v_xType_1544_);
v___x_1562_ = l_Lean_Expr_constLevels_x21(v___x_1561_);
lean_dec_ref(v___x_1561_);
v___x_1563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1560_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = l_Lean_mkConst(v___x_1559_, v___x_1563_);
v___x_1565_ = l_Lean_Expr_isApp(v_xType_1544_);
if (v___x_1565_ == 0)
{
lean_object* v___x_1566_; 
lean_dec_ref(v_xType_1544_);
v___x_1566_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
v___y_1549_ = v_motive_1558_;
v___y_1550_ = v___x_1564_;
v___y_1551_ = v___x_1566_;
goto v___jp_1548_;
}
else
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1567_ = l_Lean_Expr_getAppNumArgs(v_xType_1544_);
v___x_1568_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1567_, v_xType_1544_);
lean_dec_ref(v_xType_1544_);
lean_dec(v___x_1567_);
v___y_1549_ = v_motive_1558_;
v___y_1550_ = v___x_1564_;
v___y_1551_ = v___x_1568_;
goto v___jp_1548_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2(void){
_start:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; 
v___x_1575_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__1));
v___x_1576_ = lean_unsigned_to_nat(4u);
v___x_1577_ = lean_unsigned_to_nat(334u);
v___x_1578_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__0));
v___x_1579_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_1580_ = l_mkPanicMessageWithDecl(v___x_1579_, v___x_1578_, v___x_1577_, v___x_1576_, v___x_1575_);
return v___x_1580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0(lean_object* v_types_1581_, lean_object* v_k_1582_, lean_object* v_u_1583_, lean_object* v___x_1584_, uint8_t v___x_1585_, uint8_t v___x_1586_, lean_object* v_x_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___y_1595_; uint8_t v___y_1596_; 
v___x_1593_ = lean_unsigned_to_nat(0u);
v___x_1594_ = l_Array_extract___redArg(v_types_1581_, v___x_1593_, v_k_1582_);
lean_inc_ref(v_x_1587_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(v_u_1583_, v___x_1594_, v_x_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1595_ = _res.v0;
v___y_1596_ = _res.v1;
}
if (v___y_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1598_; uint8_t v___x_1599_; lean_object* v___y_1600_; uint8_t v___y_1601_; 
v___x_1597_ = lean_mk_empty_array_with_capacity(v___x_1584_);
v___x_1598_ = lean_array_push(v___x_1597_, v_x_1587_);
v___x_1599_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1598_, v___y_1595_, v___x_1585_, v___x_1586_, v___x_1585_, v___x_1586_, v___x_1599_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
lean_dec_ref(v___x_1598_);
struct lean_results_1 _res = {v___y_1600_, v___y_1601_};
return _res;
}
else
{
lean_dec_ref(v_x_1587_);
struct lean_results_1 _res = {v___y_1595_, v___y_1596_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0___boxed(lean_object* v_types_1602_, lean_object* v_k_1603_, lean_object* v_u_1604_, lean_object* v___x_1605_, lean_object* v___x_1606_, lean_object* v___x_1607_, lean_object* v_x_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_){
_start:
{
uint8_t v___x_1317__boxed_1614_; uint8_t v___x_1318__boxed_1615_; lean_object* v_res_1616_; 
v___x_1317__boxed_1614_ = lean_unbox(v___x_1606_);
v___x_1318__boxed_1615_ = lean_unbox(v___x_1607_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0(v_types_1602_, v_k_1603_, v_u_1604_, v___x_1605_, v___x_1317__boxed_1614_, v___x_1318__boxed_1615_, v_x_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v___y_1612_);
lean_dec_ref(v___y_1611_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v___x_1605_);
lean_dec_ref(v_types_1602_);
return v_res_1616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1___boxed(lean_object* v_types_1617_, lean_object* v_k_1618_, lean_object* v___x_1619_, lean_object* v_u_1620_, lean_object* v___x_1621_, lean_object* v___x_1622_, lean_object* v___x_1623_, lean_object* v_x_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
uint8_t v___x_1301__boxed_1630_; uint8_t v___x_1302__boxed_1631_; lean_object* v_res_1632_; 
v___x_1301__boxed_1630_ = lean_unbox(v___x_1622_);
v___x_1302__boxed_1631_ = lean_unbox(v___x_1623_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1(v_types_1617_, v_k_1618_, v___x_1619_, v_u_1620_, v___x_1621_, v___x_1301__boxed_1630_, v___x_1302__boxed_1631_, v_x_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_);
v_res_1632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1632_, 0, _res.v0);
}
lean_dec(v___y_1628_);
lean_dec_ref(v___y_1627_);
lean_dec(v___y_1626_);
lean_dec_ref(v___y_1625_);
lean_dec(v___x_1621_);
lean_dec_ref(v_types_1617_);
return v_res_1632_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(lean_object* v_u_1633_, lean_object* v_types_1634_, lean_object* v_x_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1641_ = lean_array_get_size(v_types_1634_);
v___x_1642_ = lean_unsigned_to_nat(1u);
v___x_1643_ = lean_nat_dec_le(v___x_1641_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_object* v_k_1644_; lean_object* v___x_1645_; 
v_k_1644_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v___x_1641_);
lean_inc_ref(v_x_1635_);
v___x_1645_ = lean_infer_type(v_x_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_1646_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___x_1650_; uint8_t v___x_1651_; 
v___x_1649_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1));
v___x_1650_ = lean_unsigned_to_nat(2u);
v___x_1651_ = l_Lean_Expr_isAppOfArity(v___y_1647_, v___x_1649_, v___x_1650_);
if (v___x_1651_ == 0)
{
lean_object* v___x_1652_; 
lean_dec(v___y_1647_);
lean_dec(v_k_1644_);
lean_dec_ref(v_x_1635_);
lean_dec_ref(v_types_1634_);
lean_dec(v_u_1633_);
v___x_1652_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___closed__2);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_1652_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
}
else
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___f_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___f_1660_; lean_object* v___x_1661_; lean_object* v___y_1662_; uint8_t v___y_1663_; 
v___x_1655_ = lean_box(v___x_1643_);
v___x_1656_ = lean_box(v___x_1651_);
lean_inc_n(v_u_1633_, 2);
lean_inc(v_k_1644_);
lean_inc_ref(v_types_1634_);
v___f_1657_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__0___boxed), 12, 6);
lean_closure_set(v___f_1657_, 0, v_types_1634_);
lean_closure_set(v___f_1657_, 1, v_k_1644_);
lean_closure_set(v___f_1657_, 2, v_u_1633_);
lean_closure_set(v___f_1657_, 3, v___x_1642_);
lean_closure_set(v___f_1657_, 4, v___x_1655_);
lean_closure_set(v___f_1657_, 5, v___x_1656_);
v___x_1658_ = lean_box(v___x_1643_);
v___x_1659_ = lean_box(v___x_1651_);
v___f_1660_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1___boxed), 13, 7);
lean_closure_set(v___f_1660_, 0, v_types_1634_);
lean_closure_set(v___f_1660_, 1, v_k_1644_);
lean_closure_set(v___f_1660_, 2, v___x_1641_);
lean_closure_set(v___f_1660_, 3, v_u_1633_);
lean_closure_set(v___f_1660_, 4, v___x_1642_);
lean_closure_set(v___f_1660_, 5, v___x_1658_);
lean_closure_set(v___f_1660_, 6, v___x_1659_);
v___x_1661_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1661_, v_a_1638_, v_a_1639_);
v___y_1662_ = _res.v0;
v___y_1663_ = _res.v1;
}
if (v___y_1663_ == 0)
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___y_1666_; uint8_t v___y_1667_; 
v___x_1664_ = l_Lean_Expr_appFn_x21(v___y_1647_);
v___x_1665_ = l_Lean_Expr_appArg_x21(v___x_1664_);
lean_dec_ref(v___x_1664_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___y_1662_, v___x_1665_, v___f_1657_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v___y_1666_ = _res.v0;
v___y_1667_ = _res.v1;
}
if (v___y_1667_ == 0)
{
lean_object* v___y_1668_; uint8_t v___y_1669_; 
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1661_, v_a_1638_, v_a_1639_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v___x_1670_; lean_object* v___y_1671_; uint8_t v___y_1672_; 
v___x_1670_ = l_Lean_Expr_appArg_x21(v___y_1647_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___y_1668_, v___x_1670_, v___f_1660_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
v___y_1671_ = _res.v0;
v___y_1672_ = _res.v1;
}
if (v___y_1672_ == 0)
{
lean_object* v___x_1673_; uint8_t v_tag_1674_; 
v___x_1673_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn(v_u_1633_, v___y_1647_, v_x_1635_, v___y_1666_, v___y_1671_);
v_tag_1674_ = 0;
struct lean_results_1 _res = {v___x_1673_, v_tag_1674_};
return _res;
}
else
{
lean_dec(v___y_1666_);
lean_dec(v___y_1647_);
lean_dec_ref(v_x_1635_);
lean_dec(v_u_1633_);
struct lean_results_1 _res = {v___y_1671_, v___y_1672_};
return _res;
}
}
else
{
uint8_t v_tag_1675_; 
lean_dec(v___y_1666_);
lean_dec_ref(v___f_1660_);
lean_dec(v___y_1647_);
lean_dec_ref(v_x_1635_);
lean_dec(v_u_1633_);
v_tag_1675_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1675_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1660_);
lean_dec(v___y_1647_);
lean_dec_ref(v_x_1635_);
lean_dec(v_u_1633_);
struct lean_results_1 _res = {v___y_1666_, v___y_1667_};
return _res;
}
}
else
{
uint8_t v_tag_1676_; 
lean_dec_ref(v___f_1660_);
lean_dec_ref(v___f_1657_);
lean_dec(v___y_1647_);
lean_dec_ref(v_x_1635_);
lean_dec(v_u_1633_);
v_tag_1676_ = 1;
struct lean_results_1 _res = {v___y_1662_, v_tag_1676_};
return _res;
}
}
}
else
{
lean_dec(v_k_1644_);
lean_dec_ref(v_x_1635_);
lean_dec_ref(v_types_1634_);
lean_dec(v_u_1633_);
struct lean_results_1 _res = {v___y_1647_, v___y_1648_};
return _res;
}
}
else
{
lean_dec(v_k_1644_);
lean_dec_ref(v_x_1635_);
lean_dec_ref(v_types_1634_);
lean_dec(v_u_1633_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1645_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1645_);
lean_dec_ref(v___x_1645_);
return _res;
}
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v_tag_1682_; 
lean_dec(v_u_1633_);
v___x_1677_ = l_Lean_instInhabitedExpr;
v___x_1678_ = lean_unsigned_to_nat(0u);
v___x_1679_ = lean_array_get(v___x_1677_, v_types_1634_, v___x_1678_);
lean_dec_ref(v_types_1634_);
v___x_1680_ = l_Lean_Expr_bindingBody_x21(v___x_1679_);
lean_dec(v___x_1679_);
v___x_1681_ = lean_expr_instantiate1(v___x_1680_, v_x_1635_);
lean_dec_ref(v_x_1635_);
lean_dec_ref(v___x_1680_);
v_tag_1682_ = 0;
struct lean_results_1 _res = {v___x_1681_, v_tag_1682_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___lam__1(lean_object* v_types_1683_, lean_object* v_k_1684_, lean_object* v___x_1685_, lean_object* v_u_1686_, lean_object* v___x_1687_, uint8_t v___x_1688_, uint8_t v___x_1689_, lean_object* v_x_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v___x_1696_; lean_object* v___y_1697_; uint8_t v___y_1698_; 
v___x_1696_ = l_Array_extract___redArg(v_types_1683_, v_k_1684_, v___x_1685_);
lean_inc_ref(v_x_1690_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(v_u_1686_, v___x_1696_, v_x_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
if (v___y_1698_ == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; lean_object* v___y_1702_; uint8_t v___y_1703_; 
v___x_1699_ = lean_mk_empty_array_with_capacity(v___x_1687_);
v___x_1700_ = lean_array_push(v___x_1699_, v_x_1690_);
v___x_1701_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1700_, v___y_1697_, v___x_1688_, v___x_1689_, v___x_1688_, v___x_1689_, v___x_1701_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
v___y_1702_ = _res.v0;
v___y_1703_ = _res.v1;
}
lean_dec_ref(v___x_1700_);
struct lean_results_1 _res = {v___y_1702_, v___y_1703_};
return _res;
}
else
{
lean_dec_ref(v_x_1690_);
struct lean_results_1 _res = {v___y_1697_, v___y_1698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go___boxed(lean_object* v_u_1704_, lean_object* v_types_1705_, lean_object* v_x_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v_res_1712_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(v_u_1704_, v_types_1705_, v_x_1706_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_);
v_res_1712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1712_, 0, _res.v0);
}
lean_dec(v_a_1710_);
lean_dec_ref(v_a_1709_);
lean_dec(v_a_1708_);
lean_dec_ref(v_a_1707_);
return v_res_1712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0(lean_object* v_x_1713_, lean_object* v_body_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
return l_Lean_Meta_getLevel(v_body_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0___boxed(lean_object* v_x_1722_, lean_object* v_body_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
lean_object* v_res_1729_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___lam__0(v_x_1722_, v_body_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
v_res_1729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1729_, 0, _res.v0);
}
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec_ref(v_x_1722_);
return v_res_1729_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_mkCodomain(lean_object* v_types_1731_, lean_object* v_x_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
lean_object* v___f_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; lean_object* v___y_1744_; uint8_t v___y_1745_; 
v___f_1738_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___closed__0));
v___x_1739_ = l_Lean_instInhabitedExpr;
v___x_1740_ = lean_unsigned_to_nat(0u);
v___x_1741_ = lean_array_get_borrowed(v___x_1739_, v_types_1731_, v___x_1740_);
v___x_1742_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0));
v___x_1743_ = 0;
lean_inc(v___x_1741_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v___x_1741_, v___x_1742_, v___f_1738_, v___x_1743_, v___x_1743_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
v___y_1744_ = _res.v0;
v___y_1745_ = _res.v1;
}
if (v___y_1745_ == 0)
{
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_go(v___y_1744_, v_types_1731_, v_x_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
}
else
{
uint8_t v_tag_1748_; 
lean_dec_ref(v_x_1732_);
lean_dec_ref(v_types_1731_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1744_, v_tag_1748_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_mkCodomain___boxed(lean_object* v_types_1749_, lean_object* v_x_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_){
_start:
{
lean_object* v_res_1756_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_mkCodomain(v_types_1749_, v_x_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_);
v_res_1756_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1756_, 0, _res.v0);
}
lean_dec(v_a_1754_);
lean_dec_ref(v_a_1753_);
lean_dec(v_a_1752_);
lean_dec_ref(v_a_1751_);
return v_res_1756_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0(lean_object* v_a_1757_, lean_object* v___x_1758_, uint8_t v___x_1759_, lean_object* v_x_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_){
_start:
{
lean_object* v___y_1766_; uint8_t v___y_1767_; 
lean_inc_ref(v_x_1760_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_mkCodomain(v_a_1757_, v_x_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
if (v___y_1767_ == 0)
{
lean_object* v___x_1768_; lean_object* v___x_1769_; uint8_t v___x_1770_; uint8_t v___x_1771_; lean_object* v___y_1772_; uint8_t v___y_1773_; 
v___x_1768_ = lean_mk_empty_array_with_capacity(v___x_1758_);
v___x_1769_ = lean_array_push(v___x_1768_, v_x_1760_);
v___x_1770_ = 1;
v___x_1771_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_1769_, v___y_1766_, v___x_1759_, v___x_1770_, v___x_1770_, v___x_1771_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v___y_1772_ = _res.v0;
v___y_1773_ = _res.v1;
}
lean_dec_ref(v___x_1769_);
struct lean_results_1 _res = {v___y_1772_, v___y_1773_};
return _res;
}
else
{
lean_dec_ref(v_x_1760_);
struct lean_results_1 _res = {v___y_1766_, v___y_1767_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0___boxed(lean_object* v_a_1774_, lean_object* v___x_1775_, lean_object* v___x_1776_, lean_object* v_x_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
uint8_t v___x_1458__boxed_1783_; lean_object* v_res_1784_; 
v___x_1458__boxed_1783_ = lean_unbox(v___x_1776_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0(v_a_1774_, v___x_1775_, v___x_1458__boxed_1783_, v_x_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_);
v_res_1784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1784_, 0, _res.v0);
}
lean_dec(v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___x_1775_);
return v_res_1784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0(size_t v_sz_1785_, size_t v_i_1786_, lean_object* v_bs_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = lean_usize_dec_lt(v_i_1786_, v_sz_1785_);
if (v___x_1793_ == 0)
{
uint8_t v_tag_1794_; 
v_tag_1794_ = 0;
struct lean_results_1 _res = {v_bs_1787_, v_tag_1794_};
return _res;
}
else
{
lean_object* v_v_1795_; lean_object* v___x_1796_; lean_object* v_bs_x27_1797_; lean_object* v___y_1798_; uint8_t v___y_1799_; 
v_v_1795_ = lean_array_uget(v_bs_1787_, v_i_1786_);
v___x_1796_ = lean_unsigned_to_nat(0u);
v_bs_x27_1797_ = lean_array_uset(v_bs_1787_, v_i_1786_, v___x_1796_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_v_1795_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v___y_1798_ = _res.v0;
v___y_1799_ = _res.v1;
}
if (v___y_1799_ == 0)
{
size_t v___x_1800_; size_t v___x_1801_; lean_object* v___x_1802_; 
v___x_1800_ = ((size_t)1ULL);
v___x_1801_ = lean_usize_add(v_i_1786_, v___x_1800_);
v___x_1802_ = lean_array_uset(v_bs_x27_1797_, v_i_1786_, v___y_1798_);
v_i_1786_ = v___x_1801_;
v_bs_1787_ = v___x_1802_;
goto _start;
}
else
{
uint8_t v_tag_1805_; 
lean_dec_ref(v_bs_x27_1797_);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v___y_1798_, v_tag_1805_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0___boxed(lean_object* v_sz_1806_, lean_object* v_i_1807_, lean_object* v_bs_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_){
_start:
{
size_t v_sz_boxed_1814_; size_t v_i_boxed_1815_; lean_object* v_res_1816_; 
v_sz_boxed_1814_ = lean_unbox_usize(v_sz_1806_);
lean_dec(v_sz_1806_);
v_i_boxed_1815_ = lean_unbox_usize(v_i_1807_);
lean_dec(v_i_1807_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0(v_sz_boxed_1814_, v_i_boxed_1815_, v_bs_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_);
v_res_1816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1816_, 0, _res.v0);
}
lean_dec(v___y_1812_);
lean_dec_ref(v___y_1811_);
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
return v_res_1816_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1818_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__0));
v___x_1819_ = l_Lean_stringToMessageData(v___x_1818_);
return v___x_1819_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2(lean_object* v_as_1820_, size_t v_i_1821_, size_t v_stop_1822_, lean_object* v_b_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_){
_start:
{
lean_object* v_a_1830_; uint8_t v___x_1835_; 
v___x_1835_ = lean_usize_dec_eq(v_i_1821_, v_stop_1822_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; uint8_t v___x_1837_; 
v___x_1836_ = lean_array_uget_borrowed(v_as_1820_, v_i_1821_);
v___x_1837_ = l_Lean_Expr_isForall(v___x_1836_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___y_1841_; uint8_t v___y_1842_; 
v___x_1838_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___closed__1);
lean_inc(v___x_1836_);
v___x_1839_ = l_Lean_MessageData_ofExpr(v___x_1836_);
v___x_1840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1838_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1840_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_);
v___y_1841_ = _res.v0;
v___y_1842_ = _res.v1;
}
if (v___y_1842_ == 0)
{
v_a_1830_ = v___y_1841_;
goto v___jp_1829_;
}
else
{
struct lean_results_1 _res = {v___y_1841_, v___y_1842_};
return _res;
}
}
else
{
lean_object* v___x_1843_; 
v___x_1843_ = lean_box(0);
v_a_1830_ = v___x_1843_;
goto v___jp_1829_;
}
}
else
{
uint8_t v_tag_1844_; 
v_tag_1844_ = 0;
struct lean_results_1 _res = {v_b_1823_, v_tag_1844_};
return _res;
}
v___jp_1829_:
{
size_t v___x_1831_; size_t v___x_1832_; 
v___x_1831_ = ((size_t)1ULL);
v___x_1832_ = lean_usize_add(v_i_1821_, v___x_1831_);
v_i_1821_ = v___x_1832_;
v_b_1823_ = v_a_1830_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2___boxed(lean_object* v_as_1845_, lean_object* v_i_1846_, lean_object* v_stop_1847_, lean_object* v_b_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_){
_start:
{
size_t v_i_boxed_1854_; size_t v_stop_boxed_1855_; lean_object* v_res_1856_; 
v_i_boxed_1854_ = lean_unbox_usize(v_i_1846_);
lean_dec(v_i_1846_);
v_stop_boxed_1855_ = lean_unbox_usize(v_stop_1847_);
lean_dec(v_stop_1847_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2(v_as_1845_, v_i_boxed_1854_, v_stop_boxed_1855_, v_b_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v___y_1852_);
lean_dec_ref(v___y_1851_);
lean_dec(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec_ref(v_as_1845_);
return v_res_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1(size_t v_sz_1857_, size_t v_i_1858_, lean_object* v_bs_1859_){
_start:
{
uint8_t v___x_1860_; 
v___x_1860_ = lean_usize_dec_lt(v_i_1858_, v_sz_1857_);
if (v___x_1860_ == 0)
{
return v_bs_1859_;
}
else
{
lean_object* v_v_1861_; lean_object* v___x_1862_; lean_object* v_bs_x27_1863_; lean_object* v___x_1864_; size_t v___x_1865_; size_t v___x_1866_; lean_object* v___x_1867_; 
v_v_1861_ = lean_array_uget(v_bs_1859_, v_i_1858_);
v___x_1862_ = lean_unsigned_to_nat(0u);
v_bs_x27_1863_ = lean_array_uset(v_bs_1859_, v_i_1858_, v___x_1862_);
v___x_1864_ = l_Lean_Expr_bindingDomain_x21(v_v_1861_);
lean_dec(v_v_1861_);
v___x_1865_ = ((size_t)1ULL);
v___x_1866_ = lean_usize_add(v_i_1858_, v___x_1865_);
v___x_1867_ = lean_array_uset(v_bs_x27_1863_, v_i_1858_, v___x_1864_);
v_i_1858_ = v___x_1866_;
v_bs_1859_ = v___x_1867_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1___boxed(lean_object* v_sz_1869_, lean_object* v_i_1870_, lean_object* v_bs_1871_){
_start:
{
size_t v_sz_boxed_1872_; size_t v_i_boxed_1873_; lean_object* v_res_1874_; 
v_sz_boxed_1872_ = lean_unbox_usize(v_sz_1869_);
lean_dec(v_sz_1869_);
v_i_boxed_1873_ = lean_unbox_usize(v_i_1870_);
lean_dec(v_i_1870_);
v_res_1874_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1(v_sz_boxed_1872_, v_i_boxed_1873_, v_bs_1871_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryType(lean_object* v_types_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v___x_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; 
v___x_1881_ = lean_array_get_size(v_types_1875_);
v___x_1882_ = lean_unsigned_to_nat(1u);
v___x_1883_ = lean_nat_dec_eq(v___x_1881_, v___x_1882_);
if (v___x_1883_ == 0)
{
size_t v_sz_1884_; size_t v___x_1885_; lean_object* v___y_1886_; uint8_t v___y_1887_; 
v_sz_1884_ = lean_array_size(v_types_1875_);
v___x_1885_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0(v_sz_1884_, v___x_1885_, v_types_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v___x_1888_; lean_object* v___f_1889_; lean_object* v___x_1901_; lean_object* v___x_1902_; uint8_t v___x_1903_; 
v___x_1888_ = lean_box(v___x_1883_);
lean_inc(v___y_1886_);
v___f_1889_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Mutual_uncurryType___lam__0___boxed), 9, 3);
lean_closure_set(v___f_1889_, 0, v___y_1886_);
lean_closure_set(v___f_1889_, 1, v___x_1882_);
lean_closure_set(v___f_1889_, 2, v___x_1888_);
v___x_1901_ = lean_unsigned_to_nat(0u);
v___x_1902_ = lean_array_get_size(v___y_1886_);
v___x_1903_ = lean_nat_dec_lt(v___x_1901_, v___x_1902_);
if (v___x_1903_ == 0)
{
goto v___jp_1890_;
}
else
{
lean_object* v___x_1904_; size_t v___x_1905_; lean_object* v___y_1906_; uint8_t v___y_1907_; 
v___x_1904_ = lean_box(0);
v___x_1905_ = lean_usize_of_nat(v___x_1902_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__2(v___y_1886_, v___x_1885_, v___x_1905_, v___x_1904_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
v___y_1906_ = _res.v0;
v___y_1907_ = _res.v1;
}
if (v___y_1907_ == 0)
{
lean_dec(v___y_1906_);
goto v___jp_1890_;
}
else
{
uint8_t v_tag_1908_; 
lean_dec_ref(v___f_1889_);
lean_dec(v___y_1886_);
v_tag_1908_ = 1;
struct lean_results_1 _res = {v___y_1906_, v_tag_1908_};
return _res;
}
}
v___jp_1890_:
{
size_t v_sz_1891_; lean_object* v___x_1892_; lean_object* v___y_1893_; uint8_t v___y_1894_; 
v_sz_1891_ = lean_array_size(v___y_1886_);
v___x_1892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1(v_sz_1891_, v___x_1885_, v___y_1886_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_packType(v___x_1892_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
lean_dec_ref(v___x_1892_);
if (v___y_1894_ == 0)
{
lean_object* v___x_1895_; lean_object* v___y_1896_; uint8_t v___y_1897_; 
v___x_1895_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_1895_, v_a_1878_, v_a_1879_);
v___y_1896_ = _res.v0;
v___y_1897_ = _res.v1;
}
if (v___y_1897_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___y_1896_, v___y_1893_, v___f_1889_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
}
else
{
uint8_t v_tag_1900_; 
lean_dec(v___y_1893_);
lean_dec_ref(v___f_1889_);
v_tag_1900_ = 1;
struct lean_results_1 _res = {v___y_1896_, v_tag_1900_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1889_);
struct lean_results_1 _res = {v___y_1893_, v___y_1894_};
return _res;
}
}
}
else
{
uint8_t v_tag_1909_; 
v_tag_1909_ = 1;
struct lean_results_1 _res = {v___y_1886_, v_tag_1909_};
return _res;
}
}
else
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; uint8_t v_tag_1913_; 
v___x_1910_ = l_Lean_instInhabitedExpr;
v___x_1911_ = lean_unsigned_to_nat(0u);
v___x_1912_ = lean_array_get(v___x_1910_, v_types_1875_, v___x_1911_);
lean_dec_ref(v_types_1875_);
v_tag_1913_ = 0;
struct lean_results_1 _res = {v___x_1912_, v_tag_1913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryType___boxed(lean_object* v_types_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v_res_1920_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryType(v_types_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v_a_1918_);
lean_dec_ref(v_a_1917_);
lean_dec(v_a_1916_);
lean_dec_ref(v_a_1915_);
return v_res_1920_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1922_; lean_object* v___x_1923_; 
v___x_1922_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__0));
v___x_1923_ = l_Lean_stringToMessageData(v___x_1922_);
return v___x_1923_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3(void){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__2));
v___x_1926_ = l_Lean_stringToMessageData(v___x_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1(lean_object* v___x_1927_, lean_object* v_as_1928_, size_t v_i_1929_, size_t v_stop_1930_, lean_object* v_b_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_){
_start:
{
lean_object* v_a_1938_; uint8_t v___x_1943_; 
v___x_1943_ = lean_usize_dec_eq(v_i_1929_, v_stop_1930_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; 
v___x_1944_ = lean_array_uget_borrowed(v_as_1928_, v_i_1929_);
lean_inc_ref(v___x_1927_);
lean_inc(v___x_1944_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_1944_, v___x_1927_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
if (v___y_1946_ == 0)
{
uint8_t v___x_1947_; 
v___x_1947_ = lean_unbox(v___y_1945_);
lean_dec(v___y_1945_);
if (v___x_1947_ == 0)
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___y_1955_; uint8_t v___y_1956_; 
v___x_1948_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__1);
lean_inc(v___x_1944_);
v___x_1949_ = l_Lean_MessageData_ofExpr(v___x_1944_);
v___x_1950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1948_);
lean_ctor_set(v___x_1950_, 1, v___x_1949_);
v___x_1951_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___closed__3);
v___x_1952_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1952_, 0, v___x_1950_);
lean_ctor_set(v___x_1952_, 1, v___x_1951_);
lean_inc_ref(v___x_1927_);
v___x_1953_ = l_Lean_MessageData_ofExpr(v___x_1927_);
v___x_1954_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1952_);
lean_ctor_set(v___x_1954_, 1, v___x_1953_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_1954_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___y_1955_ = _res.v0;
v___y_1956_ = _res.v1;
}
if (v___y_1956_ == 0)
{
v_a_1938_ = v___y_1955_;
goto v___jp_1937_;
}
else
{
lean_dec_ref(v___x_1927_);
struct lean_results_1 _res = {v___y_1955_, v___y_1956_};
return _res;
}
}
else
{
lean_object* v___x_1957_; 
v___x_1957_ = lean_box(0);
v_a_1938_ = v___x_1957_;
goto v___jp_1937_;
}
}
else
{
uint8_t v_tag_1958_; 
lean_dec_ref(v___x_1927_);
v_tag_1958_ = 1;
struct lean_results_1 _res = {v___y_1945_, v_tag_1958_};
return _res;
}
}
else
{
uint8_t v_tag_1959_; 
lean_dec_ref(v___x_1927_);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v_b_1931_, v_tag_1959_};
return _res;
}
v___jp_1937_:
{
size_t v___x_1939_; size_t v___x_1940_; 
v___x_1939_ = ((size_t)1ULL);
v___x_1940_ = lean_usize_add(v_i_1929_, v___x_1939_);
v_i_1929_ = v___x_1940_;
v_b_1931_ = v_a_1938_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1___boxed(lean_object* v___x_1960_, lean_object* v_as_1961_, lean_object* v_i_1962_, lean_object* v_stop_1963_, lean_object* v_b_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_){
_start:
{
size_t v_i_boxed_1970_; size_t v_stop_boxed_1971_; lean_object* v_res_1972_; 
v_i_boxed_1970_ = lean_unbox_usize(v_i_1962_);
lean_dec(v_i_1962_);
v_stop_boxed_1971_ = lean_unbox_usize(v_stop_1963_);
lean_dec(v_stop_1963_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1(v___x_1960_, v_as_1961_, v_i_boxed_1970_, v_stop_boxed_1971_, v_b_1964_, v___y_1965_, v___y_1966_, v___y_1967_, v___y_1968_);
v_res_1972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1972_, 0, _res.v0);
}
lean_dec(v___y_1968_);
lean_dec_ref(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec_ref(v_as_1961_);
return v_res_1972_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0(size_t v_sz_1973_, size_t v_i_1974_, lean_object* v_bs_1975_){
_start:
{
uint8_t v___x_1976_; 
v___x_1976_ = lean_usize_dec_lt(v_i_1974_, v_sz_1973_);
if (v___x_1976_ == 0)
{
return v_bs_1975_;
}
else
{
lean_object* v_v_1977_; lean_object* v___x_1978_; lean_object* v_bs_x27_1979_; lean_object* v___x_1980_; size_t v___x_1981_; size_t v___x_1982_; lean_object* v___x_1983_; 
v_v_1977_ = lean_array_uget(v_bs_1975_, v_i_1974_);
v___x_1978_ = lean_unsigned_to_nat(0u);
v_bs_x27_1979_ = lean_array_uset(v_bs_1975_, v_i_1974_, v___x_1978_);
v___x_1980_ = l_Lean_Expr_bindingBody_x21(v_v_1977_);
lean_dec(v_v_1977_);
v___x_1981_ = ((size_t)1ULL);
v___x_1982_ = lean_usize_add(v_i_1974_, v___x_1981_);
v___x_1983_ = lean_array_uset(v_bs_x27_1979_, v_i_1974_, v___x_1980_);
v_i_1974_ = v___x_1982_;
v_bs_1975_ = v___x_1983_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0___boxed(lean_object* v_sz_1985_, lean_object* v_i_1986_, lean_object* v_bs_1987_){
_start:
{
size_t v_sz_boxed_1988_; size_t v_i_boxed_1989_; lean_object* v_res_1990_; 
v_sz_boxed_1988_ = lean_unbox_usize(v_sz_1985_);
lean_dec(v_sz_1985_);
v_i_boxed_1989_ = lean_unbox_usize(v_i_1986_);
lean_dec(v_i_1986_);
v_res_1990_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0(v_sz_boxed_1988_, v_i_boxed_1989_, v_bs_1987_);
return v_res_1990_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1992_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__0));
v___x_1993_ = l_Lean_stringToMessageData(v___x_1992_);
return v___x_1993_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2(lean_object* v_as_1994_, size_t v_i_1995_, size_t v_stop_1996_, lean_object* v_b_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_){
_start:
{
lean_object* v_a_2004_; uint8_t v___x_2009_; 
v___x_2009_ = lean_usize_dec_eq(v_i_1995_, v_stop_1996_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; uint8_t v___x_2011_; 
v___x_2010_ = lean_array_uget_borrowed(v_as_1994_, v_i_1995_);
v___x_2011_ = l_Lean_Expr_isArrow(v___x_2010_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___y_2015_; uint8_t v___y_2016_; 
v___x_2012_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___closed__1);
lean_inc(v___x_2010_);
v___x_2013_ = l_Lean_MessageData_ofExpr(v___x_2010_);
v___x_2014_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2014_, 0, v___x_2012_);
lean_ctor_set(v___x_2014_, 1, v___x_2013_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_2014_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v___y_2015_ = _res.v0;
v___y_2016_ = _res.v1;
}
if (v___y_2016_ == 0)
{
v_a_2004_ = v___y_2015_;
goto v___jp_2003_;
}
else
{
struct lean_results_1 _res = {v___y_2015_, v___y_2016_};
return _res;
}
}
else
{
lean_object* v___x_2017_; 
v___x_2017_ = lean_box(0);
v_a_2004_ = v___x_2017_;
goto v___jp_2003_;
}
}
else
{
uint8_t v_tag_2018_; 
v_tag_2018_ = 0;
struct lean_results_1 _res = {v_b_1997_, v_tag_2018_};
return _res;
}
v___jp_2003_:
{
size_t v___x_2005_; size_t v___x_2006_; 
v___x_2005_ = ((size_t)1ULL);
v___x_2006_ = lean_usize_add(v_i_1995_, v___x_2005_);
v_i_1995_ = v___x_2006_;
v_b_1997_ = v_a_2004_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2___boxed(lean_object* v_as_2019_, lean_object* v_i_2020_, lean_object* v_stop_2021_, lean_object* v_b_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_){
_start:
{
size_t v_i_boxed_2028_; size_t v_stop_boxed_2029_; lean_object* v_res_2030_; 
v_i_boxed_2028_ = lean_unbox_usize(v_i_2020_);
lean_dec(v_i_2020_);
v_stop_boxed_2029_ = lean_unbox_usize(v_stop_2021_);
lean_dec(v_stop_2021_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2(v_as_2019_, v_i_boxed_2028_, v_stop_boxed_2029_, v_b_2022_, v___y_2023_, v___y_2024_, v___y_2025_, v___y_2026_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v___y_2026_);
lean_dec_ref(v___y_2025_);
lean_dec(v___y_2024_);
lean_dec_ref(v___y_2023_);
lean_dec_ref(v_as_2019_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND(lean_object* v_types_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_){
_start:
{
lean_object* v___x_2037_; size_t v_sz_2038_; size_t v___x_2039_; lean_object* v___y_2040_; uint8_t v___y_2041_; 
v___x_2037_ = l_Lean_instInhabitedExpr;
v_sz_2038_ = lean_array_size(v_types_2031_);
v___x_2039_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__0(v_sz_2038_, v___x_2039_, v_types_2031_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2040_ = _res.v0;
v___y_2041_ = _res.v1;
}
if (v___y_2041_ == 0)
{
lean_object* v___x_2042_; lean_object* v___y_2044_; size_t v___y_2045_; lean_object* v___x_2067_; uint8_t v___x_2068_; 
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2067_ = lean_array_get_size(v___y_2040_);
v___x_2068_ = lean_nat_dec_lt(v___x_2042_, v___x_2067_);
if (v___x_2068_ == 0)
{
goto v___jp_2052_;
}
else
{
lean_object* v___x_2069_; size_t v___x_2070_; lean_object* v___y_2071_; uint8_t v___y_2072_; 
v___x_2069_ = lean_box(0);
v___x_2070_ = lean_usize_of_nat(v___x_2067_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__2(v___y_2040_, v___x_2039_, v___x_2070_, v___x_2069_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
if (v___y_2072_ == 0)
{
lean_dec(v___y_2071_);
goto v___jp_2052_;
}
else
{
uint8_t v_tag_2073_; 
lean_dec(v___y_2040_);
v_tag_2073_ = 1;
struct lean_results_1 _res = {v___y_2071_, v_tag_2073_};
return _res;
}
}
v___jp_2043_:
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___y_2048_; uint8_t v___y_2049_; 
v___x_2046_ = lean_array_get(v___x_2037_, v___y_2044_, v___x_2042_);
lean_dec_ref(v___y_2044_);
v___x_2047_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryType_spec__1(v___y_2045_, v___x_2039_, v___y_2040_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_packType(v___x_2047_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2048_ = _res.v0;
v___y_2049_ = _res.v1;
}
lean_dec_ref(v___x_2047_);
if (v___y_2049_ == 0)
{
return l_Lean_mkArrow(v___y_2048_, v___x_2046_, v_a_2034_, v_a_2035_);
}
else
{
lean_dec(v___x_2046_);
struct lean_results_1 _res = {v___y_2048_, v___y_2049_};
return _res;
}
}
v___jp_2052_:
{
size_t v_sz_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; uint8_t v___x_2061_; 
v_sz_2053_ = lean_array_size(v___y_2040_);
lean_inc(v___y_2040_);
v___x_2054_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__0(v_sz_2053_, v___x_2039_, v___y_2040_);
v___x_2055_ = lean_array_get_size(v___x_2054_);
v___x_2056_ = lean_unsigned_to_nat(1u);
v___x_2057_ = lean_nat_sub(v___x_2055_, v___x_2056_);
v___x_2058_ = lean_array_get_borrowed(v___x_2037_, v___x_2054_, v___x_2057_);
lean_dec(v___x_2057_);
lean_inc_ref(v___x_2054_);
v___x_2059_ = lean_array_pop(v___x_2054_);
v___x_2060_ = lean_array_get_size(v___x_2059_);
v___x_2061_ = lean_nat_dec_lt(v___x_2042_, v___x_2060_);
if (v___x_2061_ == 0)
{
lean_dec_ref(v___x_2059_);
v___y_2044_ = v___x_2054_;
v___y_2045_ = v_sz_2053_;
goto v___jp_2043_;
}
else
{
lean_object* v___x_2062_; size_t v___x_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
v___x_2062_ = lean_box(0);
v___x_2063_ = lean_usize_of_nat(v___x_2060_);
lean_inc(v___x_2058_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_ArgsPacker_Mutual_uncurryTypeND_spec__1(v___x_2058_, v___x_2059_, v___x_2039_, v___x_2063_, v___x_2062_, v_a_2032_, v_a_2033_, v_a_2034_, v_a_2035_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
lean_dec_ref(v___x_2059_);
if (v___y_2065_ == 0)
{
lean_dec(v___y_2064_);
v___y_2044_ = v___x_2054_;
v___y_2045_ = v_sz_2053_;
goto v___jp_2043_;
}
else
{
uint8_t v_tag_2066_; 
lean_dec_ref(v___x_2054_);
lean_dec(v___y_2040_);
v_tag_2066_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2066_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2074_; 
v_tag_2074_ = 1;
struct lean_results_1 _res = {v___y_2040_, v_tag_2074_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND___boxed(lean_object* v_types_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_){
_start:
{
lean_object* v_res_2081_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND(v_types_2075_, v_a_2076_, v_a_2077_, v_a_2078_, v_a_2079_);
v_res_2081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2081_, 0, _res.v0);
}
lean_dec(v_a_2079_);
lean_dec_ref(v_a_2078_);
lean_dec(v_a_2077_);
lean_dec_ref(v_a_2076_);
return v_res_2081_;
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1(void){
_start:
{
lean_object* v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__0));
v___x_2084_ = l_Lean_stringToMessageData(v___x_2083_);
return v___x_2084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0___boxed(lean_object* v_ctor_2085_, lean_object* v___x_2086_, lean_object* v_arg_2087_, lean_object* v_arg_2088_, lean_object* v___x_2089_, lean_object* v_a_2090_, lean_object* v_alts_2091_, lean_object* v___x_2092_, lean_object* v___x_2093_, lean_object* v___x_2094_, lean_object* v_y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
uint8_t v___x_2090__boxed_2101_; uint8_t v___x_2091__boxed_2102_; uint8_t v___x_2092__boxed_2103_; lean_object* v_res_2104_; 
v___x_2090__boxed_2101_ = lean_unbox(v___x_2092_);
v___x_2091__boxed_2102_ = lean_unbox(v___x_2093_);
v___x_2092__boxed_2103_ = lean_unbox(v___x_2094_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0(v_ctor_2085_, v___x_2086_, v_arg_2087_, v_arg_2088_, v___x_2089_, v_a_2090_, v_alts_2091_, v___x_2090__boxed_2101_, v___x_2091__boxed_2102_, v___x_2092__boxed_2103_, v_y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec(v___y_2099_);
lean_dec_ref(v___y_2098_);
lean_dec(v___y_2097_);
lean_dec_ref(v___y_2096_);
lean_dec_ref(v_alts_2091_);
return v_res_2104_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1(lean_object* v___x_2105_, lean_object* v___x_2106_, lean_object* v_arg_2107_, lean_object* v_arg_2108_, lean_object* v___x_2109_, lean_object* v_a_2110_, uint8_t v___x_2111_, uint8_t v___x_2112_, uint8_t v___x_2113_, lean_object* v___x_2114_, lean_object* v_ctor_2115_, lean_object* v_d_2116_, lean_object* v_alts_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_){
_start:
{
lean_object* v___x_2123_; uint8_t v___x_2124_; 
v___x_2123_ = lean_array_get_size(v_alts_2117_);
v___x_2124_ = lean_nat_dec_eq(v___x_2123_, v___x_2105_);
if (v___x_2124_ == 0)
{
lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___f_2128_; lean_object* v___x_2129_; lean_object* v___y_2130_; uint8_t v___y_2131_; 
v___x_2125_ = lean_box(v___x_2111_);
v___x_2126_ = lean_box(v___x_2112_);
v___x_2127_ = lean_box(v___x_2113_);
v___f_2128_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0___boxed), 16, 10);
lean_closure_set(v___f_2128_, 0, v_ctor_2115_);
lean_closure_set(v___f_2128_, 1, v___x_2106_);
lean_closure_set(v___f_2128_, 2, v_arg_2107_);
lean_closure_set(v___f_2128_, 3, v_arg_2108_);
lean_closure_set(v___f_2128_, 4, v___x_2109_);
lean_closure_set(v___f_2128_, 5, v_a_2110_);
lean_closure_set(v___f_2128_, 6, v_alts_2117_);
lean_closure_set(v___f_2128_, 7, v___x_2125_);
lean_closure_set(v___f_2128_, 8, v___x_2126_);
lean_closure_set(v___f_2128_, 9, v___x_2127_);
v___x_2129_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurryType___lam__1___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_2129_, v___y_2120_, v___y_2121_);
v___y_2130_ = _res.v0;
v___y_2131_ = _res.v1;
}
if (v___y_2131_ == 0)
{
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___y_2130_, v_d_2116_, v___f_2128_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
}
else
{
uint8_t v_tag_2134_; 
lean_dec_ref(v___f_2128_);
lean_dec_ref(v_d_2116_);
v_tag_2134_ = 1;
struct lean_results_1 _res = {v___y_2130_, v_tag_2134_};
return _res;
}
}
else
{
lean_object* v___x_2135_; lean_object* v___x_2136_; uint8_t v_tag_2137_; 
lean_dec_ref(v_d_2116_);
lean_dec(v_ctor_2115_);
lean_dec_ref(v_a_2110_);
lean_dec_ref(v___x_2109_);
lean_dec_ref(v_arg_2108_);
lean_dec_ref(v_arg_2107_);
lean_dec(v___x_2106_);
v___x_2135_ = lean_unsigned_to_nat(0u);
v___x_2136_ = lean_array_get(v___x_2114_, v_alts_2117_, v___x_2135_);
lean_dec_ref(v_alts_2117_);
v_tag_2137_ = 0;
struct lean_results_1 _res = {v___x_2136_, v_tag_2137_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3(void){
_start:
{
lean_object* v___x_2139_; lean_object* v___x_2140_; 
v___x_2139_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__2));
v___x_2140_ = l_Lean_stringToMessageData(v___x_2139_);
return v___x_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(lean_object* v_x_2141_, lean_object* v_codomain_2142_, lean_object* v_alts_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_, lean_object* v_a_2147_){
_start:
{
lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; lean_object* v___x_2160_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___x_2213_; lean_object* v___x_2214_; uint8_t v___x_2215_; 
v___x_2160_ = l_Lean_instInhabitedExpr;
v___x_2213_ = lean_array_get_size(v_alts_2143_);
v___x_2214_ = lean_unsigned_to_nat(0u);
v___x_2215_ = lean_nat_dec_eq(v___x_2213_, v___x_2214_);
if (v___x_2215_ == 0)
{
v___y_2162_ = v_a_2144_;
v___y_2163_ = v_a_2145_;
v___y_2164_ = v_a_2146_;
v___y_2165_ = v_a_2147_;
goto v___jp_2161_;
}
else
{
lean_object* v___x_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2216_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_2216_, v_a_2144_, v_a_2145_, v_a_2146_, v_a_2147_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_dec(v___y_2217_);
v___y_2162_ = v_a_2144_;
v___y_2163_ = v_a_2145_;
v___y_2164_ = v_a_2146_;
v___y_2165_ = v_a_2147_;
goto v___jp_2161_;
}
else
{
uint8_t v_tag_2219_; 
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
v_tag_2219_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2219_};
return _res;
}
}
v___jp_2149_:
{
lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2155_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___closed__1);
v___x_2156_ = l_Lean_MessageData_ofExpr(v___y_2150_);
v___x_2157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2155_);
lean_ctor_set(v___x_2157_, 1, v___x_2156_);
return l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_2157_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
}
v___jp_2161_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; uint8_t v___x_2168_; 
v___x_2166_ = lean_array_get_size(v_alts_2143_);
v___x_2167_ = lean_unsigned_to_nat(1u);
v___x_2168_ = lean_nat_dec_eq(v___x_2166_, v___x_2167_);
if (v___x_2168_ == 0)
{
lean_object* v___x_2169_; 
lean_inc_ref(v_x_2141_);
v___x_2169_ = lean_infer_type(v_x_2141_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
if (lean_ptr_tag(v___x_2169_) == 0)
{
lean_object* v_a_2170_; lean_object* v___y_2171_; uint8_t v___y_2172_; 
v_a_2170_ = lean_ctor_get(v___x_2169_, 0);
lean_inc_n(v_a_2170_, 2);
lean_dec_ref_known(v___x_2169_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_a_2170_, v___y_2163_);
v___y_2171_ = _res.v0;
v___y_2172_ = _res.v1;
}
if (v___y_2172_ == 0)
{
lean_object* v___x_2173_; uint8_t v___x_2174_; 
v___x_2173_ = l_Lean_Expr_cleanupAnnotations(v___y_2171_);
lean_dec(v___y_2171_);
v___x_2174_ = l_Lean_Expr_isApp(v___x_2173_);
if (v___x_2174_ == 0)
{
lean_dec_ref(v___x_2173_);
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
v___y_2150_ = v_a_2170_;
v___y_2151_ = v___y_2162_;
v___y_2152_ = v___y_2163_;
v___y_2153_ = v___y_2164_;
v___y_2154_ = v___y_2165_;
goto v___jp_2149_;
}
else
{
lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2175_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2173_);
v___x_2176_ = l_Lean_Expr_isApp(v___x_2175_);
if (v___x_2176_ == 0)
{
lean_dec_ref(v___x_2175_);
lean_dec_ref(v___x_2173_);
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
v___y_2150_ = v_a_2170_;
v___y_2151_ = v___y_2162_;
v___y_2152_ = v___y_2163_;
v___y_2153_ = v___y_2164_;
v___y_2154_ = v___y_2165_;
goto v___jp_2149_;
}
else
{
lean_object* v___x_2177_; lean_object* v___x_2178_; uint8_t v___x_2179_; 
v___x_2177_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2175_);
v___x_2178_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_packType___closed__1));
v___x_2179_ = l_Lean_Expr_isConstOf(v___x_2177_, v___x_2178_);
lean_dec_ref(v___x_2177_);
if (v___x_2179_ == 0)
{
lean_dec_ref(v___x_2175_);
lean_dec_ref(v___x_2173_);
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
v___y_2150_ = v_a_2170_;
v___y_2151_ = v___y_2162_;
v___y_2152_ = v___y_2163_;
v___y_2153_ = v___y_2164_;
v___y_2154_ = v___y_2165_;
goto v___jp_2149_;
}
else
{
lean_object* v_arg_2180_; lean_object* v_arg_2181_; lean_object* v___y_2182_; uint8_t v___y_2183_; 
v_arg_2180_ = lean_ctor_get(v___x_2173_, 1);
lean_inc_ref(v_arg_2180_);
lean_dec_ref(v___x_2173_);
v_arg_2181_ = lean_ctor_get(v___x_2175_, 1);
lean_inc_ref(v_arg_2181_);
lean_dec_ref(v___x_2175_);
lean_inc_ref(v_codomain_2142_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_codomain_2142_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2182_ = _res.v0;
v___y_2183_ = _res.v1;
}
if (v___y_2183_ == 0)
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; uint8_t v___x_2188_; lean_object* v___y_2189_; uint8_t v___y_2190_; 
v___x_2184_ = l_Lean_Expr_getAppFn(v_a_2170_);
lean_dec(v_a_2170_);
v___x_2185_ = l_Lean_Expr_constLevels_x21(v___x_2184_);
lean_dec_ref(v___x_2184_);
v___x_2186_ = lean_mk_empty_array_with_capacity(v___x_2167_);
lean_inc_ref(v_x_2141_);
lean_inc_ref(v___x_2186_);
v___x_2187_ = lean_array_push(v___x_2186_, v_x_2141_);
v___x_2188_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2187_, v_codomain_2142_, v___x_2168_, v___x_2179_, v___x_2168_, v___x_2179_, v___x_2188_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2189_ = _res.v0;
v___y_2190_ = _res.v1;
}
lean_dec_ref(v___x_2187_);
if (v___y_2190_ == 0)
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___y_2195_; uint8_t v___y_2196_; 
v___x_2191_ = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_numLeft(v___x_2166_);
v___x_2192_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__6));
v___x_2193_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_2191_);
v___x_2194_ = l_Array_extract___redArg(v_alts_2143_, v___x_2193_, v___x_2191_);
lean_inc(v___y_2189_);
lean_inc_ref(v___x_2186_);
lean_inc_ref(v_arg_2180_);
lean_inc_ref_n(v_arg_2181_, 2);
lean_inc(v___x_2185_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1(v___x_2167_, v___x_2185_, v_arg_2181_, v_arg_2180_, v___x_2186_, v___y_2189_, v___x_2168_, v___x_2179_, v___x_2188_, v___x_2160_, v___x_2192_, v_arg_2181_, v___x_2194_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2195_ = _res.v0;
v___y_2196_ = _res.v1;
}
if (v___y_2196_ == 0)
{
lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___y_2199_; uint8_t v___y_2200_; 
v___x_2197_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_pack___closed__4));
v___x_2198_ = l_Array_extract___redArg(v_alts_2143_, v___x_2191_, v___x_2166_);
lean_inc(v___y_2189_);
lean_inc_ref_n(v_arg_2180_, 2);
lean_inc_ref(v_arg_2181_);
lean_inc(v___x_2185_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1(v___x_2167_, v___x_2185_, v_arg_2181_, v_arg_2180_, v___x_2186_, v___y_2189_, v___x_2168_, v___x_2179_, v___x_2188_, v___x_2160_, v___x_2197_, v_arg_2180_, v___x_2198_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_);
v___y_2199_ = _res.v0;
v___y_2200_ = _res.v1;
}
if (v___y_2200_ == 0)
{
lean_object* v___x_2201_; lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; uint8_t v_tag_2205_; 
v___x_2201_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_mkCodomain_mkCasesOn___closed__0));
v___x_2202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2202_, 0, v___y_2182_);
lean_ctor_set(v___x_2202_, 1, v___x_2185_);
v___x_2203_ = l_Lean_Expr_const___override(v___x_2201_, v___x_2202_);
v___x_2204_ = l_Lean_mkApp6(v___x_2203_, v_arg_2181_, v_arg_2180_, v___y_2189_, v_x_2141_, v___y_2195_, v___y_2199_);
v_tag_2205_ = 0;
struct lean_results_1 _res = {v___x_2204_, v_tag_2205_};
return _res;
}
else
{
lean_dec(v___y_2195_);
lean_dec(v___y_2189_);
lean_dec(v___x_2185_);
lean_dec(v___y_2182_);
lean_dec_ref(v_arg_2181_);
lean_dec_ref(v_arg_2180_);
lean_dec_ref(v_x_2141_);
struct lean_results_1 _res = {v___y_2199_, v___y_2200_};
return _res;
}
}
else
{
lean_dec(v___x_2191_);
lean_dec(v___y_2189_);
lean_dec_ref(v___x_2186_);
lean_dec(v___x_2185_);
lean_dec(v___y_2182_);
lean_dec_ref(v_arg_2181_);
lean_dec_ref(v_arg_2180_);
lean_dec_ref(v_x_2141_);
struct lean_results_1 _res = {v___y_2195_, v___y_2196_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2186_);
lean_dec(v___x_2185_);
lean_dec(v___y_2182_);
lean_dec_ref(v_arg_2181_);
lean_dec_ref(v_arg_2180_);
lean_dec_ref(v_x_2141_);
struct lean_results_1 _res = {v___y_2189_, v___y_2190_};
return _res;
}
}
else
{
uint8_t v_tag_2206_; 
lean_dec_ref(v_arg_2181_);
lean_dec_ref(v_arg_2180_);
lean_dec(v_a_2170_);
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
v_tag_2206_ = 1;
struct lean_results_1 _res = {v___y_2182_, v_tag_2206_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_a_2170_);
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
struct lean_results_1 _res = {v___y_2171_, v___y_2172_};
return _res;
}
}
else
{
lean_dec_ref(v_codomain_2142_);
lean_dec_ref(v_x_2141_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2169_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2169_);
lean_dec_ref(v___x_2169_);
return _res;
}
}
else
{
lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; uint8_t v_tag_2212_; 
lean_dec_ref(v_codomain_2142_);
v___x_2207_ = lean_unsigned_to_nat(0u);
v___x_2208_ = lean_array_get_borrowed(v___x_2160_, v_alts_2143_, v___x_2207_);
v___x_2209_ = lean_mk_empty_array_with_capacity(v___x_2167_);
v___x_2210_ = lean_array_push(v___x_2209_, v_x_2141_);
lean_inc(v___x_2208_);
v___x_2211_ = l_Lean_Expr_beta(v___x_2208_, v___x_2210_);
v_tag_2212_ = 0;
struct lean_results_1 _res = {v___x_2211_, v_tag_2212_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__0(lean_object* v_ctor_2220_, lean_object* v___x_2221_, lean_object* v_arg_2222_, lean_object* v_arg_2223_, lean_object* v___x_2224_, lean_object* v_a_2225_, lean_object* v_alts_2226_, uint8_t v___x_2227_, uint8_t v___x_2228_, uint8_t v___x_2229_, lean_object* v_y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___y_2240_; uint8_t v___y_2241_; 
v___x_2236_ = l_Lean_Expr_const___override(v_ctor_2220_, v___x_2221_);
lean_inc_ref_n(v_y_2230_, 2);
v___x_2237_ = l_Lean_mkApp3(v___x_2236_, v_arg_2222_, v_arg_2223_, v_y_2230_);
lean_inc_ref(v___x_2224_);
v___x_2238_ = lean_array_push(v___x_2224_, v___x_2237_);
v___x_2239_ = l_Lean_Expr_beta(v_a_2225_, v___x_2238_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(v_y_2230_, v___x_2239_, v_alts_2226_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v___y_2240_ = _res.v0;
v___y_2241_ = _res.v1;
}
if (v___y_2241_ == 0)
{
lean_object* v___x_2242_; lean_object* v___y_2243_; uint8_t v___y_2244_; 
v___x_2242_ = lean_array_push(v___x_2224_, v_y_2230_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2242_, v___y_2240_, v___x_2227_, v___x_2228_, v___x_2227_, v___x_2228_, v___x_2229_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
v___y_2243_ = _res.v0;
v___y_2244_ = _res.v1;
}
lean_dec_ref(v___x_2242_);
struct lean_results_1 _res = {v___y_2243_, v___y_2244_};
return _res;
}
else
{
lean_dec_ref(v_y_2230_);
lean_dec_ref(v___x_2224_);
struct lean_results_1 _res = {v___y_2240_, v___y_2241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1___boxed(lean_object** _args){
lean_object* v___x_2245_ = _args[0];
lean_object* v___x_2246_ = _args[1];
lean_object* v_arg_2247_ = _args[2];
lean_object* v_arg_2248_ = _args[3];
lean_object* v___x_2249_ = _args[4];
lean_object* v_a_2250_ = _args[5];
lean_object* v___x_2251_ = _args[6];
lean_object* v___x_2252_ = _args[7];
lean_object* v___x_2253_ = _args[8];
lean_object* v___x_2254_ = _args[9];
lean_object* v_ctor_2255_ = _args[10];
lean_object* v_d_2256_ = _args[11];
lean_object* v_alts_2257_ = _args[12];
lean_object* v___y_2258_ = _args[13];
lean_object* v___y_2259_ = _args[14];
lean_object* v___y_2260_ = _args[15];
lean_object* v___y_2261_ = _args[16];
lean_object* v___y_2262_ = _args[17];
_start:
{
uint8_t v___x_2113__boxed_2263_; uint8_t v___x_2114__boxed_2264_; uint8_t v___x_2115__boxed_2265_; lean_object* v_res_2266_; 
v___x_2113__boxed_2263_ = lean_unbox(v___x_2251_);
v___x_2114__boxed_2264_ = lean_unbox(v___x_2252_);
v___x_2115__boxed_2265_ = lean_unbox(v___x_2253_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___lam__1(v___x_2245_, v___x_2246_, v_arg_2247_, v_arg_2248_, v___x_2249_, v_a_2250_, v___x_2113__boxed_2263_, v___x_2114__boxed_2264_, v___x_2115__boxed_2265_, v___x_2254_, v_ctor_2255_, v_d_2256_, v_alts_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
lean_dec_ref(v___x_2254_);
lean_dec(v___x_2245_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn___boxed(lean_object* v_x_2267_, lean_object* v_codomain_2268_, lean_object* v_alts_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_){
_start:
{
lean_object* v_res_2275_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(v_x_2267_, v_codomain_2268_, v_alts_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_);
v_res_2275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2275_, 0, _res.v0);
}
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec_ref(v_a_2270_);
lean_dec_ref(v_alts_2269_);
return v_res_2275_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; 
v___x_2277_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1));
v___x_2278_ = lean_unsigned_to_nat(21u);
v___x_2279_ = lean_unsigned_to_nat(436u);
v___x_2280_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__0));
v___x_2281_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_2282_ = l_mkPanicMessageWithDecl(v___x_2281_, v___x_2280_, v___x_2279_, v___x_2278_, v___x_2277_);
return v___x_2282_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0(lean_object* v___x_2283_, lean_object* v_es_2284_, lean_object* v_xs_2285_, lean_object* v_codomain_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
lean_object* v___x_2292_; uint8_t v___x_2293_; 
v___x_2292_ = lean_array_get_size(v_xs_2285_);
v___x_2293_ = lean_nat_dec_eq(v___x_2292_, v___x_2283_);
if (v___x_2293_ == 0)
{
lean_object* v___x_2294_; 
lean_dec_ref(v_codomain_2286_);
v___x_2294_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1, &l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1_once, _init_l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___closed__1);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_2294_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
}
else
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___y_2299_; uint8_t v___y_2300_; 
v___x_2297_ = lean_unsigned_to_nat(0u);
v___x_2298_ = lean_array_fget_borrowed(v_xs_2285_, v___x_2297_);
lean_inc(v___x_2298_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(v___x_2298_, v_codomain_2286_, v_es_2284_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
if (v___y_2300_ == 0)
{
lean_object* v___x_2301_; lean_object* v___x_2302_; uint8_t v___x_2303_; uint8_t v___x_2304_; lean_object* v___y_2305_; uint8_t v___y_2306_; 
v___x_2301_ = lean_mk_empty_array_with_capacity(v___x_2283_);
lean_inc(v___x_2298_);
v___x_2302_ = lean_array_push(v___x_2301_, v___x_2298_);
v___x_2303_ = 0;
v___x_2304_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2302_, v___y_2299_, v___x_2303_, v___x_2293_, v___x_2303_, v___x_2293_, v___x_2304_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v___y_2305_ = _res.v0;
v___y_2306_ = _res.v1;
}
lean_dec_ref(v___x_2302_);
struct lean_results_1 _res = {v___y_2305_, v___y_2306_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2299_, v___y_2300_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___boxed(lean_object* v___x_2307_, lean_object* v_es_2308_, lean_object* v_xs_2309_, lean_object* v_codomain_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v_res_2316_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0(v___x_2307_, v_es_2308_, v_xs_2309_, v_codomain_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_);
v_res_2316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2316_, 0, _res.v0);
}
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec_ref(v___y_2311_);
lean_dec_ref(v_xs_2309_);
lean_dec_ref(v_es_2308_);
lean_dec(v___x_2307_);
return v_res_2316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType(lean_object* v_resultType_2317_, lean_object* v_es_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_){
_start:
{
lean_object* v___x_2324_; lean_object* v___f_2325_; lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2324_ = lean_unsigned_to_nat(1u);
v___f_2325_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___lam__0___boxed), 9, 2);
lean_closure_set(v___f_2325_, 0, v___x_2324_);
lean_closure_set(v___f_2325_, 1, v_es_2318_);
v___x_2326_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0));
v___x_2327_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v_resultType_2317_, v___x_2326_, v___f_2325_, v___x_2327_, v___x_2327_, v_a_2319_, v_a_2320_, v_a_2321_, v_a_2322_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType___boxed(lean_object* v_resultType_2330_, lean_object* v_es_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_){
_start:
{
lean_object* v_res_2337_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType(v_resultType_2330_, v_es_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_);
v_res_2337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2337_, 0, _res.v0);
}
lean_dec(v_a_2335_);
lean_dec_ref(v_a_2334_);
lean_dec(v_a_2333_);
lean_dec_ref(v_a_2332_);
return v_res_2337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0(size_t v_sz_2338_, size_t v_i_2339_, lean_object* v_bs_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_){
_start:
{
uint8_t v___x_2346_; 
v___x_2346_ = lean_usize_dec_lt(v_i_2339_, v_sz_2338_);
if (v___x_2346_ == 0)
{
uint8_t v_tag_2347_; 
v_tag_2347_ = 0;
struct lean_results_1 _res = {v_bs_2340_, v_tag_2347_};
return _res;
}
else
{
lean_object* v_v_2348_; lean_object* v___x_2349_; lean_object* v_bs_x27_2350_; lean_object* v___x_2351_; 
v_v_2348_ = lean_array_uget(v_bs_2340_, v_i_2339_);
v___x_2349_ = lean_unsigned_to_nat(0u);
v_bs_x27_2350_ = lean_array_uset(v_bs_2340_, v_i_2339_, v___x_2349_);
v___x_2351_ = lean_infer_type(v_v_2348_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_);
if (lean_ptr_tag(v___x_2351_) == 0)
{
lean_object* v_a_2352_; size_t v___x_2353_; size_t v___x_2354_; lean_object* v___x_2355_; 
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2352_);
lean_dec_ref_known(v___x_2351_, 1);
v___x_2353_ = ((size_t)1ULL);
v___x_2354_ = lean_usize_add(v_i_2339_, v___x_2353_);
v___x_2355_ = lean_array_uset(v_bs_x27_2350_, v_i_2339_, v_a_2352_);
v_i_2339_ = v___x_2354_;
v_bs_2340_ = v___x_2355_;
goto _start;
}
else
{
lean_object* v_a_2358_; uint8_t v_tag_2359_; 
lean_dec_ref(v_bs_x27_2350_);
v_a_2358_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2358_);
lean_dec_ref_known(v___x_2351_, 1);
v_tag_2359_ = 1;
struct lean_results_1 _res = {v_a_2358_, v_tag_2359_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0___boxed(lean_object* v_sz_2360_, lean_object* v_i_2361_, lean_object* v_bs_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
size_t v_sz_boxed_2368_; size_t v_i_boxed_2369_; lean_object* v_res_2370_; 
v_sz_boxed_2368_ = lean_unbox_usize(v_sz_2360_);
lean_dec(v_sz_2360_);
v_i_boxed_2369_ = lean_unbox_usize(v_i_2361_);
lean_dec(v_i_2361_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0(v_sz_boxed_2368_, v_i_boxed_2369_, v_bs_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_);
v_res_2370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2370_, 0, _res.v0);
}
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
lean_dec(v___y_2364_);
lean_dec_ref(v___y_2363_);
return v_res_2370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurry(lean_object* v_es_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_){
_start:
{
size_t v_sz_2377_; size_t v___x_2378_; lean_object* v___y_2379_; uint8_t v___y_2380_; 
v_sz_2377_ = lean_array_size(v_es_2371_);
v___x_2378_ = ((size_t)0ULL);
lean_inc_ref(v_es_2371_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0(v_sz_2377_, v___x_2378_, v_es_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_);
v___y_2379_ = _res.v0;
v___y_2380_ = _res.v1;
}
if (v___y_2380_ == 0)
{
lean_object* v___y_2381_; uint8_t v___y_2382_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryType(v___y_2379_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
if (v___y_2382_ == 0)
{
return l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType(v___y_2381_, v_es_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_);
}
else
{
lean_dec_ref(v_es_2371_);
struct lean_results_1 _res = {v___y_2381_, v___y_2382_};
return _res;
}
}
else
{
uint8_t v_tag_2385_; 
lean_dec_ref(v_es_2371_);
v_tag_2385_ = 1;
struct lean_results_1 _res = {v___y_2379_, v_tag_2385_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurry___boxed(lean_object* v_es_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_){
_start:
{
lean_object* v_res_2392_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurry(v_es_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_);
v_res_2392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2392_, 0, _res.v0);
}
lean_dec(v_a_2390_);
lean_dec_ref(v_a_2389_);
lean_dec(v_a_2388_);
lean_dec_ref(v_a_2387_);
return v_res_2392_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
v___x_2394_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___lam__0___closed__1));
v___x_2395_ = lean_unsigned_to_nat(21u);
v___x_2396_ = lean_unsigned_to_nat(456u);
v___x_2397_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__0));
v___x_2398_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_2399_ = l_mkPanicMessageWithDecl(v___x_2398_, v___x_2397_, v___x_2396_, v___x_2395_, v___x_2394_);
return v___x_2399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0(lean_object* v___x_2400_, lean_object* v_es_2401_, lean_object* v_xs_2402_, lean_object* v_codomain_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_){
_start:
{
lean_object* v___x_2409_; uint8_t v___x_2410_; 
v___x_2409_ = lean_array_get_size(v_xs_2402_);
v___x_2410_ = lean_nat_dec_eq(v___x_2409_, v___x_2400_);
if (v___x_2410_ == 0)
{
lean_object* v___x_2411_; 
lean_dec_ref(v_codomain_2403_);
v___x_2411_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1, &l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1_once, _init_l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___closed__1);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_2411_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
}
else
{
lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___y_2416_; uint8_t v___y_2417_; 
v___x_2414_ = lean_unsigned_to_nat(0u);
v___x_2415_ = lean_array_fget_borrowed(v_xs_2402_, v___x_2414_);
lean_inc(v___x_2415_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_casesOn(v___x_2415_, v_codomain_2403_, v_es_2401_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2416_ = _res.v0;
v___y_2417_ = _res.v1;
}
if (v___y_2417_ == 0)
{
lean_object* v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; uint8_t v___x_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v___x_2418_ = lean_mk_empty_array_with_capacity(v___x_2400_);
lean_inc(v___x_2415_);
v___x_2419_ = lean_array_push(v___x_2418_, v___x_2415_);
v___x_2420_ = 0;
v___x_2421_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2419_, v___y_2416_, v___x_2420_, v___x_2410_, v___x_2420_, v___x_2410_, v___x_2421_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
lean_dec_ref(v___x_2419_);
struct lean_results_1 _res = {v___y_2422_, v___y_2423_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2416_, v___y_2417_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___boxed(lean_object* v___x_2424_, lean_object* v_es_2425_, lean_object* v_xs_2426_, lean_object* v_codomain_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_){
_start:
{
lean_object* v_res_2433_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0(v___x_2424_, v_es_2425_, v_xs_2426_, v_codomain_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_);
v_res_2433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2433_, 0, _res.v0);
}
lean_dec(v___y_2431_);
lean_dec_ref(v___y_2430_);
lean_dec(v___y_2429_);
lean_dec_ref(v___y_2428_);
lean_dec_ref(v_xs_2426_);
lean_dec_ref(v_es_2425_);
lean_dec(v___x_2424_);
return v_res_2433_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_uncurryND(lean_object* v_es_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_){
_start:
{
size_t v_sz_2440_; size_t v___x_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; 
v_sz_2440_ = lean_array_size(v_es_2434_);
v___x_2441_ = ((size_t)0ULL);
lean_inc_ref(v_es_2434_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_uncurry_spec__0(v_sz_2440_, v___x_2441_, v_es_2434_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_);
v___y_2442_ = _res.v0;
v___y_2443_ = _res.v1;
}
if (v___y_2443_ == 0)
{
lean_object* v___y_2444_; uint8_t v___y_2445_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryTypeND(v___y_2442_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_);
v___y_2444_ = _res.v0;
v___y_2445_ = _res.v1;
}
if (v___y_2445_ == 0)
{
lean_object* v___x_2446_; lean_object* v___f_2447_; lean_object* v___x_2448_; uint8_t v___x_2449_; 
v___x_2446_ = lean_unsigned_to_nat(1u);
v___f_2447_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_Mutual_uncurryND___lam__0___boxed), 9, 2);
lean_closure_set(v___f_2447_, 0, v___x_2446_);
lean_closure_set(v___f_2447_, 1, v_es_2434_);
v___x_2448_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__0));
v___x_2449_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__2___redArg(v___y_2444_, v___x_2448_, v___f_2447_, v___x_2449_, v___x_2449_, v_a_2435_, v_a_2436_, v_a_2437_, v_a_2438_);
}
else
{
lean_dec_ref(v_es_2434_);
struct lean_results_1 _res = {v___y_2444_, v___y_2445_};
return _res;
}
}
else
{
uint8_t v_tag_2452_; 
lean_dec_ref(v_es_2434_);
v_tag_2452_ = 1;
struct lean_results_1 _res = {v___y_2442_, v_tag_2452_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_uncurryND___boxed(lean_object* v_es_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_){
_start:
{
lean_object* v_res_2459_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_uncurryND(v_es_2453_, v_a_2454_, v_a_2455_, v_a_2456_, v_a_2457_);
v_res_2459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2459_, 0, _res.v0);
}
lean_dec(v_a_2457_);
lean_dec_ref(v_a_2456_);
lean_dec(v_a_2455_);
lean_dec_ref(v_a_2454_);
return v_res_2459_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0(lean_object* v_a_2460_, lean_object* v_domain_2461_, lean_object* v___x_2462_, lean_object* v_type_2463_, uint8_t v___x_2464_, lean_object* v_x_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_){
_start:
{
lean_object* v___x_2471_; lean_object* v___y_2472_; uint8_t v___y_2473_; 
v___x_2471_ = l_List_lengthTR___redArg(v_a_2460_);
lean_inc_ref(v_x_2465_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v___x_2471_, v_domain_2461_, v___x_2462_, v_x_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v___y_2472_ = _res.v0;
v___y_2473_ = _res.v1;
}
lean_dec(v___x_2471_);
if (v___y_2473_ == 0)
{
lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___y_2477_; uint8_t v___y_2478_; 
v___x_2474_ = lean_unsigned_to_nat(1u);
v___x_2475_ = lean_mk_empty_array_with_capacity(v___x_2474_);
lean_inc_ref(v___x_2475_);
v___x_2476_ = lean_array_push(v___x_2475_, v___y_2472_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_2463_, v___x_2476_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
lean_dec_ref(v___x_2476_);
if (v___y_2478_ == 0)
{
lean_object* v___x_2479_; uint8_t v___x_2480_; uint8_t v___x_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; 
v___x_2479_ = lean_array_push(v___x_2475_, v_x_2465_);
v___x_2480_ = 0;
v___x_2481_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_2479_, v___y_2477_, v___x_2480_, v___x_2464_, v___x_2464_, v___x_2481_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
lean_dec_ref(v___x_2479_);
struct lean_results_1 _res = {v___y_2482_, v___y_2483_};
return _res;
}
else
{
lean_dec_ref(v___x_2475_);
lean_dec_ref(v_x_2465_);
struct lean_results_1 _res = {v___y_2477_, v___y_2478_};
return _res;
}
}
else
{
lean_dec_ref(v_x_2465_);
lean_dec_ref(v_type_2463_);
struct lean_results_1 _res = {v___y_2472_, v___y_2473_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0___boxed(lean_object* v_a_2484_, lean_object* v_domain_2485_, lean_object* v___x_2486_, lean_object* v_type_2487_, lean_object* v___x_2488_, lean_object* v_x_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_){
_start:
{
uint8_t v___x_718__boxed_2495_; lean_object* v_res_2496_; 
v___x_718__boxed_2495_ = lean_unbox(v___x_2488_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0(v_a_2484_, v_domain_2485_, v___x_2486_, v_type_2487_, v___x_718__boxed_2495_, v_x_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_);
v_res_2496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2496_, 0, _res.v0);
}
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
lean_dec(v___y_2491_);
lean_dec_ref(v___y_2490_);
lean_dec(v___x_2486_);
lean_dec(v_a_2484_);
return v_res_2496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg(lean_object* v_a_2497_, lean_object* v_domain_2498_, lean_object* v_type_2499_, size_t v_sz_2500_, size_t v_i_2501_, lean_object* v_bs_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_){
_start:
{
uint8_t v___x_2508_; 
v___x_2508_ = lean_usize_dec_lt(v_i_2501_, v_sz_2500_);
if (v___x_2508_ == 0)
{
uint8_t v_tag_2509_; 
lean_dec_ref(v_type_2499_);
lean_dec_ref(v_domain_2498_);
lean_dec(v_a_2497_);
v_tag_2509_ = 0;
struct lean_results_1 _res = {v_bs_2502_, v_tag_2509_};
return _res;
}
else
{
lean_object* v_v_2510_; lean_object* v___x_2511_; lean_object* v_bs_x27_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___f_2515_; lean_object* v___x_2516_; lean_object* v___y_2517_; uint8_t v___y_2518_; 
v_v_2510_ = lean_array_uget(v_bs_2502_, v_i_2501_);
v___x_2511_ = lean_unsigned_to_nat(0u);
v_bs_x27_2512_ = lean_array_uset(v_bs_2502_, v_i_2501_, v___x_2511_);
v___x_2513_ = lean_usize_to_nat(v_i_2501_);
v___x_2514_ = lean_box(v___x_2508_);
lean_inc_ref(v_type_2499_);
lean_inc_ref(v_domain_2498_);
lean_inc(v_a_2497_);
v___f_2515_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_2515_, 0, v_a_2497_);
lean_closure_set(v___f_2515_, 1, v_domain_2498_);
lean_closure_set(v___f_2515_, 2, v___x_2513_);
lean_closure_set(v___f_2515_, 3, v_type_2499_);
lean_closure_set(v___f_2515_, 4, v___x_2514_);
v___x_2516_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_uncurry___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___x_2516_, v_v_2510_, v___f_2515_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_);
v___y_2517_ = _res.v0;
v___y_2518_ = _res.v1;
}
if (v___y_2518_ == 0)
{
size_t v___x_2519_; size_t v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = ((size_t)1ULL);
v___x_2520_ = lean_usize_add(v_i_2501_, v___x_2519_);
v___x_2521_ = lean_array_uset(v_bs_x27_2512_, v_i_2501_, v___y_2517_);
v_i_2501_ = v___x_2520_;
v_bs_2502_ = v___x_2521_;
goto _start;
}
else
{
uint8_t v_tag_2524_; 
lean_dec_ref(v_bs_x27_2512_);
lean_dec_ref(v_type_2499_);
lean_dec_ref(v_domain_2498_);
lean_dec(v_a_2497_);
v_tag_2524_ = 1;
struct lean_results_1 _res = {v___y_2517_, v_tag_2524_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg___boxed(lean_object* v_a_2525_, lean_object* v_domain_2526_, lean_object* v_type_2527_, lean_object* v_sz_2528_, lean_object* v_i_2529_, lean_object* v_bs_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_){
_start:
{
size_t v_sz_boxed_2536_; size_t v_i_boxed_2537_; lean_object* v_res_2538_; 
v_sz_boxed_2536_ = lean_unbox_usize(v_sz_2528_);
lean_dec(v_sz_2528_);
v_i_boxed_2537_ = lean_unbox_usize(v_i_2529_);
lean_dec(v_i_2529_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg(v_a_2525_, v_domain_2526_, v_type_2527_, v_sz_boxed_2536_, v_i_boxed_2537_, v_bs_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_);
v_res_2538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2538_, 0, _res.v0);
}
lean_dec(v___y_2534_);
lean_dec_ref(v___y_2533_);
lean_dec(v___y_2532_);
lean_dec_ref(v___y_2531_);
return v_res_2538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_Mutual_curryType(lean_object* v_n_2539_, lean_object* v_type_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_){
_start:
{
lean_object* v___y_2547_; lean_object* v___y_2548_; lean_object* v___y_2549_; lean_object* v___y_2550_; uint8_t v___x_2560_; 
v___x_2560_ = l_Lean_Expr_isForall(v_type_2540_);
if (v___x_2560_ == 0)
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___y_2564_; uint8_t v___y_2565_; uint8_t v_tag_2566_; 
v___x_2561_ = lean_obj_once(&l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1, &l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1_once, _init_l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType___closed__1);
v___x_2562_ = l_Lean_MessageData_ofExpr(v_type_2540_);
v___x_2563_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2563_, 0, v___x_2561_);
lean_ctor_set(v___x_2563_, 1, v___x_2562_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_2563_, v_a_2541_, v_a_2542_, v_a_2543_, v_a_2544_);
v___y_2564_ = _res.v0;
v___y_2565_ = _res.v1;
}
v_tag_2566_ = 1;
struct lean_results_1 _res = {v___y_2564_, v_tag_2566_};
return _res;
}
else
{
v___y_2547_ = v_a_2541_;
v___y_2548_ = v_a_2542_;
v___y_2549_ = v_a_2543_;
v___y_2550_ = v_a_2544_;
goto v___jp_2546_;
}
v___jp_2546_:
{
lean_object* v_domain_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; 
v_domain_2551_ = l_Lean_Expr_bindingDomain_x21(v_type_2540_);
lean_inc_ref(v_domain_2551_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v_n_2539_, v_domain_2551_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
if (v___y_2553_ == 0)
{
lean_object* v___x_2554_; size_t v_sz_2555_; size_t v___x_2556_; 
lean_inc(v___y_2552_);
v___x_2554_ = lean_array_mk(v___y_2552_);
v_sz_2555_ = lean_array_size(v___x_2554_);
v___x_2556_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg(v___y_2552_, v_domain_2551_, v_type_2540_, v_sz_2555_, v___x_2556_, v___x_2554_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_);
}
else
{
uint8_t v_tag_2559_; 
lean_dec_ref(v_domain_2551_);
lean_dec_ref(v_type_2540_);
v_tag_2559_ = 1;
struct lean_results_1 _res = {v___y_2552_, v_tag_2559_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_Mutual_curryType___boxed(lean_object* v_n_2567_, lean_object* v_type_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_){
_start:
{
lean_object* v_res_2574_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_curryType(v_n_2567_, v_type_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_);
v_res_2574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2574_, 0, _res.v0);
}
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
lean_dec(v_a_2570_);
lean_dec_ref(v_a_2569_);
lean_dec(v_n_2567_);
return v_res_2574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0(lean_object* v_a_2575_, lean_object* v_domain_2576_, lean_object* v_type_2577_, lean_object* v_as_2578_, size_t v_sz_2579_, size_t v_i_2580_, lean_object* v_bs_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___redArg(v_a_2575_, v_domain_2576_, v_type_2577_, v_sz_2579_, v_i_2580_, v_bs_2581_, v___y_2582_, v___y_2583_, v___y_2584_, v___y_2585_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0___boxed(lean_object* v_a_2589_, lean_object* v_domain_2590_, lean_object* v_type_2591_, lean_object* v_as_2592_, lean_object* v_sz_2593_, lean_object* v_i_2594_, lean_object* v_bs_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
size_t v_sz_boxed_2601_; size_t v_i_boxed_2602_; lean_object* v_res_2603_; 
v_sz_boxed_2601_ = lean_unbox_usize(v_sz_2593_);
lean_dec(v_sz_2593_);
v_i_boxed_2602_ = lean_unbox_usize(v_i_2594_);
lean_dec(v_i_2594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_ArgsPacker_Mutual_curryType_spec__0(v_a_2589_, v_domain_2590_, v_type_2591_, v_as_2592_, v_sz_boxed_2601_, v_i_boxed_2602_, v_bs_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_);
v_res_2603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2603_, 0, _res.v0);
}
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec_ref(v_as_2592_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_numFuncs(lean_object* v_argsPacker_2604_){
_start:
{
lean_object* v___x_2605_; 
v___x_2605_ = lean_array_get_size(v_argsPacker_2604_);
return v___x_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_numFuncs___boxed(lean_object* v_argsPacker_2606_){
_start:
{
lean_object* v_res_2607_; 
v_res_2607_ = l_Lean_Meta_ArgsPacker_numFuncs(v_argsPacker_2606_);
lean_dec_ref(v_argsPacker_2606_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0(size_t v_sz_2608_, size_t v_i_2609_, lean_object* v_bs_2610_){
_start:
{
uint8_t v___x_2611_; 
v___x_2611_ = lean_usize_dec_lt(v_i_2609_, v_sz_2608_);
if (v___x_2611_ == 0)
{
return v_bs_2610_;
}
else
{
lean_object* v_v_2612_; lean_object* v___x_2613_; lean_object* v_bs_x27_2614_; lean_object* v___x_2615_; size_t v___x_2616_; size_t v___x_2617_; lean_object* v___x_2618_; 
v_v_2612_ = lean_array_uget(v_bs_2610_, v_i_2609_);
v___x_2613_ = lean_unsigned_to_nat(0u);
v_bs_x27_2614_ = lean_array_uset(v_bs_2610_, v_i_2609_, v___x_2613_);
v___x_2615_ = lean_array_get_size(v_v_2612_);
lean_dec(v_v_2612_);
v___x_2616_ = ((size_t)1ULL);
v___x_2617_ = lean_usize_add(v_i_2609_, v___x_2616_);
v___x_2618_ = lean_array_uset(v_bs_x27_2614_, v_i_2609_, v___x_2615_);
v_i_2609_ = v___x_2617_;
v_bs_2610_ = v___x_2618_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0___boxed(lean_object* v_sz_2620_, lean_object* v_i_2621_, lean_object* v_bs_2622_){
_start:
{
size_t v_sz_boxed_2623_; size_t v_i_boxed_2624_; lean_object* v_res_2625_; 
v_sz_boxed_2623_ = lean_unbox_usize(v_sz_2620_);
lean_dec(v_sz_2620_);
v_i_boxed_2624_ = lean_unbox_usize(v_i_2621_);
lean_dec(v_i_2621_);
v_res_2625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0(v_sz_boxed_2623_, v_i_boxed_2624_, v_bs_2622_);
return v_res_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_arities(lean_object* v_argsPacker_2626_){
_start:
{
size_t v_sz_2627_; size_t v___x_2628_; lean_object* v___x_2629_; 
v_sz_2627_ = lean_array_size(v_argsPacker_2626_);
v___x_2628_ = ((size_t)0ULL);
v___x_2629_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_ArgsPacker_arities_spec__0(v_sz_2627_, v___x_2628_, v_argsPacker_2626_);
return v___x_2629_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0(void){
_start:
{
lean_object* v___x_2630_; 
v___x_2630_ = l_Array_instInhabited___redArg();
return v___x_2630_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_ArgsPacker_onlyOneUnary(lean_object* v_argsPacker_2631_){
_start:
{
lean_object* v___x_2632_; lean_object* v___x_2633_; uint8_t v___x_2634_; 
v___x_2632_ = lean_array_get_size(v_argsPacker_2631_);
v___x_2633_ = lean_unsigned_to_nat(1u);
v___x_2634_ = lean_nat_dec_eq(v___x_2632_, v___x_2633_);
if (v___x_2634_ == 0)
{
return v___x_2634_;
}
else
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; uint8_t v___x_2639_; 
v___x_2635_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0, &l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0_once, _init_l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0);
v___x_2636_ = lean_unsigned_to_nat(0u);
v___x_2637_ = lean_array_get_borrowed(v___x_2635_, v_argsPacker_2631_, v___x_2636_);
v___x_2638_ = lean_array_get_size(v___x_2637_);
v___x_2639_ = lean_nat_dec_eq(v___x_2638_, v___x_2633_);
return v___x_2639_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_onlyOneUnary___boxed(lean_object* v_argsPacker_2640_){
_start:
{
uint8_t v_res_2641_; lean_object* v_r_2642_; 
v_res_2641_ = l_Lean_Meta_ArgsPacker_onlyOneUnary(v_argsPacker_2640_);
lean_dec_ref(v_argsPacker_2640_);
v_r_2642_ = lean_box(v_res_2641_);
return v_r_2642_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_pack___closed__2(void){
_start:
{
lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2645_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_pack___closed__1));
v___x_2646_ = lean_unsigned_to_nat(2u);
v___x_2647_ = lean_unsigned_to_nat(491u);
v___x_2648_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_pack___closed__0));
v___x_2649_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_2650_ = l_mkPanicMessageWithDecl(v___x_2649_, v___x_2648_, v___x_2647_, v___x_2646_, v___x_2645_);
return v___x_2650_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_pack___closed__4(void){
_start:
{
lean_object* v___x_2652_; lean_object* v___x_2653_; lean_object* v___x_2654_; lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___x_2652_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_pack___closed__3));
v___x_2653_ = lean_unsigned_to_nat(2u);
v___x_2654_ = lean_unsigned_to_nat(492u);
v___x_2655_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_pack___closed__0));
v___x_2656_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_2657_ = l_mkPanicMessageWithDecl(v___x_2656_, v___x_2655_, v___x_2654_, v___x_2653_, v___x_2652_);
return v___x_2657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_pack(lean_object* v_argsPacker_2658_, lean_object* v_domain_2659_, lean_object* v_fidx_2660_, lean_object* v_args_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_){
_start:
{
lean_object* v___x_2667_; uint8_t v___x_2668_; 
v___x_2667_ = lean_array_get_size(v_argsPacker_2658_);
v___x_2668_ = lean_nat_dec_lt(v_fidx_2660_, v___x_2667_);
if (v___x_2668_ == 0)
{
lean_object* v___x_2669_; 
lean_dec(v_fidx_2660_);
lean_dec_ref(v_domain_2659_);
v___x_2669_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_pack___closed__2, &l_Lean_Meta_ArgsPacker_pack___closed__2_once, _init_l_Lean_Meta_ArgsPacker_pack___closed__2);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_2669_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_);
}
else
{
lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; uint8_t v___x_2676_; 
v___x_2672_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0, &l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0_once, _init_l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0);
v___x_2673_ = lean_array_get_size(v_args_2661_);
v___x_2674_ = lean_array_get_borrowed(v___x_2672_, v_argsPacker_2658_, v_fidx_2660_);
v___x_2675_ = lean_array_get_size(v___x_2674_);
v___x_2676_ = lean_nat_dec_eq(v___x_2673_, v___x_2675_);
if (v___x_2676_ == 0)
{
lean_object* v___x_2677_; 
lean_dec(v_fidx_2660_);
lean_dec_ref(v_domain_2659_);
v___x_2677_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_pack___closed__4, &l_Lean_Meta_ArgsPacker_pack___closed__4_once, _init_l_Lean_Meta_ArgsPacker_pack___closed__4);
return l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0(v___x_2677_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_);
}
else
{
lean_object* v___x_2680_; lean_object* v___y_2681_; uint8_t v___y_2682_; 
v___x_2680_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_domain_2659_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v___x_2667_, v_domain_2659_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_);
v___y_2681_ = _res.v0;
v___y_2682_ = _res.v1;
}
if (v___y_2682_ == 0)
{
lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___y_2685_; uint8_t v___y_2686_; 
lean_inc(v_fidx_2660_);
v___x_2683_ = l_List_get_x21Internal___redArg(v___x_2680_, v___y_2681_, v_fidx_2660_);
lean_dec(v___y_2681_);
v___x_2684_ = l_Lean_Meta_ArgsPacker_Unary_pack(v___x_2683_, v_args_2661_);
lean_dec(v___x_2683_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v___x_2667_, v_domain_2659_, v_fidx_2660_, v___x_2684_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_);
v___y_2685_ = _res.v0;
v___y_2686_ = _res.v1;
}
lean_dec(v_fidx_2660_);
struct lean_results_1 _res = {v___y_2685_, v___y_2686_};
return _res;
}
else
{
uint8_t v_tag_2687_; 
lean_dec(v_fidx_2660_);
lean_dec_ref(v_domain_2659_);
v_tag_2687_ = 1;
struct lean_results_1 _res = {v___y_2681_, v_tag_2687_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_pack___boxed(lean_object* v_argsPacker_2688_, lean_object* v_domain_2689_, lean_object* v_fidx_2690_, lean_object* v_args_2691_, lean_object* v_a_2692_, lean_object* v_a_2693_, lean_object* v_a_2694_, lean_object* v_a_2695_, lean_object* v_a_2696_){
_start:
{
lean_object* v_res_2697_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_pack(v_argsPacker_2688_, v_domain_2689_, v_fidx_2690_, v_args_2691_, v_a_2692_, v_a_2693_, v_a_2694_, v_a_2695_);
v_res_2697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2697_, 0, _res.v0);
}
lean_dec(v_a_2695_);
lean_dec_ref(v_a_2694_);
lean_dec(v_a_2693_);
lean_dec_ref(v_a_2692_);
lean_dec_ref(v_args_2691_);
lean_dec_ref(v_argsPacker_2688_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_unpack(lean_object* v_argsPacker_2698_, lean_object* v_e_2699_){
_start:
{
lean_object* v___x_2700_; lean_object* v___x_2701_; 
v___x_2700_ = lean_array_get_size(v_argsPacker_2698_);
v___x_2701_ = l_Lean_Meta_ArgsPacker_Mutual_unpack(v___x_2700_, v_e_2699_);
if (!lean_is_scalar(v___x_2701_))
{
lean_object* v_val_2703_; lean_object* v___x_2705_; uint8_t v_isShared_2706_; uint8_t v_isSharedCheck_2723_; 
v_val_2703_ = lean_ctor_get(v___x_2701_, 0);
v_isSharedCheck_2723_ = !lean_is_exclusive(v___x_2701_);
if (v_isSharedCheck_2723_ == 0)
{
v___x_2705_ = v___x_2701_;
v_isShared_2706_ = v_isSharedCheck_2723_;
goto v_resetjp_2704_;
}
else
{
lean_inc(v_val_2703_);
lean_dec(v___x_2701_);
v___x_2705_ = lean_box(0);
v_isShared_2706_ = v_isSharedCheck_2723_;
goto v_resetjp_2704_;
}
v_resetjp_2704_:
{
lean_object* v_fst_2707_; lean_object* v_snd_2708_; lean_object* v___x_2710_; uint8_t v_isShared_2711_; uint8_t v_isSharedCheck_2722_; 
v_fst_2707_ = lean_ctor_get(v_val_2703_, 0);
v_snd_2708_ = lean_ctor_get(v_val_2703_, 1);
v_isSharedCheck_2722_ = !lean_is_exclusive(v_val_2703_);
if (v_isSharedCheck_2722_ == 0)
{
v___x_2710_ = v_val_2703_;
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
else
{
lean_inc(v_snd_2708_);
lean_inc(v_fst_2707_);
lean_dec(v_val_2703_);
v___x_2710_ = lean_box(0);
v_isShared_2711_ = v_isSharedCheck_2722_;
goto v_resetjp_2709_;
}
v_resetjp_2709_:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2717_; 
v___x_2712_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0, &l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0_once, _init_l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0);
v___x_2713_ = lean_array_get_borrowed(v___x_2712_, v_argsPacker_2698_, v_fst_2707_);
v___x_2714_ = lean_array_get_size(v___x_2713_);
v___x_2715_ = l_Lean_Meta_ArgsPacker_Unary_unpack(v___x_2714_, v_snd_2708_);
if (v_isShared_2711_ == 0)
{
lean_ctor_set(v___x_2710_, 1, v___x_2715_);
v___x_2717_ = v___x_2710_;
goto v_reusejp_2716_;
}
else
{
lean_object* v_reuseFailAlloc_2721_; 
v_reuseFailAlloc_2721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2721_, 0, v_fst_2707_);
lean_ctor_set(v_reuseFailAlloc_2721_, 1, v___x_2715_);
v___x_2717_ = v_reuseFailAlloc_2721_;
goto v_reusejp_2716_;
}
v_reusejp_2716_:
{
lean_object* v___x_2719_; 
if (v_isShared_2706_ == 0)
{
lean_ctor_set(v___x_2705_, 0, v___x_2717_);
v___x_2719_ = v___x_2705_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2720_; 
v_reuseFailAlloc_2720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2720_, 0, v___x_2717_);
v___x_2719_ = v_reuseFailAlloc_2720_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
return v___x_2719_;
}
}
}
}
}
else
{
lean_object* v___x_2702_; 
v___x_2702_ = lean_box(0);
return v___x_2702_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_unpack___boxed(lean_object* v_argsPacker_2724_, lean_object* v_e_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Lean_Meta_ArgsPacker_unpack(v_argsPacker_2724_, v_e_2725_);
lean_dec_ref(v_argsPacker_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0(lean_object* v_as_2727_, lean_object* v_bs_2728_, lean_object* v_i_2729_, lean_object* v_cs_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_){
_start:
{
lean_object* v___x_2736_; uint8_t v___x_2737_; 
v___x_2736_ = lean_array_get_size(v_as_2727_);
v___x_2737_ = lean_nat_dec_lt(v_i_2729_, v___x_2736_);
if (v___x_2737_ == 0)
{
uint8_t v_tag_2738_; 
lean_dec(v_i_2729_);
v_tag_2738_ = 0;
struct lean_results_1 _res = {v_cs_2730_, v_tag_2738_};
return _res;
}
else
{
lean_object* v___x_2739_; uint8_t v___x_2740_; 
v___x_2739_ = lean_array_get_size(v_bs_2728_);
v___x_2740_ = lean_nat_dec_lt(v_i_2729_, v___x_2739_);
if (v___x_2740_ == 0)
{
uint8_t v_tag_2741_; 
lean_dec(v_i_2729_);
v_tag_2741_ = 0;
struct lean_results_1 _res = {v_cs_2730_, v_tag_2741_};
return _res;
}
else
{
lean_object* v_a_2742_; lean_object* v_b_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; 
v_a_2742_ = lean_array_fget_borrowed(v_as_2727_, v_i_2729_);
v_b_2743_ = lean_array_fget_borrowed(v_bs_2728_, v_i_2729_);
lean_inc(v_b_2743_);
lean_inc(v_a_2742_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurryType(v_a_2742_, v_b_2743_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_);
v___y_2744_ = _res.v0;
v___y_2745_ = _res.v1;
}
if (v___y_2745_ == 0)
{
lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
v___x_2746_ = lean_unsigned_to_nat(1u);
v___x_2747_ = lean_nat_add(v_i_2729_, v___x_2746_);
lean_dec(v_i_2729_);
v___x_2748_ = lean_array_push(v_cs_2730_, v___y_2744_);
v_i_2729_ = v___x_2747_;
v_cs_2730_ = v___x_2748_;
goto _start;
}
else
{
uint8_t v_tag_2751_; 
lean_dec_ref(v_cs_2730_);
lean_dec(v_i_2729_);
v_tag_2751_ = 1;
struct lean_results_1 _res = {v___y_2744_, v_tag_2751_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0___boxed(lean_object* v_as_2752_, lean_object* v_bs_2753_, lean_object* v_i_2754_, lean_object* v_cs_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_, lean_object* v___y_2759_, lean_object* v___y_2760_){
_start:
{
lean_object* v_res_2761_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0(v_as_2752_, v_bs_2753_, v_i_2754_, v_cs_2755_, v___y_2756_, v___y_2757_, v___y_2758_, v___y_2759_);
v_res_2761_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2761_, 0, _res.v0);
}
lean_dec(v___y_2759_);
lean_dec_ref(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec_ref(v_bs_2753_);
lean_dec_ref(v_as_2752_);
return v_res_2761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryType(lean_object* v_argsPacker_2762_, lean_object* v_types_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___y_2771_; uint8_t v___y_2772_; 
v___x_2769_ = lean_unsigned_to_nat(0u);
v___x_2770_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurryType_spec__0(v_argsPacker_2762_, v_types_2763_, v___x_2769_, v___x_2770_, v_a_2764_, v_a_2765_, v_a_2766_, v_a_2767_);
v___y_2771_ = _res.v0;
v___y_2772_ = _res.v1;
}
if (v___y_2772_ == 0)
{
return l_Lean_Meta_ArgsPacker_Mutual_uncurryType(v___y_2771_, v_a_2764_, v_a_2765_, v_a_2766_, v_a_2767_);
}
else
{
uint8_t v_tag_2775_; 
v_tag_2775_ = 1;
struct lean_results_1 _res = {v___y_2771_, v_tag_2775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryType___boxed(lean_object* v_argsPacker_2776_, lean_object* v_types_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_, lean_object* v_a_2781_, lean_object* v_a_2782_){
_start:
{
lean_object* v_res_2783_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryType(v_argsPacker_2776_, v_types_2777_, v_a_2778_, v_a_2779_, v_a_2780_, v_a_2781_);
v_res_2783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2783_, 0, _res.v0);
}
lean_dec(v_a_2781_);
lean_dec_ref(v_a_2780_);
lean_dec(v_a_2779_);
lean_dec_ref(v_a_2778_);
lean_dec_ref(v_types_2777_);
lean_dec_ref(v_argsPacker_2776_);
return v_res_2783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(lean_object* v_as_2784_, lean_object* v_bs_2785_, lean_object* v_i_2786_, lean_object* v_cs_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v___x_2793_; uint8_t v___x_2794_; 
v___x_2793_ = lean_array_get_size(v_as_2784_);
v___x_2794_ = lean_nat_dec_lt(v_i_2786_, v___x_2793_);
if (v___x_2794_ == 0)
{
uint8_t v_tag_2795_; 
lean_dec(v_i_2786_);
v_tag_2795_ = 0;
struct lean_results_1 _res = {v_cs_2787_, v_tag_2795_};
return _res;
}
else
{
lean_object* v___x_2796_; uint8_t v___x_2797_; 
v___x_2796_ = lean_array_get_size(v_bs_2785_);
v___x_2797_ = lean_nat_dec_lt(v_i_2786_, v___x_2796_);
if (v___x_2797_ == 0)
{
uint8_t v_tag_2798_; 
lean_dec(v_i_2786_);
v_tag_2798_ = 0;
struct lean_results_1 _res = {v_cs_2787_, v_tag_2798_};
return _res;
}
else
{
lean_object* v_a_2799_; lean_object* v_b_2800_; lean_object* v___y_2801_; uint8_t v___y_2802_; 
v_a_2799_ = lean_array_fget_borrowed(v_as_2784_, v_i_2786_);
v_b_2800_ = lean_array_fget_borrowed(v_bs_2785_, v_i_2786_);
lean_inc(v_b_2800_);
lean_inc(v_a_2799_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Unary_uncurry(v_a_2799_, v_b_2800_, v___y_2788_, v___y_2789_, v___y_2790_, v___y_2791_);
v___y_2801_ = _res.v0;
v___y_2802_ = _res.v1;
}
if (v___y_2802_ == 0)
{
lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v___x_2803_ = lean_unsigned_to_nat(1u);
v___x_2804_ = lean_nat_add(v_i_2786_, v___x_2803_);
lean_dec(v_i_2786_);
v___x_2805_ = lean_array_push(v_cs_2787_, v___y_2801_);
v_i_2786_ = v___x_2804_;
v_cs_2787_ = v___x_2805_;
goto _start;
}
else
{
uint8_t v_tag_2808_; 
lean_dec_ref(v_cs_2787_);
lean_dec(v_i_2786_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2801_, v_tag_2808_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0___boxed(lean_object* v_as_2809_, lean_object* v_bs_2810_, lean_object* v_i_2811_, lean_object* v_cs_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_res_2818_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(v_as_2809_, v_bs_2810_, v_i_2811_, v_cs_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_);
v_res_2818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2818_, 0, _res.v0);
}
lean_dec(v___y_2816_);
lean_dec_ref(v___y_2815_);
lean_dec(v___y_2814_);
lean_dec_ref(v___y_2813_);
lean_dec_ref(v_bs_2810_);
lean_dec_ref(v_as_2809_);
return v_res_2818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurry(lean_object* v_argsPacker_2819_, lean_object* v_es_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_){
_start:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v___y_2828_; uint8_t v___y_2829_; 
v___x_2826_ = lean_unsigned_to_nat(0u);
v___x_2827_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(v_argsPacker_2819_, v_es_2820_, v___x_2826_, v___x_2827_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_);
v___y_2828_ = _res.v0;
v___y_2829_ = _res.v1;
}
if (v___y_2829_ == 0)
{
return l_Lean_Meta_ArgsPacker_Mutual_uncurry(v___y_2828_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_);
}
else
{
uint8_t v_tag_2832_; 
v_tag_2832_ = 1;
struct lean_results_1 _res = {v___y_2828_, v_tag_2832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurry___boxed(lean_object* v_argsPacker_2833_, lean_object* v_es_2834_, lean_object* v_a_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_){
_start:
{
lean_object* v_res_2840_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurry(v_argsPacker_2833_, v_es_2834_, v_a_2835_, v_a_2836_, v_a_2837_, v_a_2838_);
v_res_2840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2840_, 0, _res.v0);
}
lean_dec(v_a_2838_);
lean_dec_ref(v_a_2837_);
lean_dec(v_a_2836_);
lean_dec_ref(v_a_2835_);
lean_dec_ref(v_es_2834_);
lean_dec_ref(v_argsPacker_2833_);
return v_res_2840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryWithType(lean_object* v_argsPacker_2841_, lean_object* v_resultType_2842_, lean_object* v_es_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_){
_start:
{
lean_object* v___x_2849_; lean_object* v___x_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; 
v___x_2849_ = lean_unsigned_to_nat(0u);
v___x_2850_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(v_argsPacker_2841_, v_es_2843_, v___x_2849_, v___x_2850_, v_a_2844_, v_a_2845_, v_a_2846_, v_a_2847_);
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
if (v___y_2852_ == 0)
{
return l_Lean_Meta_ArgsPacker_Mutual_uncurryWithType(v_resultType_2842_, v___y_2851_, v_a_2844_, v_a_2845_, v_a_2846_, v_a_2847_);
}
else
{
uint8_t v_tag_2855_; 
lean_dec_ref(v_resultType_2842_);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v___y_2851_, v_tag_2855_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryWithType___boxed(lean_object* v_argsPacker_2856_, lean_object* v_resultType_2857_, lean_object* v_es_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
lean_object* v_res_2864_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryWithType(v_argsPacker_2856_, v_resultType_2857_, v_es_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_);
v_res_2864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2864_, 0, _res.v0);
}
lean_dec(v_a_2862_);
lean_dec_ref(v_a_2861_);
lean_dec(v_a_2860_);
lean_dec_ref(v_a_2859_);
lean_dec_ref(v_es_2858_);
lean_dec_ref(v_argsPacker_2856_);
return v_res_2864_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryND(lean_object* v_argsPacker_2865_, lean_object* v_es_2866_, lean_object* v_a_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_){
_start:
{
lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___y_2874_; uint8_t v___y_2875_; 
v___x_2872_ = lean_unsigned_to_nat(0u);
v___x_2873_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_uncurry_spec__0(v_argsPacker_2865_, v_es_2866_, v___x_2872_, v___x_2873_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_);
v___y_2874_ = _res.v0;
v___y_2875_ = _res.v1;
}
if (v___y_2875_ == 0)
{
return l_Lean_Meta_ArgsPacker_Mutual_uncurryND(v___y_2874_, v_a_2867_, v_a_2868_, v_a_2869_, v_a_2870_);
}
else
{
uint8_t v_tag_2878_; 
v_tag_2878_ = 1;
struct lean_results_1 _res = {v___y_2874_, v_tag_2878_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_uncurryND___boxed(lean_object* v_argsPacker_2879_, lean_object* v_es_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_){
_start:
{
lean_object* v_res_2886_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryND(v_argsPacker_2879_, v_es_2880_, v_a_2881_, v_a_2882_, v_a_2883_, v_a_2884_);
v_res_2886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2886_, 0, _res.v0);
}
lean_dec(v_a_2884_);
lean_dec_ref(v_a_2883_);
lean_dec(v_a_2882_);
lean_dec_ref(v_a_2881_);
lean_dec_ref(v_es_2880_);
lean_dec_ref(v_argsPacker_2879_);
return v_res_2886_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0(lean_object* v_msg_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
lean_object* v___f_2893_; lean_object* v___x_891__overap_2894_; lean_object* v___x_2895_; 
v___f_2893_ = ((lean_object*)(l_panic___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__0___closed__0));
v___x_891__overap_2894_ = lean_panic_fn_borrowed(v___f_2893_, v_msg_2887_);
lean_inc(v___y_2891_);
lean_inc_ref(v___y_2890_);
lean_inc(v___y_2889_);
lean_inc_ref(v___y_2888_);
v___x_2895_ = lean_apply_5(v___x_891__overap_2894_, v___y_2888_, v___y_2889_, v___y_2890_, v___y_2891_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2895_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2895_);
lean_dec_ref(v___x_2895_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0___boxed(lean_object* v_msg_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v_res_2902_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0(v_msg_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
v_res_2902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2902_, 0, _res.v0);
}
lean_dec(v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2897_);
return v_res_2902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryProj___lam__0(lean_object* v_a_2903_, lean_object* v___x_2904_, lean_object* v_i_2905_, lean_object* v_e_2906_, lean_object* v_x_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
lean_object* v___x_2913_; lean_object* v___y_2914_; uint8_t v___y_2915_; 
v___x_2913_ = l_List_lengthTR___redArg(v_a_2903_);
lean_inc_ref(v_x_2907_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_pack(v___x_2913_, v___x_2904_, v_i_2905_, v_x_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2914_ = _res.v0;
v___y_2915_ = _res.v1;
}
lean_dec(v___x_2913_);
if (v___y_2915_ == 0)
{
lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; lean_object* v___x_2920_; uint8_t v___x_2921_; uint8_t v___x_2922_; uint8_t v___x_2923_; lean_object* v___y_2924_; uint8_t v___y_2925_; 
v___x_2916_ = lean_unsigned_to_nat(1u);
v___x_2917_ = lean_mk_empty_array_with_capacity(v___x_2916_);
lean_inc_ref(v___x_2917_);
v___x_2918_ = lean_array_push(v___x_2917_, v_x_2907_);
v___x_2919_ = lean_array_push(v___x_2917_, v___y_2914_);
v___x_2920_ = l_Lean_Expr_beta(v_e_2906_, v___x_2919_);
v___x_2921_ = 0;
v___x_2922_ = 1;
v___x_2923_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2918_, v___x_2920_, v___x_2921_, v___x_2922_, v___x_2921_, v___x_2922_, v___x_2923_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
lean_dec_ref(v___x_2918_);
struct lean_results_1 _res = {v___y_2924_, v___y_2925_};
return _res;
}
else
{
lean_dec_ref(v_x_2907_);
lean_dec_ref(v_e_2906_);
struct lean_results_1 _res = {v___y_2914_, v___y_2915_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryProj___lam__0___boxed(lean_object* v_a_2926_, lean_object* v___x_2927_, lean_object* v_i_2928_, lean_object* v_e_2929_, lean_object* v_x_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_){
_start:
{
lean_object* v_res_2936_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryProj___lam__0(v_a_2926_, v___x_2927_, v_i_2928_, v_e_2929_, v_x_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
v_res_2936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2936_, 0, _res.v0);
}
lean_dec(v___y_2934_);
lean_dec_ref(v___y_2933_);
lean_dec(v___y_2932_);
lean_dec_ref(v___y_2931_);
lean_dec(v_i_2928_);
lean_dec(v_a_2926_);
return v_res_2936_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_curryProj___closed__1(void){
_start:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; 
v___x_2938_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_curryProj___closed__0));
v___x_2939_ = l_Lean_stringToMessageData(v___x_2938_);
return v___x_2939_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_curryProj___closed__4(void){
_start:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; lean_object* v___x_2947_; 
v___x_2942_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_curryProj___closed__3));
v___x_2943_ = lean_unsigned_to_nat(4u);
v___x_2944_ = lean_unsigned_to_nat(555u);
v___x_2945_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_curryProj___closed__2));
v___x_2946_ = ((lean_object*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_pack_go___closed__0));
v___x_2947_ = l_mkPanicMessageWithDecl(v___x_2946_, v___x_2945_, v___x_2944_, v___x_2943_, v___x_2942_);
return v___x_2947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryProj(lean_object* v_argsPacker_2948_, lean_object* v_e_2949_, lean_object* v_i_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_){
_start:
{
lean_object* v___x_2956_; lean_object* v___x_2957_; lean_object* v_n_2958_; lean_object* v___x_2959_; 
v___x_2956_ = l_Lean_instInhabitedExpr;
v___x_2957_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0, &l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0_once, _init_l_Lean_Meta_ArgsPacker_onlyOneUnary___closed__0);
v_n_2958_ = lean_array_get_size(v_argsPacker_2948_);
lean_inc_ref(v_e_2949_);
v___x_2959_ = lean_infer_type(v_e_2949_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
if (lean_ptr_tag(v___x_2959_) == 0)
{
lean_object* v_a_2960_; lean_object* v___x_2961_; 
v_a_2960_ = lean_ctor_get(v___x_2959_, 0);
lean_inc(v_a_2960_);
lean_dec_ref_known(v___x_2959_, 1);
v___x_2961_ = lean_whnf(v_a_2960_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
if (lean_ptr_tag(v___x_2961_) == 0)
{
lean_object* v_a_2962_; lean_object* v___y_2964_; lean_object* v___y_2965_; lean_object* v___y_2966_; lean_object* v___y_2967_; lean_object* v___y_2968_; lean_object* v___y_2969_; lean_object* v___y_2978_; lean_object* v___y_2979_; lean_object* v___y_2980_; lean_object* v___y_2981_; uint8_t v___x_2993_; 
v_a_2962_ = lean_ctor_get(v___x_2961_, 0);
lean_inc(v_a_2962_);
lean_dec_ref_known(v___x_2961_, 1);
v___x_2993_ = l_Lean_Expr_isForall(v_a_2962_);
if (v___x_2993_ == 0)
{
lean_object* v___x_2994_; lean_object* v___y_2995_; uint8_t v___y_2996_; 
v___x_2994_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_curryProj___closed__4, &l_Lean_Meta_ArgsPacker_curryProj___closed__4_once, _init_l_Lean_Meta_ArgsPacker_curryProj___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_ArgsPacker_curryProj_spec__0(v___x_2994_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
lean_dec(v___y_2995_);
v___y_2978_ = v_a_2951_;
v___y_2979_ = v_a_2952_;
v___y_2980_ = v_a_2953_;
v___y_2981_ = v_a_2954_;
goto v___jp_2977_;
}
else
{
uint8_t v_tag_2997_; 
lean_dec(v_a_2962_);
lean_dec(v_i_2950_);
lean_dec_ref(v_e_2949_);
v_tag_2997_ = 1;
struct lean_results_1 _res = {v___y_2995_, v_tag_2997_};
return _res;
}
}
else
{
v___y_2978_ = v_a_2951_;
v___y_2979_ = v_a_2952_;
v___y_2980_ = v_a_2953_;
v___y_2981_ = v_a_2954_;
goto v___jp_2977_;
}
v___jp_2963_:
{
lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___y_2972_; uint8_t v___y_2973_; 
lean_inc(v_i_2950_);
v___x_2970_ = l_List_get_x21Internal___redArg(v___x_2956_, v___y_2965_, v_i_2950_);
lean_dec(v___y_2965_);
v___x_2971_ = l_Lean_Expr_bindingName_x21(v_a_2962_);
lean_dec(v_a_2962_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___x_2971_, v___x_2970_, v___y_2964_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
v___y_2972_ = _res.v0;
v___y_2973_ = _res.v1;
}
if (v___y_2973_ == 0)
{
lean_object* v___x_2974_; 
v___x_2974_ = lean_array_get_borrowed(v___x_2957_, v_argsPacker_2948_, v_i_2950_);
lean_dec(v_i_2950_);
lean_inc(v___x_2974_);
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curry(v___x_2974_, v___y_2972_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_);
}
else
{
lean_dec(v_i_2950_);
struct lean_results_1 _res = {v___y_2972_, v___y_2973_};
return _res;
}
}
v___jp_2977_:
{
lean_object* v___x_2982_; lean_object* v___y_2983_; uint8_t v___y_2984_; 
v___x_2982_ = l_Lean_Expr_bindingDomain_x21(v_a_2962_);
lean_inc_ref(v___x_2982_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Mutual_unpackType(v_n_2958_, v___x_2982_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_);
v___y_2983_ = _res.v0;
v___y_2984_ = _res.v1;
}
if (v___y_2984_ == 0)
{
lean_object* v___f_2985_; lean_object* v___x_2986_; uint8_t v___x_2987_; 
lean_inc(v_i_2950_);
lean_inc(v___y_2983_);
v___f_2985_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_curryProj___lam__0___boxed), 10, 4);
lean_closure_set(v___f_2985_, 0, v___y_2983_);
lean_closure_set(v___f_2985_, 1, v___x_2982_);
lean_closure_set(v___f_2985_, 2, v_i_2950_);
lean_closure_set(v___f_2985_, 3, v_e_2949_);
v___x_2986_ = l_List_lengthTR___redArg(v___y_2983_);
v___x_2987_ = lean_nat_dec_lt(v_i_2950_, v___x_2986_);
lean_dec(v___x_2986_);
if (v___x_2987_ == 0)
{
lean_object* v___x_2988_; lean_object* v___y_2989_; uint8_t v___y_2990_; uint8_t v_tag_2991_; 
lean_dec_ref(v___f_2985_);
lean_dec(v___y_2983_);
lean_dec(v_a_2962_);
lean_dec(v_i_2950_);
v___x_2988_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_curryProj___closed__1, &l_Lean_Meta_ArgsPacker_curryProj___closed__1_once, _init_l_Lean_Meta_ArgsPacker_curryProj___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_2988_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_);
v___y_2989_ = _res.v0;
v___y_2990_ = _res.v1;
}
v_tag_2991_ = 1;
struct lean_results_1 _res = {v___y_2989_, v_tag_2991_};
return _res;
}
else
{
v___y_2964_ = v___f_2985_;
v___y_2965_ = v___y_2983_;
v___y_2966_ = v___y_2978_;
v___y_2967_ = v___y_2979_;
v___y_2968_ = v___y_2980_;
v___y_2969_ = v___y_2981_;
goto v___jp_2963_;
}
}
else
{
uint8_t v_tag_2992_; 
lean_dec_ref(v___x_2982_);
lean_dec(v_a_2962_);
lean_dec(v_i_2950_);
lean_dec_ref(v_e_2949_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2983_, v_tag_2992_};
return _res;
}
}
}
else
{
lean_dec(v_i_2950_);
lean_dec_ref(v_e_2949_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2961_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2961_);
lean_dec_ref(v___x_2961_);
return _res;
}
}
else
{
lean_dec(v_i_2950_);
lean_dec_ref(v_e_2949_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2959_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2959_);
lean_dec_ref(v___x_2959_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryProj___boxed(lean_object* v_argsPacker_2998_, lean_object* v_e_2999_, lean_object* v_i_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_){
_start:
{
lean_object* v_res_3006_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryProj(v_argsPacker_2998_, v_e_2999_, v_i_3000_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_);
v_res_3006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3006_, 0, _res.v0);
}
lean_dec(v_a_3004_);
lean_dec_ref(v_a_3003_);
lean_dec(v_a_3002_);
lean_dec_ref(v_a_3001_);
lean_dec_ref(v_argsPacker_2998_);
return v_res_3006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0(lean_object* v_as_3007_, lean_object* v_bs_3008_, lean_object* v_i_3009_, lean_object* v_cs_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_){
_start:
{
lean_object* v___x_3016_; uint8_t v___x_3017_; 
v___x_3016_ = lean_array_get_size(v_as_3007_);
v___x_3017_ = lean_nat_dec_lt(v_i_3009_, v___x_3016_);
if (v___x_3017_ == 0)
{
uint8_t v_tag_3018_; 
lean_dec(v_i_3009_);
v_tag_3018_ = 0;
struct lean_results_1 _res = {v_cs_3010_, v_tag_3018_};
return _res;
}
else
{
lean_object* v___x_3019_; uint8_t v___x_3020_; 
v___x_3019_ = lean_array_get_size(v_bs_3008_);
v___x_3020_ = lean_nat_dec_lt(v_i_3009_, v___x_3019_);
if (v___x_3020_ == 0)
{
uint8_t v_tag_3021_; 
lean_dec(v_i_3009_);
v_tag_3021_ = 0;
struct lean_results_1 _res = {v_cs_3010_, v_tag_3021_};
return _res;
}
else
{
lean_object* v_a_3022_; lean_object* v_b_3023_; lean_object* v___y_3024_; uint8_t v___y_3025_; 
v_a_3022_ = lean_array_fget_borrowed(v_as_3007_, v_i_3009_);
v_b_3023_ = lean_array_fget_borrowed(v_bs_3008_, v_i_3009_);
lean_inc(v_b_3023_);
lean_inc(v_a_3022_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_curryType(v_a_3022_, v_b_3023_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
v___y_3024_ = _res.v0;
v___y_3025_ = _res.v1;
}
if (v___y_3025_ == 0)
{
lean_object* v___x_3026_; lean_object* v___x_3027_; lean_object* v___x_3028_; 
v___x_3026_ = lean_unsigned_to_nat(1u);
v___x_3027_ = lean_nat_add(v_i_3009_, v___x_3026_);
lean_dec(v_i_3009_);
v___x_3028_ = lean_array_push(v_cs_3010_, v___y_3024_);
v_i_3009_ = v___x_3027_;
v_cs_3010_ = v___x_3028_;
goto _start;
}
else
{
uint8_t v_tag_3031_; 
lean_dec_ref(v_cs_3010_);
lean_dec(v_i_3009_);
v_tag_3031_ = 1;
struct lean_results_1 _res = {v___y_3024_, v_tag_3031_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0___boxed(lean_object* v_as_3032_, lean_object* v_bs_3033_, lean_object* v_i_3034_, lean_object* v_cs_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
lean_object* v_res_3041_; 
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0(v_as_3032_, v_bs_3033_, v_i_3034_, v_cs_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_);
v_res_3041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3041_, 0, _res.v0);
}
lean_dec(v___y_3039_);
lean_dec_ref(v___y_3038_);
lean_dec(v___y_3037_);
lean_dec_ref(v___y_3036_);
lean_dec_ref(v_bs_3033_);
lean_dec_ref(v_as_3032_);
return v_res_3041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryType(lean_object* v_argsPacker_3042_, lean_object* v_t_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_){
_start:
{
lean_object* v___x_3049_; lean_object* v___y_3050_; uint8_t v___y_3051_; 
v___x_3049_ = lean_array_get_size(v_argsPacker_3042_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_Mutual_curryType(v___x_3049_, v_t_3043_, v_a_3044_, v_a_3045_, v_a_3046_, v_a_3047_);
v___y_3050_ = _res.v0;
v___y_3051_ = _res.v1;
}
if (v___y_3051_ == 0)
{
lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___y_3054_; uint8_t v___y_3055_; 
v___x_3052_ = lean_unsigned_to_nat(0u);
v___x_3053_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_Array_zipWithMAux___at___00Lean_Meta_ArgsPacker_curryType_spec__0(v_argsPacker_3042_, v___y_3050_, v___x_3052_, v___x_3053_, v_a_3044_, v_a_3045_, v_a_3046_, v_a_3047_);
v___y_3054_ = _res.v0;
v___y_3055_ = _res.v1;
}
lean_dec(v___y_3050_);
struct lean_results_1 _res = {v___y_3054_, v___y_3055_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3050_, v___y_3051_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryType___boxed(lean_object* v_argsPacker_3056_, lean_object* v_t_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_){
_start:
{
lean_object* v_res_3063_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryType(v_argsPacker_3056_, v_t_3057_, v_a_3058_, v_a_3059_, v_a_3060_, v_a_3061_);
v_res_3063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3063_, 0, _res.v0);
}
lean_dec(v_a_3061_);
lean_dec_ref(v_a_3060_);
lean_dec(v_a_3059_);
lean_dec_ref(v_a_3058_);
lean_dec_ref(v_argsPacker_3056_);
return v_res_3063_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg(lean_object* v_upperBound_3064_, lean_object* v_argsPacker_3065_, lean_object* v_e_3066_, lean_object* v_a_3067_, lean_object* v_b_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_){
_start:
{
uint8_t v___x_3074_; 
v___x_3074_ = lean_nat_dec_lt(v_a_3067_, v_upperBound_3064_);
if (v___x_3074_ == 0)
{
uint8_t v_tag_3075_; 
lean_dec(v_a_3067_);
lean_dec_ref(v_e_3066_);
v_tag_3075_ = 0;
struct lean_results_1 _res = {v_b_3068_, v_tag_3075_};
return _res;
}
else
{
lean_object* v___y_3076_; uint8_t v___y_3077_; 
lean_inc(v_a_3067_);
lean_inc_ref(v_e_3066_);
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryProj(v_argsPacker_3065_, v_e_3066_, v_a_3067_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_);
v___y_3076_ = _res.v0;
v___y_3077_ = _res.v1;
}
if (v___y_3077_ == 0)
{
lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3078_ = lean_array_push(v_b_3068_, v___y_3076_);
v___x_3079_ = lean_unsigned_to_nat(1u);
v___x_3080_ = lean_nat_add(v_a_3067_, v___x_3079_);
lean_dec(v_a_3067_);
v_a_3067_ = v___x_3080_;
v_b_3068_ = v___x_3078_;
goto _start;
}
else
{
uint8_t v_tag_3083_; 
lean_dec_ref(v_b_3068_);
lean_dec(v_a_3067_);
lean_dec_ref(v_e_3066_);
v_tag_3083_ = 1;
struct lean_results_1 _res = {v___y_3076_, v_tag_3083_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg___boxed(lean_object* v_upperBound_3084_, lean_object* v_argsPacker_3085_, lean_object* v_e_3086_, lean_object* v_a_3087_, lean_object* v_b_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_){
_start:
{
lean_object* v_res_3094_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg(v_upperBound_3084_, v_argsPacker_3085_, v_e_3086_, v_a_3087_, v_b_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_);
v_res_3094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3094_, 0, _res.v0);
}
lean_dec(v___y_3092_);
lean_dec_ref(v___y_3091_);
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
lean_dec_ref(v_argsPacker_3085_);
lean_dec(v_upperBound_3084_);
return v_res_3094_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_curry___closed__0(void){
_start:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; 
v___x_3095_ = lean_unsigned_to_nat(0u);
v___x_3096_ = l_Lean_Level_ofNat(v___x_3095_);
return v___x_3096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curry(lean_object* v_argsPacker_3097_, lean_object* v_e_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v_es_3106_; lean_object* v___y_3107_; uint8_t v___y_3108_; 
v___x_3104_ = lean_array_get_size(v_argsPacker_3097_);
v___x_3105_ = lean_unsigned_to_nat(0u);
v_es_3106_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg(v___x_3104_, v_argsPacker_3097_, v_e_3098_, v___x_3105_, v_es_3106_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_);
v___y_3107_ = _res.v0;
v___y_3108_ = _res.v1;
}
if (v___y_3108_ == 0)
{
lean_object* v___x_3109_; 
v___x_3109_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_curry___closed__0, &l_Lean_Meta_ArgsPacker_curry___closed__0_once, _init_l_Lean_Meta_ArgsPacker_curry___closed__0);
return l_Lean_Meta_PProdN_mk(v___x_3109_, v___y_3107_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_);
}
else
{
uint8_t v_tag_3112_; 
v_tag_3112_ = 1;
struct lean_results_1 _res = {v___y_3107_, v_tag_3112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curry___boxed(lean_object* v_argsPacker_3113_, lean_object* v_e_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_){
_start:
{
lean_object* v_res_3120_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curry(v_argsPacker_3113_, v_e_3114_, v_a_3115_, v_a_3116_, v_a_3117_, v_a_3118_);
v_res_3120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3120_, 0, _res.v0);
}
lean_dec(v_a_3118_);
lean_dec_ref(v_a_3117_);
lean_dec(v_a_3116_);
lean_dec_ref(v_a_3115_);
lean_dec_ref(v_argsPacker_3113_);
return v_res_3120_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0(lean_object* v_upperBound_3121_, lean_object* v_argsPacker_3122_, lean_object* v_e_3123_, lean_object* v_inst_3124_, lean_object* v_R_3125_, lean_object* v_a_3126_, lean_object* v_b_3127_, lean_object* v_c_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___redArg(v_upperBound_3121_, v_argsPacker_3122_, v_e_3123_, v_a_3126_, v_b_3127_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0___boxed(lean_object* v_upperBound_3136_, lean_object* v_argsPacker_3137_, lean_object* v_e_3138_, lean_object* v_inst_3139_, lean_object* v_R_3140_, lean_object* v_a_3141_, lean_object* v_b_3142_, lean_object* v_c_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_){
_start:
{
lean_object* v_res_3149_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_ArgsPacker_curry_spec__0(v_upperBound_3136_, v_argsPacker_3137_, v_e_3138_, v_inst_3139_, v_R_3140_, v_a_3141_, v_b_3142_, v_c_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_);
v_res_3149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3149_, 0, _res.v0);
}
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec(v___y_3145_);
lean_dec_ref(v___y_3144_);
lean_dec_ref(v_argsPacker_3137_);
lean_dec(v_upperBound_3136_);
return v_res_3149_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0___boxed(lean_object* v_a_3150_, lean_object* v_argsPacker_3151_, lean_object* v_name_3152_, lean_object* v_k_3153_, lean_object* v_tail_3154_, lean_object* v_x_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_){
_start:
{
lean_object* v_res_3161_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0(v_a_3150_, v_argsPacker_3151_, v_name_3152_, v_k_3153_, v_tail_3154_, v_x_3155_, v___y_3156_, v___y_3157_, v___y_3158_, v___y_3159_);
v_res_3161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3161_, 0, _res.v0);
}
lean_dec(v___y_3159_);
lean_dec_ref(v___y_3158_);
lean_dec(v___y_3157_);
lean_dec_ref(v___y_3156_);
return v_res_3161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(lean_object* v_argsPacker_3162_, lean_object* v_name_3163_, lean_object* v_k_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
if (!lean_is_scalar(v_a_3165_))
{
lean_object* v_head_3173_; lean_object* v_tail_3174_; lean_object* v___f_3175_; lean_object* v___x_3176_; lean_object* v___x_3177_; uint8_t v___x_3178_; 
v_head_3173_ = lean_ctor_get(v_a_3165_, 0);
lean_inc(v_head_3173_);
v_tail_3174_ = lean_ctor_get(v_a_3165_, 1);
lean_inc(v_tail_3174_);
lean_dec_ref_known(v_a_3165_, 2);
lean_inc(v_name_3163_);
lean_inc_ref(v_argsPacker_3162_);
lean_inc_ref(v_a_3166_);
v___f_3175_ = lean_alloc_closure((void*)(l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_3175_, 0, v_a_3166_);
lean_closure_set(v___f_3175_, 1, v_argsPacker_3162_);
lean_closure_set(v___f_3175_, 2, v_name_3163_);
lean_closure_set(v___f_3175_, 3, v_k_3164_);
lean_closure_set(v___f_3175_, 4, v_tail_3174_);
v___x_3176_ = lean_array_get_size(v_argsPacker_3162_);
lean_dec_ref(v_argsPacker_3162_);
v___x_3177_ = lean_unsigned_to_nat(1u);
v___x_3178_ = lean_nat_dec_eq(v___x_3176_, v___x_3177_);
if (v___x_3178_ == 0)
{
uint8_t v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3181_; lean_object* v___x_3182_; lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; 
v___x_3179_ = 1;
v___x_3180_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3163_, v___x_3179_);
v___x_3181_ = lean_array_get_size(v_a_3166_);
lean_dec_ref(v_a_3166_);
v___x_3182_ = lean_nat_add(v___x_3181_, v___x_3177_);
v___x_3183_ = l_Nat_reprFast(v___x_3182_);
lean_dec(v___x_3182_);
v___x_3184_ = lean_string_append(v___x_3180_, v___x_3183_);
lean_dec_ref(v___x_3183_);
v___x_3185_ = lean_box(0);
v___x_3186_ = l_Lean_Name_str___override(v___x_3185_, v___x_3184_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v___x_3186_, v_head_3173_, v___f_3175_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
}
else
{
lean_dec_ref(v_a_3166_);
return l_Lean_Meta_withLocalDeclD___at___00Lean_Meta_ArgsPacker_Unary_uncurryType_spec__1___redArg(v_name_3163_, v_head_3173_, v___f_3175_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
}
}
else
{
lean_object* v___x_3172_; 
lean_dec(v_name_3163_);
lean_dec_ref(v_argsPacker_3162_);
lean_inc(v_a_3170_);
lean_inc_ref(v_a_3169_);
lean_inc(v_a_3168_);
lean_inc_ref(v_a_3167_);
v___x_3172_ = lean_apply_6(v_k_3164_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3172_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3172_);
lean_dec_ref(v___x_3172_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___lam__0(lean_object* v_a_3191_, lean_object* v_argsPacker_3192_, lean_object* v_name_3193_, lean_object* v_k_3194_, lean_object* v_tail_3195_, lean_object* v_x_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_){
_start:
{
lean_object* v___x_3202_; 
v___x_3202_ = lean_array_push(v_a_3191_, v_x_3196_);
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(v_argsPacker_3192_, v_name_3193_, v_k_3194_, v_tail_3195_, v___x_3202_, v___y_3197_, v___y_3198_, v___y_3199_, v___y_3200_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg___boxed(lean_object* v_argsPacker_3205_, lean_object* v_name_3206_, lean_object* v_k_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_res_3215_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(v_argsPacker_3205_, v_name_3206_, v_k_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_);
v_res_3215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3215_, 0, _res.v0);
}
lean_dec(v_a_3213_);
lean_dec_ref(v_a_3212_);
lean_dec(v_a_3211_);
lean_dec_ref(v_a_3210_);
return v_res_3215_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go(lean_object* v_00_u03b1_3216_, lean_object* v_argsPacker_3217_, lean_object* v_name_3218_, lean_object* v_k_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_){
_start:
{
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(v_argsPacker_3217_, v_name_3218_, v_k_3219_, v_a_3220_, v_a_3221_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___boxed(lean_object* v_00_u03b1_3229_, lean_object* v_argsPacker_3230_, lean_object* v_name_3231_, lean_object* v_k_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_, lean_object* v_a_3238_, lean_object* v_a_3239_){
_start:
{
lean_object* v_res_3240_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go(v_00_u03b1_3229_, v_argsPacker_3230_, v_name_3231_, v_k_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_, v_a_3237_, v_a_3238_);
v_res_3240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3240_, 0, _res.v0);
}
lean_dec(v_a_3238_);
lean_dec_ref(v_a_3237_);
lean_dec(v_a_3236_);
lean_dec_ref(v_a_3235_);
return v_res_3240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg(lean_object* v_argsPacker_3241_, lean_object* v_name_3242_, lean_object* v_type_3243_, lean_object* v_k_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_){
_start:
{
lean_object* v___y_3250_; uint8_t v___y_3251_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryType(v_argsPacker_3241_, v_type_3243_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3252_ = lean_array_to_list(v___y_3250_);
v___x_3253_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_Unary_unpack___closed__0));
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl_go___redArg(v_argsPacker_3241_, v_name_3242_, v_k_3244_, v___x_3252_, v___x_3253_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
}
else
{
uint8_t v_tag_3256_; 
lean_dec_ref(v_k_3244_);
lean_dec(v_name_3242_);
lean_dec_ref(v_argsPacker_3241_);
v_tag_3256_ = 1;
struct lean_results_1 _res = {v___y_3250_, v_tag_3256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg___boxed(lean_object* v_argsPacker_3257_, lean_object* v_name_3258_, lean_object* v_type_3259_, lean_object* v_k_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_){
_start:
{
lean_object* v_res_3266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg(v_argsPacker_3257_, v_name_3258_, v_type_3259_, v_k_3260_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_3264_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v_a_3264_);
lean_dec_ref(v_a_3263_);
lean_dec(v_a_3262_);
lean_dec_ref(v_a_3261_);
return v_res_3266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl(lean_object* v_00_u03b1_3267_, lean_object* v_argsPacker_3268_, lean_object* v_name_3269_, lean_object* v_type_3270_, lean_object* v_k_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_){
_start:
{
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg(v_argsPacker_3268_, v_name_3269_, v_type_3270_, v_k_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v_a_3275_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___boxed(lean_object* v_00_u03b1_3279_, lean_object* v_argsPacker_3280_, lean_object* v_name_3281_, lean_object* v_type_3282_, lean_object* v_k_3283_, lean_object* v_a_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, lean_object* v_a_3288_){
_start:
{
lean_object* v_res_3289_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl(v_00_u03b1_3279_, v_argsPacker_3280_, v_name_3281_, v_type_3282_, v_k_3283_, v_a_3284_, v_a_3285_, v_a_3286_, v_a_3287_);
v_res_3289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3289_, 0, _res.v0);
}
lean_dec(v_a_3287_);
lean_dec_ref(v_a_3286_);
lean_dec(v_a_3285_);
lean_dec_ref(v_a_3284_);
return v_res_3289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0(lean_object* v_argsPacker_3290_, lean_object* v_packedMotiveType_3291_, lean_object* v_type_3292_, lean_object* v_value_3293_, lean_object* v_k_3294_, lean_object* v_motives_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_){
_start:
{
lean_object* v___y_3301_; uint8_t v___y_3302_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryWithType(v_argsPacker_3290_, v_packedMotiveType_3291_, v_motives_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v___y_3301_ = _res.v0;
v___y_3302_ = _res.v1;
}
if (v___y_3302_ == 0)
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___y_3306_; uint8_t v___y_3307_; 
v___x_3303_ = lean_unsigned_to_nat(1u);
v___x_3304_ = lean_mk_empty_array_with_capacity(v___x_3303_);
lean_inc(v___y_3301_);
v___x_3305_ = lean_array_push(v___x_3304_, v___y_3301_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateForall(v_type_3292_, v___x_3305_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
lean_dec_ref(v___x_3305_);
if (v___y_3307_ == 0)
{
lean_object* v___x_3308_; lean_object* v___x_3309_; 
v___x_3308_ = l_Lean_Expr_app___override(v_value_3293_, v___y_3301_);
lean_inc(v___y_3299_);
lean_inc_ref(v___y_3298_);
lean_inc(v___y_3297_);
lean_inc_ref(v___y_3296_);
v___x_3309_ = lean_apply_8(v_k_3294_, v_motives_3295_, v___x_3308_, v___y_3306_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3309_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3309_);
lean_dec_ref(v___x_3309_);
return _res;
}
else
{
uint8_t v_tag_3310_; 
lean_dec(v___y_3301_);
lean_dec_ref(v_motives_3295_);
lean_dec_ref(v_k_3294_);
lean_dec_ref(v_value_3293_);
v_tag_3310_ = 1;
struct lean_results_1 _res = {v___y_3306_, v_tag_3310_};
return _res;
}
}
else
{
uint8_t v_tag_3311_; 
lean_dec_ref(v_motives_3295_);
lean_dec_ref(v_k_3294_);
lean_dec_ref(v_value_3293_);
lean_dec_ref(v_type_3292_);
v_tag_3311_ = 1;
struct lean_results_1 _res = {v___y_3301_, v_tag_3311_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0___boxed(lean_object* v_argsPacker_3312_, lean_object* v_packedMotiveType_3313_, lean_object* v_type_3314_, lean_object* v_value_3315_, lean_object* v_k_3316_, lean_object* v_motives_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_){
_start:
{
lean_object* v_res_3323_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0(v_argsPacker_3312_, v_packedMotiveType_3313_, v_type_3314_, v_value_3315_, v_k_3316_, v_motives_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_);
v_res_3323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3323_, 0, _res.v0);
}
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v_argsPacker_3312_);
return v_res_3323_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1(void){
_start:
{
lean_object* v___x_3325_; lean_object* v___x_3326_; 
v___x_3325_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__0));
v___x_3326_ = l_Lean_stringToMessageData(v___x_3325_);
return v___x_3326_;
}
}
static lean_object* _init_l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3(void){
_start:
{
lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3328_ = ((lean_object*)(l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__2));
v___x_3329_ = l_Lean_stringToMessageData(v___x_3328_);
return v___x_3329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam___redArg(lean_object* v_argsPacker_3330_, lean_object* v_value_3331_, lean_object* v_type_3332_, lean_object* v_k_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_){
_start:
{
lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; uint8_t v___x_3363_; 
v___x_3363_ = l_Lean_Expr_isForall(v_type_3332_);
if (v___x_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___y_3367_; uint8_t v___y_3368_; uint8_t v_tag_3369_; 
lean_dec_ref(v_k_3333_);
lean_dec_ref(v_value_3331_);
lean_dec_ref(v_argsPacker_3330_);
v___x_3364_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3, &l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3_once, _init_l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__3);
v___x_3365_ = l_Lean_MessageData_ofExpr(v_type_3332_);
v___x_3366_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3366_, 0, v___x_3364_);
lean_ctor_set(v___x_3366_, 1, v___x_3365_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_3366_, v_a_3334_, v_a_3335_, v_a_3336_, v_a_3337_);
v___y_3367_ = _res.v0;
v___y_3368_ = _res.v1;
}
v_tag_3369_ = 1;
struct lean_results_1 _res = {v___y_3367_, v_tag_3369_};
return _res;
}
else
{
v___y_3350_ = v_a_3334_;
v___y_3351_ = v_a_3335_;
v___y_3352_ = v_a_3336_;
v___y_3353_ = v_a_3337_;
goto v___jp_3349_;
}
v___jp_3339_:
{
lean_object* v___x_3346_; 
v___x_3346_ = l_Lean_Expr_bindingName_x21(v_type_3332_);
lean_dec_ref(v_type_3332_);
return l___private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_withCurriedDecl___redArg(v_argsPacker_3330_, v___x_3346_, v___y_3341_, v___y_3340_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
}
v___jp_3349_:
{
lean_object* v_packedMotiveType_3354_; lean_object* v___f_3355_; uint8_t v___x_3356_; 
v_packedMotiveType_3354_ = l_Lean_Expr_bindingDomain_x21(v_type_3332_);
lean_inc_ref(v_type_3332_);
lean_inc_ref(v_packedMotiveType_3354_);
lean_inc_ref(v_argsPacker_3330_);
v___f_3355_ = lean_alloc_closure((void*)(l_Lean_Meta_ArgsPacker_curryParam___redArg___lam__0___boxed), 11, 5);
lean_closure_set(v___f_3355_, 0, v_argsPacker_3330_);
lean_closure_set(v___f_3355_, 1, v_packedMotiveType_3354_);
lean_closure_set(v___f_3355_, 2, v_type_3332_);
lean_closure_set(v___f_3355_, 3, v_value_3331_);
lean_closure_set(v___f_3355_, 4, v_k_3333_);
v___x_3356_ = l_Lean_Expr_isForall(v_packedMotiveType_3354_);
if (v___x_3356_ == 0)
{
lean_object* v___x_3357_; lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___y_3360_; uint8_t v___y_3361_; uint8_t v_tag_3362_; 
lean_dec_ref(v___f_3355_);
lean_dec_ref(v_type_3332_);
lean_dec_ref(v_argsPacker_3330_);
v___x_3357_ = lean_obj_once(&l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1, &l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1_once, _init_l_Lean_Meta_ArgsPacker_curryParam___redArg___closed__1);
v___x_3358_ = l_Lean_indentExpr(v_packedMotiveType_3354_);
v___x_3359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3359_, 0, v___x_3357_);
lean_ctor_set(v___x_3359_, 1, v___x_3358_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_ArgsPacker_0__Lean_Meta_ArgsPacker_Unary_casesOn_spec__0___redArg(v___x_3359_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_);
v___y_3360_ = _res.v0;
v___y_3361_ = _res.v1;
}
v_tag_3362_ = 1;
struct lean_results_1 _res = {v___y_3360_, v_tag_3362_};
return _res;
}
else
{
v___y_3340_ = v___f_3355_;
v___y_3341_ = v_packedMotiveType_3354_;
v___y_3342_ = v___y_3350_;
v___y_3343_ = v___y_3351_;
v___y_3344_ = v___y_3352_;
v___y_3345_ = v___y_3353_;
goto v___jp_3339_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___redArg___boxed(lean_object* v_argsPacker_3370_, lean_object* v_value_3371_, lean_object* v_type_3372_, lean_object* v_k_3373_, lean_object* v_a_3374_, lean_object* v_a_3375_, lean_object* v_a_3376_, lean_object* v_a_3377_, lean_object* v_a_3378_){
_start:
{
lean_object* v_res_3379_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryParam___redArg(v_argsPacker_3370_, v_value_3371_, v_type_3372_, v_k_3373_, v_a_3374_, v_a_3375_, v_a_3376_, v_a_3377_);
v_res_3379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3379_, 0, _res.v0);
}
lean_dec(v_a_3377_);
lean_dec_ref(v_a_3376_);
lean_dec(v_a_3375_);
lean_dec_ref(v_a_3374_);
return v_res_3379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ArgsPacker_curryParam(lean_object* v_00_u03b1_3380_, lean_object* v_argsPacker_3381_, lean_object* v_value_3382_, lean_object* v_type_3383_, lean_object* v_k_3384_, lean_object* v_a_3385_, lean_object* v_a_3386_, lean_object* v_a_3387_, lean_object* v_a_3388_){
_start:
{
return l_Lean_Meta_ArgsPacker_curryParam___redArg(v_argsPacker_3381_, v_value_3382_, v_type_3383_, v_k_3384_, v_a_3385_, v_a_3386_, v_a_3387_, v_a_3388_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ArgsPacker_curryParam___boxed(lean_object* v_00_u03b1_3392_, lean_object* v_argsPacker_3393_, lean_object* v_value_3394_, lean_object* v_type_3395_, lean_object* v_k_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_){
_start:
{
lean_object* v_res_3402_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_curryParam(v_00_u03b1_3392_, v_argsPacker_3393_, v_value_3394_, v_type_3395_, v_k_3396_, v_a_3397_, v_a_3398_, v_a_3399_, v_a_3400_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v_a_3400_);
lean_dec_ref(v_a_3399_);
lean_dec(v_a_3398_);
lean_dec_ref(v_a_3397_);
return v_res_3402_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ArgsPacker_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ArgsPacker(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ArgsPacker_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ArgsPacker(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_PProdN(uint8_t builtin);
lean_object* initialize_Lean_Meta_ArgsPacker_Basic(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ArgsPacker(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_PProdN(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ArgsPacker_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ArgsPacker(builtin);
}
#ifdef __cplusplus
}
#endif
