// Lean compiler output
// Module: Lean.Meta.CtorIdxHInj
// Imports: public import Lean.Meta.Basic import Lean.Meta.Tactic.Refl import Lean.Meta.Constructions.CtorIdx import Lean.Meta.Tactic.Subst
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_isCtorIdxCore_x3f(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_after(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withPrimedNamesImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_heqToEq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerReservedNameAction(lean_object*);
struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hinj"};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0 = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "_eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "x'"};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 12, 207, 74, 240, 119, 195, 119)}};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__1 = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static const lean_array_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorIdxHInjTheoremNameFor(lean_object* v_indName_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = l_Lean_mkCtorIdxName(v_indName_3_);
v___x_5_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0));
v___x_6_ = l_Lean_Name_str___override(v___x_4_, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl(lean_object* v_mvarId_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
lean_object* v___y_13_; uint8_t v___y_14_; 
lean_inc(v_mvarId_7_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
if (v___y_14_ == 0)
{
uint8_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = l_Lean_Expr_isForall(v___y_13_);
lean_dec(v___y_13_);
v___x_16_ = 1;
if (v___x_15_ == 0)
{
return l_Lean_MVarId_refl(v_mvarId_7_, v___x_16_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
}
else
{
uint8_t v___x_19_; lean_object* v___y_20_; uint8_t v___y_21_; 
v___x_19_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_mvarId_7_, v___x_19_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
lean_object* v_fst_22_; lean_object* v_snd_23_; lean_object* v___y_24_; uint8_t v___y_25_; 
v_fst_22_ = lean_ctor_get(v___y_20_, 0);
lean_inc(v_fst_22_);
v_snd_23_ = lean_ctor_get(v___y_20_, 1);
lean_inc(v_snd_23_);
lean_dec(v___y_20_);
{
struct lean_results_1 _res = l_Lean_Meta_heqToEq(v_snd_23_, v_fst_22_, v___x_16_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
v___y_24_ = _res.v0;
v___y_25_ = _res.v1;
}
if (v___y_25_ == 0)
{
lean_object* v_fst_26_; lean_object* v_snd_27_; lean_object* v___x_28_; lean_object* v___y_29_; uint8_t v___y_30_; 
v_fst_26_ = lean_ctor_get(v___y_24_, 0);
lean_inc(v_fst_26_);
v_snd_27_ = lean_ctor_get(v___y_24_, 1);
lean_inc(v_snd_27_);
lean_dec(v___y_24_);
v___x_28_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_substEq(v_snd_27_, v_fst_26_, v___x_28_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
v___y_29_ = _res.v0;
v___y_30_ = _res.v1;
}
if (v___y_30_ == 0)
{
lean_object* v_snd_31_; 
v_snd_31_ = lean_ctor_get(v___y_29_, 1);
lean_inc(v_snd_31_);
lean_dec(v___y_29_);
v_mvarId_7_ = v_snd_31_;
goto _start;
}
else
{
uint8_t v_tag_34_; 
v_tag_34_ = 1;
struct lean_results_1 _res = {v___y_29_, v_tag_34_};
return _res;
}
}
else
{
uint8_t v_tag_35_; 
v_tag_35_ = 1;
struct lean_results_1 _res = {v___y_24_, v_tag_35_};
return _res;
}
}
else
{
uint8_t v_tag_36_; 
v_tag_36_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_36_};
return _res;
}
}
}
else
{
uint8_t v_tag_37_; 
lean_dec(v_mvarId_7_);
v_tag_37_ = 1;
struct lean_results_1 _res = {v___y_13_, v_tag_37_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl___boxed(lean_object* v_mvarId_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_){
_start:
{
lean_object* v_res_44_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl(v_mvarId_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg(lean_object* v_xs_45_, lean_object* v_k_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withPrimedNamesImp(lean_box(0), v_xs_45_, v_k_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
uint8_t v_tag_54_; 
v_tag_54_ = 0;
struct lean_results_1 _res = {v___y_52_, v_tag_54_};
return _res;
}
else
{
uint8_t v_tag_55_; 
v_tag_55_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_55_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg___boxed(lean_object* v_xs_56_, lean_object* v_k_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg(v_xs_56_, v_k_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3(lean_object* v_00_u03b1_64_, lean_object* v_xs_65_, lean_object* v_k_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
return l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___redArg(v_xs_65_, v_k_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___boxed(lean_object* v_00_u03b1_74_, lean_object* v_xs_75_, lean_object* v_k_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v_res_82_; 
{
struct lean_results_1 _res = l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3(v_00_u03b1_74_, v_xs_75_, v_k_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_);
v_res_82_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_82_, 0, _res.v0);
}
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
return v_res_82_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0(lean_object* v_k_83_, lean_object* v_b_84_, lean_object* v_c_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v___x_91_; 
lean_inc(v___y_89_);
lean_inc_ref(v___y_88_);
lean_inc(v___y_87_);
lean_inc_ref(v___y_86_);
v___x_91_ = lean_apply_7(v_k_83_, v_b_84_, v_c_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_91_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_91_);
lean_dec_ref(v___x_91_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0___boxed(lean_object* v_k_92_, lean_object* v_b_93_, lean_object* v_c_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0(v_k_92_, v_b_93_, v_c_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
return v_res_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(lean_object* v_type_101_, lean_object* v_maxFVars_x3f_102_, lean_object* v_k_103_, uint8_t v_cleanupAnnotations_104_, uint8_t v_whnfType_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v___f_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___f_111_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_111_, 0, v_k_103_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_101_, v_maxFVars_x3f_102_, v___f_111_, v_cleanupAnnotations_104_, v_whnfType_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
uint8_t v_tag_114_; 
v_tag_114_ = 0;
struct lean_results_1 _res = {v___y_112_, v_tag_114_};
return _res;
}
else
{
uint8_t v_tag_115_; 
v_tag_115_ = 1;
struct lean_results_1 _res = {v___y_112_, v_tag_115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg___boxed(lean_object* v_type_116_, lean_object* v_maxFVars_x3f_117_, lean_object* v_k_118_, lean_object* v_cleanupAnnotations_119_, lean_object* v_whnfType_120_, lean_object* v___y_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_126_; uint8_t v_whnfType_boxed_127_; lean_object* v_res_128_; 
v_cleanupAnnotations_boxed_126_ = lean_unbox(v_cleanupAnnotations_119_);
v_whnfType_boxed_127_ = lean_unbox(v_whnfType_120_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(v_type_116_, v_maxFVars_x3f_117_, v_k_118_, v_cleanupAnnotations_boxed_126_, v_whnfType_boxed_127_, v___y_121_, v___y_122_, v___y_123_, v___y_124_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v___y_122_);
lean_dec_ref(v___y_121_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5(lean_object* v_00_u03b1_129_, lean_object* v_type_130_, lean_object* v_maxFVars_x3f_131_, lean_object* v_k_132_, uint8_t v_cleanupAnnotations_133_, uint8_t v_whnfType_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(v_type_130_, v_maxFVars_x3f_131_, v_k_132_, v_cleanupAnnotations_133_, v_whnfType_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___boxed(lean_object* v_00_u03b1_142_, lean_object* v_type_143_, lean_object* v_maxFVars_x3f_144_, lean_object* v_k_145_, lean_object* v_cleanupAnnotations_146_, lean_object* v_whnfType_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_153_; uint8_t v_whnfType_boxed_154_; lean_object* v_res_155_; 
v_cleanupAnnotations_boxed_153_ = lean_unbox(v_cleanupAnnotations_146_);
v_whnfType_boxed_154_ = lean_unbox(v_whnfType_147_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5(v_00_u03b1_142_, v_type_143_, v_maxFVars_x3f_144_, v_k_145_, v_cleanupAnnotations_boxed_153_, v_whnfType_boxed_154_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
return v_res_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg(lean_object* v_e_156_, lean_object* v___y_157_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = l_Lean_Expr_hasMVar(v_e_156_);
if (v___x_159_ == 0)
{
uint8_t v_tag_160_; 
v_tag_160_ = 0;
struct lean_results_1 _res = {v_e_156_, v_tag_160_};
return _res;
}
else
{
lean_object* v___x_161_; lean_object* v_mctx_162_; lean_object* v___x_163_; lean_object* v_fst_164_; lean_object* v_snd_165_; lean_object* v___x_166_; lean_object* v_cache_167_; lean_object* v_zetaDeltaFVarIds_168_; lean_object* v_postponed_169_; lean_object* v_diag_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_179_; 
v___x_161_ = lean_st_ref_get(v___y_157_);
v_mctx_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc_ref(v_mctx_162_);
lean_dec(v___x_161_);
v___x_163_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_156_, v_mctx_162_);
v_fst_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_fst_164_);
v_snd_165_ = lean_ctor_get(v___x_163_, 1);
lean_inc(v_snd_165_);
lean_dec_ref(v___x_163_);
v___x_166_ = lean_st_ref_take(v___y_157_);
v_cache_167_ = lean_ctor_get(v___x_166_, 1);
v_zetaDeltaFVarIds_168_ = lean_ctor_get(v___x_166_, 2);
v_postponed_169_ = lean_ctor_get(v___x_166_, 3);
v_diag_170_ = lean_ctor_get(v___x_166_, 4);
v_isSharedCheck_179_ = !lean_is_exclusive(v___x_166_);
if (v_isSharedCheck_179_ == 0)
{
lean_object* v_unused_180_; 
v_unused_180_ = lean_ctor_get(v___x_166_, 0);
lean_dec(v_unused_180_);
v___x_172_ = v___x_166_;
v_isShared_173_ = v_isSharedCheck_179_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_diag_170_);
lean_inc(v_postponed_169_);
lean_inc(v_zetaDeltaFVarIds_168_);
lean_inc(v_cache_167_);
lean_dec(v___x_166_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_179_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_175_; 
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 0, v_snd_165_);
v___x_175_ = v___x_172_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_snd_165_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_cache_167_);
lean_ctor_set(v_reuseFailAlloc_178_, 2, v_zetaDeltaFVarIds_168_);
lean_ctor_set(v_reuseFailAlloc_178_, 3, v_postponed_169_);
lean_ctor_set(v_reuseFailAlloc_178_, 4, v_diag_170_);
v___x_175_ = v_reuseFailAlloc_178_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
lean_object* v___x_176_; uint8_t v_tag_177_; 
v___x_176_ = lean_st_ref_put(v___y_157_, v___x_175_);
v_tag_177_ = 0;
struct lean_results_1 _res = {v_fst_164_, v_tag_177_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg___boxed(lean_object* v_e_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v_res_184_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg(v_e_181_, v___y_182_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v___y_182_);
return v_res_184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6(lean_object* v_e_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg(v_e_185_, v___y_187_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___boxed(lean_object* v_e_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6(v_e_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1(lean_object* v_as_201_, size_t v_sz_202_, size_t v_i_203_, lean_object* v_b_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_a_211_; uint8_t v___x_216_; 
v___x_216_ = lean_usize_dec_lt(v_i_203_, v_sz_202_);
if (v___x_216_ == 0)
{
uint8_t v_tag_217_; 
v_tag_217_ = 0;
struct lean_results_1 _res = {v_b_204_, v_tag_217_};
return _res;
}
else
{
lean_object* v_snd_218_; lean_object* v_fst_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_266_; 
v_snd_218_ = lean_ctor_get(v_b_204_, 1);
v_fst_219_ = lean_ctor_get(v_b_204_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_b_204_);
if (v_isSharedCheck_266_ == 0)
{
v___x_221_ = v_b_204_;
v_isShared_222_ = v_isSharedCheck_266_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_snd_218_);
lean_inc(v_fst_219_);
lean_dec(v_b_204_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_266_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v_array_223_; lean_object* v_start_224_; lean_object* v_stop_225_; uint8_t v___x_226_; 
v_array_223_ = lean_ctor_get(v_snd_218_, 0);
v_start_224_ = lean_ctor_get(v_snd_218_, 1);
v_stop_225_ = lean_ctor_get(v_snd_218_, 2);
v___x_226_ = lean_nat_dec_lt(v_start_224_, v_stop_225_);
if (v___x_226_ == 0)
{
lean_object* v___x_228_; 
if (v_isShared_222_ == 0)
{
v___x_228_ = v___x_221_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_230_, 1, v_snd_218_);
v___x_228_ = v_reuseFailAlloc_230_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
uint8_t v_tag_229_; 
v_tag_229_ = 0;
struct lean_results_1 _res = {v___x_228_, v_tag_229_};
return _res;
}
}
else
{
lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_262_; 
lean_inc(v_stop_225_);
lean_inc(v_start_224_);
lean_inc_ref(v_array_223_);
v_isSharedCheck_262_ = !lean_is_exclusive(v_snd_218_);
if (v_isSharedCheck_262_ == 0)
{
lean_object* v_unused_263_; lean_object* v_unused_264_; lean_object* v_unused_265_; 
v_unused_263_ = lean_ctor_get(v_snd_218_, 2);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_snd_218_, 1);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_snd_218_, 0);
lean_dec(v_unused_265_);
v___x_232_ = v_snd_218_;
v_isShared_233_ = v_isSharedCheck_262_;
goto v_resetjp_231_;
}
else
{
lean_dec(v_snd_218_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_262_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v_a_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_239_; 
v_a_234_ = lean_array_uget_borrowed(v_as_201_, v_i_203_);
v___x_235_ = lean_array_fget(v_array_223_, v_start_224_);
v___x_236_ = lean_unsigned_to_nat(1u);
v___x_237_ = lean_nat_add(v_start_224_, v___x_236_);
lean_dec(v_start_224_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 1, v___x_237_);
v___x_239_ = v___x_232_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v_array_223_);
lean_ctor_set(v_reuseFailAlloc_261_, 1, v___x_237_);
lean_ctor_set(v_reuseFailAlloc_261_, 2, v_stop_225_);
v___x_239_ = v_reuseFailAlloc_261_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_object* v___y_240_; uint8_t v___y_241_; 
lean_inc(v_a_234_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_a_234_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v___y_240_ = _res.v0;
v___y_241_ = _res.v1;
}
if (v___y_241_ == 0)
{
uint8_t v___x_242_; 
v___x_242_ = lean_unbox(v___y_240_);
lean_dec(v___y_240_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v___x_243_ = l_Lean_Expr_fvarId_x21(v_a_234_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v___x_243_, v___y_205_, v___y_207_, v___y_208_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___y_248_; uint8_t v___y_249_; 
v___x_246_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___closed__0));
v___x_247_ = lean_name_append_after(v___y_244_, v___x_246_);
lean_inc(v_a_234_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqHEq(v_a_234_, v___x_235_, v___y_205_, v___y_206_, v___y_207_, v___y_208_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
uint8_t v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_250_ = 0;
v___x_251_ = l_Lean_mkForall(v___x_247_, v___x_250_, v___y_248_, v_fst_219_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_239_);
lean_ctor_set(v___x_221_, 0, v___x_251_);
v___x_253_ = v___x_221_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_239_);
v___x_253_ = v_reuseFailAlloc_254_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
v_a_211_ = v___x_253_;
goto v___jp_210_;
}
}
else
{
uint8_t v_tag_255_; 
lean_dec(v___x_247_);
lean_dec_ref(v___x_239_);
lean_del_object(v___x_221_);
lean_dec(v_fst_219_);
v_tag_255_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_255_};
return _res;
}
}
else
{
uint8_t v_tag_256_; 
lean_dec_ref(v___x_239_);
lean_dec(v___x_235_);
lean_del_object(v___x_221_);
lean_dec(v_fst_219_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_244_, v_tag_256_};
return _res;
}
}
else
{
lean_object* v___x_258_; 
lean_dec(v___x_235_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 1, v___x_239_);
v___x_258_ = v___x_221_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_fst_219_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v___x_239_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
v_a_211_ = v___x_258_;
goto v___jp_210_;
}
}
}
else
{
uint8_t v_tag_260_; 
lean_dec_ref(v___x_239_);
lean_dec(v___x_235_);
lean_del_object(v___x_221_);
lean_dec(v_fst_219_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_240_, v_tag_260_};
return _res;
}
}
}
}
}
}
v___jp_210_:
{
size_t v___x_212_; size_t v___x_213_; 
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_add(v_i_203_, v___x_212_);
v_i_203_ = v___x_213_;
v_b_204_ = v_a_211_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1___boxed(lean_object* v_as_267_, lean_object* v_sz_268_, lean_object* v_i_269_, lean_object* v_b_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
size_t v_sz_boxed_276_; size_t v_i_boxed_277_; lean_object* v_res_278_; 
v_sz_boxed_276_ = lean_unbox_usize(v_sz_268_);
lean_dec(v_sz_268_);
v_i_boxed_277_ = lean_unbox_usize(v_i_269_);
lean_dec(v_i_269_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1(v_as_267_, v_sz_boxed_276_, v_i_boxed_277_, v_b_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec_ref(v_as_267_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0(lean_object* v_name_279_, lean_object* v_us_280_, lean_object* v_xs1_281_, lean_object* v_x1_282_, lean_object* v_xs2_283_, lean_object* v_x2_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v_ctorIdxApp1_293_; lean_object* v___x_294_; lean_object* v_ctorIdxApp2_295_; lean_object* v___y_296_; uint8_t v___y_297_; 
v___x_290_ = l_Lean_mkCtorIdxName(v_name_279_);
v___x_291_ = l_Lean_mkConst(v___x_290_, v_us_280_);
v___x_292_ = lean_array_push(v_xs1_281_, v_x1_282_);
lean_inc_ref(v___x_291_);
v_ctorIdxApp1_293_ = l_Lean_mkAppN(v___x_291_, v___x_292_);
v___x_294_ = lean_array_push(v_xs2_283_, v_x2_284_);
v_ctorIdxApp2_295_ = l_Lean_mkAppN(v___x_291_, v___x_294_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_ctorIdxApp1_293_, v_ctorIdxApp2_295_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v___y_296_ = _res.v0;
v___y_297_ = _res.v1;
}
if (v___y_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; size_t v_sz_304_; size_t v___x_305_; lean_object* v___y_306_; uint8_t v___y_307_; 
lean_inc_ref(v___x_294_);
v___x_298_ = l_Array_reverse___redArg(v___x_294_);
v___x_299_ = lean_unsigned_to_nat(0u);
v___x_300_ = lean_array_get_size(v___x_298_);
v___x_301_ = l_Array_toSubarray___redArg(v___x_298_, v___x_299_, v___x_300_);
lean_inc_ref(v___x_292_);
v___x_302_ = l_Array_reverse___redArg(v___x_292_);
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v___y_296_);
lean_ctor_set(v___x_303_, 1, v___x_301_);
v_sz_304_ = lean_array_size(v___x_302_);
v___x_305_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__1(v___x_302_, v_sz_304_, v___x_305_, v___x_303_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
lean_dec_ref(v___x_302_);
if (v___y_307_ == 0)
{
lean_object* v_fst_308_; lean_object* v___x_309_; uint8_t v___x_310_; uint8_t v___x_311_; uint8_t v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
v_fst_308_ = lean_ctor_get(v___y_306_, 0);
lean_inc(v_fst_308_);
lean_dec(v___y_306_);
v___x_309_ = l_Array_append___redArg(v___x_292_, v___x_294_);
lean_dec_ref(v___x_294_);
v___x_310_ = 0;
v___x_311_ = 1;
v___x_312_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_309_, v_fst_308_, v___x_310_, v___x_311_, v___x_311_, v___x_312_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
lean_dec_ref(v___x_309_);
struct lean_results_1 _res = {v___y_313_, v___y_314_};
return _res;
}
else
{
uint8_t v_tag_315_; 
lean_dec_ref(v___x_294_);
lean_dec_ref(v___x_292_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_306_, v_tag_315_};
return _res;
}
}
else
{
lean_dec_ref(v___x_294_);
lean_dec_ref(v___x_292_);
struct lean_results_1 _res = {v___y_296_, v___y_297_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0___boxed(lean_object* v_name_316_, lean_object* v_us_317_, lean_object* v_xs1_318_, lean_object* v_x1_319_, lean_object* v_xs2_320_, lean_object* v_x2_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0(v_name_316_, v_us_317_, v_xs1_318_, v_x1_319_, v_xs2_320_, v_x2_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0(lean_object* v_k_328_, lean_object* v_b_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
lean_object* v___x_335_; 
lean_inc(v___y_333_);
lean_inc_ref(v___y_332_);
lean_inc(v___y_331_);
lean_inc_ref(v___y_330_);
v___x_335_ = lean_apply_6(v_k_328_, v_b_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_335_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_335_);
lean_dec_ref(v___x_335_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_k_336_, lean_object* v_b_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0(v_k_336_, v_b_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_);
v_res_343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_343_, 0, _res.v0);
}
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
return v_res_343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg(lean_object* v_name_344_, uint8_t v_bi_345_, lean_object* v_type_346_, lean_object* v_k_347_, uint8_t v_kind_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_){
_start:
{
lean_object* v___f_354_; lean_object* v___y_355_; uint8_t v___y_356_; 
v___f_354_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_354_, 0, v_k_347_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_344_, v_bi_345_, v_type_346_, v___f_354_, v_kind_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
uint8_t v_tag_357_; 
v_tag_357_ = 0;
struct lean_results_1 _res = {v___y_355_, v_tag_357_};
return _res;
}
else
{
uint8_t v_tag_358_; 
v_tag_358_ = 1;
struct lean_results_1 _res = {v___y_355_, v_tag_358_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg___boxed(lean_object* v_name_359_, lean_object* v_bi_360_, lean_object* v_type_361_, lean_object* v_k_362_, lean_object* v_kind_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_){
_start:
{
uint8_t v_bi_boxed_369_; uint8_t v_kind_boxed_370_; lean_object* v_res_371_; 
v_bi_boxed_369_ = lean_unbox(v_bi_360_);
v_kind_boxed_370_ = lean_unbox(v_kind_363_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg(v_name_359_, v_bi_boxed_369_, v_type_361_, v_k_362_, v_kind_boxed_370_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
v_res_371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_371_, 0, _res.v0);
}
lean_dec(v___y_367_);
lean_dec_ref(v___y_366_);
lean_dec(v___y_365_);
lean_dec_ref(v___y_364_);
return v_res_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg(lean_object* v_name_372_, lean_object* v_type_373_, lean_object* v_k_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
uint8_t v___x_380_; uint8_t v___x_381_; 
v___x_380_ = 0;
v___x_381_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg(v_name_372_, v___x_380_, v_type_373_, v_k_374_, v___x_381_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg___boxed(lean_object* v_name_384_, lean_object* v_type_385_, lean_object* v_k_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg(v_name_384_, v_type_385_, v_k_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
return v_res_392_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1(lean_object* v_name_396_, lean_object* v_us_397_, lean_object* v_xs1_398_, lean_object* v_xs2_399_, lean_object* v___x_400_, lean_object* v_x1_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v___f_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
lean_inc_ref(v_xs2_399_);
v___f_407_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__0___boxed), 11, 5);
lean_closure_set(v___f_407_, 0, v_name_396_);
lean_closure_set(v___f_407_, 1, v_us_397_);
lean_closure_set(v___f_407_, 2, v_xs1_398_);
lean_closure_set(v___f_407_, 3, v_x1_401_);
lean_closure_set(v___f_407_, 4, v_xs2_399_);
v___x_408_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___closed__1));
v___x_409_ = l_Lean_mkAppN(v___x_400_, v_xs2_399_);
lean_dec_ref(v_xs2_399_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg(v___x_408_, v___x_409_, v___f_407_, v___y_402_, v___y_403_, v___y_404_, v___y_405_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___boxed(lean_object* v_name_412_, lean_object* v_us_413_, lean_object* v_xs1_414_, lean_object* v_xs2_415_, lean_object* v___x_416_, lean_object* v_x1_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1(v_name_412_, v_us_413_, v_xs1_414_, v_xs2_415_, v___x_416_, v_x1_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
return v_res_423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2(lean_object* v_00_u03b1_424_, lean_object* v_name_425_, lean_object* v_type_426_, lean_object* v_k_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___redArg(v_name_425_, v_type_426_, v_k_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___boxed(lean_object* v_00_u03b1_435_, lean_object* v_name_436_, lean_object* v_type_437_, lean_object* v_k_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2(v_00_u03b1_435_, v_name_436_, v_type_437_, v_k_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg(lean_object* v_bs_445_, lean_object* v_k_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_){
_start:
{
lean_object* v___y_452_; uint8_t v___y_453_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_445_, v_k_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
uint8_t v_tag_454_; 
v_tag_454_ = 0;
struct lean_results_1 _res = {v___y_452_, v_tag_454_};
return _res;
}
else
{
uint8_t v_tag_455_; 
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_455_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg___boxed(lean_object* v_bs_456_, lean_object* v_k_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg(v_bs_456_, v_k_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
lean_dec(v___y_459_);
lean_dec_ref(v___y_458_);
lean_dec_ref(v_bs_456_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5(size_t v_sz_464_, size_t v_i_465_, lean_object* v_bs_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = lean_usize_dec_lt(v_i_465_, v_sz_464_);
if (v___x_467_ == 0)
{
return v_bs_466_;
}
else
{
lean_object* v_v_468_; lean_object* v___x_469_; lean_object* v_bs_x27_470_; lean_object* v___x_471_; uint8_t v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; size_t v___x_475_; size_t v___x_476_; lean_object* v___x_477_; 
v_v_468_ = lean_array_uget(v_bs_466_, v_i_465_);
v___x_469_ = lean_unsigned_to_nat(0u);
v_bs_x27_470_ = lean_array_uset(v_bs_466_, v_i_465_, v___x_469_);
v___x_471_ = l_Lean_Expr_fvarId_x21(v_v_468_);
lean_dec(v_v_468_);
v___x_472_ = 1;
v___x_473_ = lean_box(v___x_472_);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_471_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
v___x_475_ = ((size_t)1ULL);
v___x_476_ = lean_usize_add(v_i_465_, v___x_475_);
v___x_477_ = lean_array_uset(v_bs_x27_470_, v_i_465_, v___x_474_);
v_i_465_ = v___x_476_;
v_bs_466_ = v___x_477_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5___boxed(lean_object* v_sz_479_, lean_object* v_i_480_, lean_object* v_bs_481_){
_start:
{
size_t v_sz_boxed_482_; size_t v_i_boxed_483_; lean_object* v_res_484_; 
v_sz_boxed_482_ = lean_unbox_usize(v_sz_479_);
lean_dec(v_sz_479_);
v_i_boxed_483_ = lean_unbox_usize(v_i_480_);
lean_dec(v_i_480_);
v_res_484_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5(v_sz_boxed_482_, v_i_boxed_483_, v_bs_481_);
return v_res_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg(lean_object* v_bs_485_, lean_object* v_k_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
size_t v_sz_492_; size_t v___x_493_; lean_object* v___x_494_; lean_object* v___y_495_; uint8_t v___y_496_; 
v_sz_492_ = lean_array_size(v_bs_485_);
v___x_493_ = ((size_t)0ULL);
v___x_494_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__5(v_sz_492_, v___x_493_, v_bs_485_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg(v___x_494_, v_k_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v___y_495_ = _res.v0;
v___y_496_ = _res.v1;
}
lean_dec_ref(v___x_494_);
struct lean_results_1 _res = {v___y_495_, v___y_496_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg___boxed(lean_object* v_bs_497_, lean_object* v_k_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg(v_bs_497_, v_k_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
return v_res_504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4(lean_object* v_00_u03b1_505_, lean_object* v_bs_506_, lean_object* v_k_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg(v_bs_506_, v_k_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___boxed(lean_object* v_00_u03b1_515_, lean_object* v_bs_516_, lean_object* v_k_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4(v_00_u03b1_515_, v_bs_516_, v_k_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v___y_521_);
lean_dec_ref(v___y_520_);
lean_dec(v___y_519_);
lean_dec_ref(v___y_518_);
return v_res_523_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2(lean_object* v_name_527_, lean_object* v_us_528_, lean_object* v_xs1_529_, lean_object* v_xs2_530_, lean_object* v_x_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___f_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_537_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___closed__1));
lean_inc(v_us_528_);
lean_inc(v_name_527_);
v___x_538_ = l_Lean_mkConst(v_name_527_, v_us_528_);
lean_inc_ref(v___x_538_);
lean_inc_ref_n(v_xs2_530_, 2);
lean_inc_ref(v_xs1_529_);
v___f_539_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__1___boxed), 11, 5);
lean_closure_set(v___f_539_, 0, v_name_527_);
lean_closure_set(v___f_539_, 1, v_us_528_);
lean_closure_set(v___f_539_, 2, v_xs1_529_);
lean_closure_set(v___f_539_, 3, v_xs2_530_);
lean_closure_set(v___f_539_, 4, v___x_538_);
v___x_540_ = l_Lean_mkAppN(v___x_538_, v_xs1_529_);
v___x_541_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2___boxed), 9, 4);
lean_closure_set(v___x_541_, 0, lean_box(0));
lean_closure_set(v___x_541_, 1, v___x_537_);
lean_closure_set(v___x_541_, 2, v___x_540_);
lean_closure_set(v___x_541_, 3, v___f_539_);
v___x_542_ = lean_alloc_closure((void*)(l_Lean_Meta_withPrimedNames___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__3___boxed), 8, 3);
lean_closure_set(v___x_542_, 0, lean_box(0));
lean_closure_set(v___x_542_, 1, v_xs2_530_);
lean_closure_set(v___x_542_, 2, v___x_541_);
v___x_543_ = lean_alloc_closure((void*)(l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___boxed), 8, 3);
lean_closure_set(v___x_543_, 0, lean_box(0));
lean_closure_set(v___x_543_, 1, v_xs2_530_);
lean_closure_set(v___x_543_, 2, v___x_542_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4___redArg(v_xs1_529_, v___x_543_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___boxed(lean_object* v_name_546_, lean_object* v_us_547_, lean_object* v_xs1_548_, lean_object* v_xs2_549_, lean_object* v_x_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2(v_name_546_, v_us_547_, v_xs1_548_, v_xs2_549_, v_x_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
lean_dec_ref(v_x_550_);
return v_res_556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3(lean_object* v_name_557_, lean_object* v_us_558_, lean_object* v_type_559_, lean_object* v___x_560_, lean_object* v_xs1_561_, lean_object* v_x_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v___f_568_; uint8_t v___x_569_; 
v___f_568_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__2___boxed), 10, 3);
lean_closure_set(v___f_568_, 0, v_name_557_);
lean_closure_set(v___f_568_, 1, v_us_558_);
lean_closure_set(v___f_568_, 2, v_xs1_561_);
v___x_569_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(v_type_559_, v___x_560_, v___f_568_, v___x_569_, v___x_569_, v___y_563_, v___y_564_, v___y_565_, v___y_566_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3___boxed(lean_object* v_name_572_, lean_object* v_us_573_, lean_object* v_type_574_, lean_object* v___x_575_, lean_object* v_xs1_576_, lean_object* v_x_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_){
_start:
{
lean_object* v_res_583_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3(v_name_572_, v_us_573_, v_type_574_, v___x_575_, v_xs1_576_, v_x_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec_ref(v_x_577_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__0(lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
if (!lean_is_scalar(v_a_584_))
{
lean_object* v_head_587_; lean_object* v_tail_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_597_; 
v_head_587_ = lean_ctor_get(v_a_584_, 0);
v_tail_588_ = lean_ctor_get(v_a_584_, 1);
v_isSharedCheck_597_ = !lean_is_exclusive(v_a_584_);
if (v_isSharedCheck_597_ == 0)
{
v___x_590_ = v_a_584_;
v_isShared_591_ = v_isSharedCheck_597_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_tail_588_);
lean_inc(v_head_587_);
lean_dec(v_a_584_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_597_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = l_Lean_mkLevelParam(v_head_587_);
if (v_isShared_591_ == 0)
{
lean_ctor_set(v___x_590_, 1, v_a_585_);
lean_ctor_set(v___x_590_, 0, v___x_592_);
v___x_594_ = v___x_590_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_a_585_);
v___x_594_ = v_reuseFailAlloc_596_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
v_a_584_ = v_tail_588_;
v_a_585_ = v___x_594_;
goto _start;
}
}
}
else
{
lean_object* v___x_586_; 
v___x_586_ = l_List_reverse___redArg(v_a_585_);
return v___x_586_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f(lean_object* v_thmName_598_, lean_object* v_indVal_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_){
_start:
{
lean_object* v_toConstantVal_605_; lean_object* v_numParams_606_; lean_object* v_numIndices_607_; lean_object* v_name_608_; lean_object* v_levelParams_609_; lean_object* v_type_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_654_; 
v_toConstantVal_605_ = lean_ctor_get(v_indVal_599_, 0);
lean_inc_ref(v_toConstantVal_605_);
v_numParams_606_ = lean_ctor_get(v_indVal_599_, 1);
lean_inc(v_numParams_606_);
v_numIndices_607_ = lean_ctor_get(v_indVal_599_, 2);
lean_inc(v_numIndices_607_);
lean_dec_ref(v_indVal_599_);
v_name_608_ = lean_ctor_get(v_toConstantVal_605_, 0);
v_levelParams_609_ = lean_ctor_get(v_toConstantVal_605_, 1);
v_type_610_ = lean_ctor_get(v_toConstantVal_605_, 2);
v_isSharedCheck_654_ = !lean_is_exclusive(v_toConstantVal_605_);
if (v_isSharedCheck_654_ == 0)
{
v___x_612_ = v_toConstantVal_605_;
v_isShared_613_ = v_isSharedCheck_654_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_type_610_);
lean_inc(v_levelParams_609_);
lean_inc(v_name_608_);
lean_dec(v_toConstantVal_605_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_654_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___x_614_; lean_object* v_us_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___f_618_; uint8_t v___x_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
v___x_614_ = lean_box(0);
lean_inc(v_levelParams_609_);
v_us_615_ = l_List_mapTR_loop___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__0(v_levelParams_609_, v___x_614_);
v___x_616_ = lean_nat_add(v_numParams_606_, v_numIndices_607_);
lean_dec(v_numIndices_607_);
lean_dec(v_numParams_606_);
lean_inc(v___x_616_);
v___x_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
lean_inc_ref(v___x_617_);
lean_inc_ref(v_type_610_);
v___f_618_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___lam__3___boxed), 11, 4);
lean_closure_set(v___f_618_, 0, v_name_608_);
lean_closure_set(v___f_618_, 1, v_us_615_);
lean_closure_set(v___f_618_, 2, v_type_610_);
lean_closure_set(v___f_618_, 3, v___x_617_);
v___x_619_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__5___redArg(v_type_610_, v___x_617_, v___f_618_, v___x_619_, v___x_619_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
if (v___y_621_ == 0)
{
lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_622_ = lean_box(0);
lean_inc(v___y_620_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_620_, v___x_622_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___y_630_; uint8_t v___y_631_; 
v___x_625_ = l_Lean_Expr_mvarId_x21(v___y_623_);
v___x_626_ = lean_unsigned_to_nat(2u);
v___x_627_ = lean_unsigned_to_nat(1u);
v___x_628_ = lean_nat_add(v___x_616_, v___x_627_);
lean_dec(v___x_616_);
v___x_629_ = lean_nat_mul(v___x_626_, v___x_628_);
lean_dec(v___x_628_);
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___x_625_, v___x_629_, v___x_614_, v___x_619_, v___x_619_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
lean_object* v_snd_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_649_; 
v_snd_632_ = lean_ctor_get(v___y_630_, 1);
v_isSharedCheck_649_ = !lean_is_exclusive(v___y_630_);
if (v_isSharedCheck_649_ == 0)
{
lean_object* v_unused_650_; 
v_unused_650_ = lean_ctor_get(v___y_630_, 0);
lean_dec(v_unused_650_);
v___x_634_ = v___y_630_;
v_isShared_635_ = v_isSharedCheck_649_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_snd_632_);
lean_dec(v___y_630_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_649_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___y_636_; uint8_t v___y_637_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_repeatIntroSubstRefl(v_snd_632_, v_a_600_, v_a_601_, v_a_602_, v_a_603_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_object* v___y_638_; uint8_t v___y_639_; lean_object* v___x_641_; 
lean_dec(v___y_636_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__6___redArg(v___y_623_, v_a_601_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
lean_inc(v_thmName_598_);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 2, v___y_620_);
lean_ctor_set(v___x_612_, 0, v_thmName_598_);
v___x_641_ = v___x_612_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_647_; 
v_reuseFailAlloc_647_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_647_, 0, v_thmName_598_);
lean_ctor_set(v_reuseFailAlloc_647_, 1, v_levelParams_609_);
lean_ctor_set(v_reuseFailAlloc_647_, 2, v___y_620_);
v___x_641_ = v_reuseFailAlloc_647_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
lean_object* v___x_643_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set_tag(v___x_634_, 1);
lean_ctor_set(v___x_634_, 1, v___x_614_);
lean_ctor_set(v___x_634_, 0, v_thmName_598_);
v___x_643_ = v___x_634_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_thmName_598_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___x_614_);
v___x_643_ = v_reuseFailAlloc_646_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_644_; uint8_t v_tag_645_; 
v___x_644_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_644_, 0, v___x_641_);
lean_ctor_set(v___x_644_, 1, v___y_638_);
lean_ctor_set(v___x_644_, 2, v___x_643_);
v_tag_645_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
}
}
else
{
uint8_t v_tag_648_; 
lean_del_object(v___x_634_);
lean_dec(v___y_623_);
lean_dec(v___y_620_);
lean_del_object(v___x_612_);
lean_dec(v_levelParams_609_);
lean_dec(v_thmName_598_);
v_tag_648_ = 1;
struct lean_results_1 _res = {v___y_636_, v_tag_648_};
return _res;
}
}
}
else
{
uint8_t v_tag_651_; 
lean_dec(v___y_623_);
lean_dec(v___y_620_);
lean_del_object(v___x_612_);
lean_dec(v_levelParams_609_);
lean_dec(v_thmName_598_);
v_tag_651_ = 1;
struct lean_results_1 _res = {v___y_630_, v_tag_651_};
return _res;
}
}
else
{
uint8_t v_tag_652_; 
lean_dec(v___y_620_);
lean_dec(v___x_616_);
lean_del_object(v___x_612_);
lean_dec(v_levelParams_609_);
lean_dec(v_thmName_598_);
v_tag_652_ = 1;
struct lean_results_1 _res = {v___y_623_, v_tag_652_};
return _res;
}
}
else
{
uint8_t v_tag_653_; 
lean_dec(v___x_616_);
lean_del_object(v___x_612_);
lean_dec(v_levelParams_609_);
lean_dec(v_thmName_598_);
v_tag_653_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_653_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f___boxed(lean_object* v_thmName_655_, lean_object* v_indVal_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
lean_object* v_res_662_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_thmName_655_, v_indVal_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v_res_662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_662_, 0, _res.v0);
}
lean_dec(v_a_660_);
lean_dec_ref(v_a_659_);
lean_dec(v_a_658_);
lean_dec_ref(v_a_657_);
return v_res_662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2(lean_object* v_00_u03b1_663_, lean_object* v_name_664_, uint8_t v_bi_665_, lean_object* v_type_666_, lean_object* v_k_667_, uint8_t v_kind_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___redArg(v_name_664_, v_bi_665_, v_type_666_, v_k_667_, v_kind_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2___boxed(lean_object* v_00_u03b1_676_, lean_object* v_name_677_, lean_object* v_bi_678_, lean_object* v_type_679_, lean_object* v_k_680_, lean_object* v_kind_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
uint8_t v_bi_boxed_687_; uint8_t v_kind_boxed_688_; lean_object* v_res_689_; 
v_bi_boxed_687_ = lean_unbox(v_bi_678_);
v_kind_boxed_688_ = lean_unbox(v_kind_681_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__2_spec__2(v_00_u03b1_676_, v_name_677_, v_bi_boxed_687_, v_type_679_, v_k_680_, v_kind_boxed_688_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6(lean_object* v_00_u03b1_690_, lean_object* v_bs_691_, lean_object* v_k_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___redArg(v_bs_691_, v_k_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6___boxed(lean_object* v_00_u03b1_700_, lean_object* v_bs_701_, lean_object* v_k_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_){
_start:
{
lean_object* v_res_708_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f_spec__4_spec__6(v_00_u03b1_700_, v_bs_701_, v_k_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_);
v_res_708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_708_, 0, _res.v0);
}
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
lean_dec(v___y_704_);
lean_dec_ref(v___y_703_);
lean_dec_ref(v_bs_701_);
return v_res_708_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(lean_object* v_x_709_){
_start:
{
lean_object* v___x_710_; uint8_t v___x_711_; 
v___x_710_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0));
v___x_711_ = lean_string_dec_eq(v_x_709_, v___x_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object* v_x_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(v_x_712_);
lean_dec_ref(v_x_712_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(lean_object* v_env_715_, lean_object* v_n_716_){
_start:
{
if (lean_obj_tag(v_n_716_) == 1)
{
lean_object* v_pre_717_; lean_object* v_str_718_; lean_object* v___x_719_; uint8_t v___x_720_; 
v_pre_717_ = lean_ctor_get(v_n_716_, 0);
v_str_718_ = lean_ctor_get(v_n_716_, 1);
v___x_719_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0));
v___x_720_ = lean_string_dec_eq(v_str_718_, v___x_719_);
if (v___x_720_ == 0)
{
return v___x_720_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_isCtorIdxCore_x3f(v_env_715_, v_pre_717_);
if (!lean_is_scalar(v___x_721_))
{
uint8_t v___x_723_; 
lean_dec_ref_known(v___x_721_, 1);
v___x_723_ = l_Lean_Environment_contains(v_env_715_, v_pre_717_, v___x_720_);
return v___x_723_;
}
else
{
uint8_t v___x_722_; 
v___x_722_ = 0;
return v___x_722_;
}
}
}
else
{
uint8_t v___x_724_; 
v___x_724_ = 0;
return v___x_724_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object* v_env_725_, lean_object* v_n_726_){
_start:
{
uint8_t v_res_727_; lean_object* v_r_728_; 
v_res_727_ = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(v_env_725_, v_n_726_);
lean_dec(v_n_726_);
lean_dec_ref(v_env_725_);
v_r_728_ = lean_box(v_res_727_);
return v_r_728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_732_; lean_object* v___f_733_; 
v___f_732_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_));
v___f_733_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_));
return l_Lean_registerReservedNamePredicate(v___f_732_, v___f_733_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_object* v_a_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2_();
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg(lean_object* v_thm_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; lean_object* v_env_742_; lean_object* v_toConstantVal_743_; lean_object* v_value_744_; lean_object* v_all_745_; lean_object* v_type_752_; uint8_t v___x_753_; 
v___x_741_ = lean_st_ref_get(v___y_739_);
v_env_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc_ref_n(v_env_742_, 2);
lean_dec(v___x_741_);
v_toConstantVal_743_ = lean_ctor_get(v_thm_738_, 0);
v_value_744_ = lean_ctor_get(v_thm_738_, 1);
v_all_745_ = lean_ctor_get(v_thm_738_, 2);
v_type_752_ = lean_ctor_get(v_toConstantVal_743_, 2);
v___x_753_ = l_Lean_Environment_hasUnsafe(v_env_742_, v_type_752_);
if (v___x_753_ == 0)
{
uint8_t v___x_754_; 
v___x_754_ = l_Lean_Environment_hasUnsafe(v_env_742_, v_value_744_);
if (v___x_754_ == 0)
{
lean_object* v___x_755_; uint8_t v_tag_756_; 
v___x_755_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_755_, 0, v_thm_738_);
v_tag_756_ = 0;
struct lean_results_1 _res = {v___x_755_, v_tag_756_};
return _res;
}
else
{
lean_inc(v_all_745_);
lean_inc_ref(v_value_744_);
lean_inc_ref(v_toConstantVal_743_);
lean_dec_ref(v_thm_738_);
goto v___jp_746_;
}
}
else
{
lean_inc(v_all_745_);
lean_inc_ref(v_value_744_);
lean_inc_ref(v_toConstantVal_743_);
lean_dec_ref(v_env_742_);
lean_dec_ref(v_thm_738_);
goto v___jp_746_;
}
v___jp_746_:
{
lean_object* v___x_747_; uint8_t v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; uint8_t v_tag_751_; 
v___x_747_ = lean_box(0);
v___x_748_ = 0;
v___x_749_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_749_, 0, v_toConstantVal_743_);
lean_ctor_set(v___x_749_, 1, v_value_744_);
lean_ctor_set(v___x_749_, 2, v___x_747_);
lean_ctor_set(v___x_749_, 3, v_all_745_);
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*4, v___x_748_);
v___x_750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_750_, 0, v___x_749_);
v_tag_751_ = 0;
struct lean_results_1 _res = {v___x_750_, v_tag_751_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_thm_757_, lean_object* v___y_758_, lean_object* v___y_759_){
_start:
{
lean_object* v_res_760_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg(v_thm_757_, v___y_758_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
lean_dec(v___y_758_);
return v_res_760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0(lean_object* v_thm_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg(v_thm_761_, v___y_765_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___boxed(lean_object* v_thm_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_){
_start:
{
lean_object* v_res_775_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0(v_thm_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
return v_res_775_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_776_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0);
v___x_778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_778_, 0, v___x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg(){
_start:
{
lean_object* v___x_780_; 
v___x_780_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__1);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v___dummy_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg();
return v_res_782_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0(void){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg();
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2(lean_object* v_00_u03b2_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0);
return v___x_785_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(lean_object* v_name_786_, lean_object* v_val_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v___y_793_; uint8_t v___y_794_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_mkHInjectiveTheorem_x3f(v_name_786_, v_val_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
lean_object* v___y_795_; uint8_t v___y_796_; uint8_t v___x_797_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__0___redArg(v___y_793_, v___y_791_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
v___x_797_ = 0;
return l_Lean_addDecl(v___y_795_, v___x_797_, v___y_790_, v___y_791_);
}
else
{
uint8_t v_tag_800_; 
v_tag_800_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_800_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object* v_name_801_, lean_object* v_val_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(v_name_801_, v_val_802_, v___y_803_, v___y_804_, v___y_805_, v___y_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v___y_806_);
lean_dec_ref(v___y_805_);
lean_dec(v___y_804_);
lean_dec_ref(v___y_803_);
return v_res_808_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0);
v___x_810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg(){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___closed__0);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg___boxed(lean_object* v___dummy_813_){
_start:
{
lean_object* v_res_814_; 
v_res_814_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg();
return v_res_814_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_815_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___redArg___closed__0);
v___x_816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
return v___x_816_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_817_ = lean_unsigned_to_nat(32u);
v___x_818_ = lean_mk_empty_array_with_capacity(v___x_817_);
v___x_819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
return v___x_819_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
size_t v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_820_ = ((size_t)5ULL);
v___x_821_ = lean_unsigned_to_nat(0u);
v___x_822_ = lean_unsigned_to_nat(32u);
v___x_823_ = lean_mk_empty_array_with_capacity(v___x_822_);
v___x_824_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_825_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_825_, 0, v___x_824_);
lean_ctor_set(v___x_825_, 1, v___x_823_);
lean_ctor_set(v___x_825_, 2, v___x_821_);
lean_ctor_set(v___x_825_, 3, v___x_821_);
lean_ctor_set_usize(v___x_825_, 4, v___x_820_);
return v___x_825_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
v___x_826_ = lean_box(1);
v___x_827_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_828_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_829_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_829_, 0, v___x_828_);
lean_ctor_set(v___x_829_, 1, v___x_827_);
lean_ctor_set(v___x_829_, 2, v___x_826_);
return v___x_829_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_832_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_833_ = lean_unsigned_to_nat(0u);
v___x_834_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_834_, 0, v___x_833_);
lean_ctor_set(v___x_834_, 1, v___x_833_);
lean_ctor_set(v___x_834_, 2, v___x_833_);
lean_ctor_set(v___x_834_, 3, v___x_833_);
lean_ctor_set(v___x_834_, 4, v___x_832_);
lean_ctor_set(v___x_834_, 5, v___x_832_);
lean_ctor_set(v___x_834_, 6, v___x_832_);
lean_ctor_set(v___x_834_, 7, v___x_832_);
lean_ctor_set(v___x_834_, 8, v___x_832_);
lean_ctor_set(v___x_834_, 9, v___x_832_);
lean_ctor_set(v___x_834_, 10, v___x_832_);
return v___x_834_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_835_; 
v___x_835_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1___redArg();
return v___x_835_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_836_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_836_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
return v___x_837_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_838_ = lean_unsigned_to_nat(0u);
v___x_839_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_840_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_840_, 0, v___x_839_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
lean_ctor_set(v___x_840_, 2, v___x_838_);
return v___x_840_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_841_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
return v___x_842_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v___x_843_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__2___closed__0);
v___x_844_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__9_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_845_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__8_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_846_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__7_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_847_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_848_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_849_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_849_, 0, v___x_848_);
lean_ctor_set(v___x_849_, 1, v___x_847_);
lean_ctor_set(v___x_849_, 2, v___x_846_);
lean_ctor_set(v___x_849_, 3, v___x_847_);
lean_ctor_set(v___x_849_, 4, v___x_847_);
lean_ctor_set(v___x_849_, 5, v___x_847_);
lean_ctor_set(v___x_849_, 6, v___x_845_);
lean_ctor_set(v___x_849_, 7, v___x_844_);
lean_ctor_set(v___x_849_, 8, v___x_843_);
return v___x_849_;
}
}
static lean_object* _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_850_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_851_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_850_);
lean_ctor_set(v___x_851_, 2, v___x_850_);
lean_ctor_set(v___x_851_, 3, v___x_850_);
lean_ctor_set(v___x_851_, 4, v___x_850_);
return v___x_851_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(lean_object* v___x_852_, lean_object* v_name_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
if (lean_obj_tag(v_name_853_) == 1)
{
lean_object* v_pre_861_; lean_object* v_str_862_; lean_object* v___x_863_; uint8_t v___x_864_; 
v_pre_861_ = lean_ctor_get(v_name_853_, 0);
lean_inc(v_pre_861_);
v_str_862_ = lean_ctor_get(v_name_853_, 1);
v___x_863_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_hinjSuffix___closed__0));
v___x_864_ = lean_string_dec_eq(v_str_862_, v___x_863_);
if (v___x_864_ == 0)
{
lean_dec(v_pre_861_);
lean_dec_ref_known(v_name_853_, 2);
lean_dec(v___x_852_);
goto v___jp_857_;
}
else
{
lean_object* v___x_865_; lean_object* v_env_866_; lean_object* v___x_867_; 
v___x_865_ = lean_st_ref_get(v___y_855_);
v_env_866_ = lean_ctor_get(v___x_865_, 0);
lean_inc_ref(v_env_866_);
lean_dec(v___x_865_);
v___x_867_ = l_Lean_isCtorIdxCore_x3f(v_env_866_, v_pre_861_);
lean_dec_ref(v_env_866_);
if (lean_obj_tag(v___x_867_) == 1)
{
lean_object* v_val_868_; lean_object* v___f_869_; lean_object* v___x_870_; lean_object* v_env_871_; uint8_t v___x_872_; 
v_val_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_val_868_);
lean_dec_ref_known(v___x_867_, 1);
lean_inc_ref(v_name_853_);
v___f_869_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed), 7, 2);
lean_closure_set(v___f_869_, 0, v_name_853_);
lean_closure_set(v___f_869_, 1, v_val_868_);
v___x_870_ = lean_st_ref_get(v___y_855_);
v_env_871_ = lean_ctor_get(v___x_870_, 0);
lean_inc_ref(v_env_871_);
lean_dec(v___x_870_);
v___x_872_ = l_Lean_Environment_contains(v_env_871_, v_pre_861_, v___x_864_);
lean_dec_ref(v_env_871_);
if (v___x_872_ == 0)
{
uint8_t v_tag_873_; lean_object* v___x_874_; 
lean_dec_ref(v___f_869_);
lean_dec(v_pre_861_);
lean_dec_ref_known(v_name_853_, 2);
lean_dec(v___x_852_);
v_tag_873_ = 0;
v___x_874_ = lean_box(v___x_872_);
struct lean_results_1 _res = {v___x_874_, v_tag_873_};
return _res;
}
else
{
uint8_t v___x_875_; uint8_t v___x_876_; uint8_t v___x_877_; uint8_t v___x_878_; lean_object* v___x_879_; uint64_t v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___y_893_; uint8_t v___y_894_; 
v___x_875_ = 0;
v___x_876_ = 1;
v___x_877_ = 0;
v___x_878_ = 2;
v___x_879_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_879_, 0, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 1, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 2, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 3, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 4, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 5, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 6, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 7, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 8, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 9, v___x_876_);
lean_ctor_set_uint8(v___x_879_, 10, v___x_877_);
lean_ctor_set_uint8(v___x_879_, 11, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 12, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 13, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 14, v___x_878_);
lean_ctor_set_uint8(v___x_879_, 15, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 16, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 17, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 18, v___x_872_);
lean_ctor_set_uint8(v___x_879_, 19, v___x_875_);
lean_ctor_set_uint8(v___x_879_, 20, v___x_872_);
v___x_880_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_879_);
v___x_881_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_881_, 0, v___x_879_);
lean_ctor_set_uint64(v___x_881_, sizeof(void*)*1, v___x_880_);
v___x_882_ = lean_unsigned_to_nat(0u);
v___x_883_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__2_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_884_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__3_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_885_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__4_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_));
v___x_886_ = lean_box(0);
lean_inc(v___x_852_);
v___x_887_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_887_, 0, v___x_881_);
lean_ctor_set(v___x_887_, 1, v___x_852_);
lean_ctor_set(v___x_887_, 2, v___x_884_);
lean_ctor_set(v___x_887_, 3, v___x_885_);
lean_ctor_set(v___x_887_, 4, v___x_886_);
lean_ctor_set(v___x_887_, 5, v___x_882_);
lean_ctor_set(v___x_887_, 6, v___x_886_);
lean_ctor_set_uint8(v___x_887_, sizeof(void*)*7, v___x_875_);
lean_ctor_set_uint8(v___x_887_, sizeof(void*)*7 + 1, v___x_875_);
lean_ctor_set_uint8(v___x_887_, sizeof(void*)*7 + 2, v___x_875_);
lean_ctor_set_uint8(v___x_887_, sizeof(void*)*7 + 3, v___x_864_);
v___x_888_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__5_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_889_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__10_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_890_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__11_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
v___x_891_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_891_, 0, v___x_888_);
lean_ctor_set(v___x_891_, 1, v___x_889_);
lean_ctor_set(v___x_891_, 2, v___x_852_);
lean_ctor_set(v___x_891_, 3, v___x_883_);
lean_ctor_set(v___x_891_, 4, v___x_890_);
v___x_892_ = lean_st_mk_ref(v___x_891_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_pre_861_, v_name_853_, v___f_869_, v___x_887_, v___x_892_, v___y_854_, v___y_855_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
lean_dec_ref_known(v___x_887_, 7);
if (v___y_894_ == 0)
{
lean_object* v___x_895_; uint8_t v_tag_896_; lean_object* v___x_897_; 
lean_dec(v___y_893_);
v___x_895_ = lean_st_ref_get(v___x_892_);
lean_dec(v___x_892_);
lean_dec(v___x_895_);
v_tag_896_ = 0;
v___x_897_ = lean_box(v___x_864_);
struct lean_results_1 _res = {v___x_897_, v_tag_896_};
return _res;
}
else
{
uint8_t v_tag_898_; 
lean_dec(v___x_892_);
v_tag_898_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_898_};
return _res;
}
}
}
else
{
uint8_t v___x_899_; uint8_t v_tag_900_; lean_object* v___x_901_; 
lean_dec(v___x_867_);
lean_dec_ref_known(v_name_853_, 2);
lean_dec(v_pre_861_);
lean_dec(v___x_852_);
v___x_899_ = 0;
v_tag_900_ = 0;
v___x_901_ = lean_box(v___x_899_);
struct lean_results_1 _res = {v___x_901_, v_tag_900_};
return _res;
}
}
}
else
{
lean_dec(v_name_853_);
lean_dec(v___x_852_);
goto v___jp_857_;
}
v___jp_857_:
{
uint8_t v___x_858_; uint8_t v_tag_859_; lean_object* v___x_860_; 
v___x_858_ = 0;
v_tag_859_ = 0;
v___x_860_ = lean_box(v___x_858_);
struct lean_results_1 _res = {v___x_860_, v_tag_859_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object* v___x_902_, lean_object* v_name_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
lean_object* v_res_907_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(v___x_902_, v_name_903_, v___y_904_, v___y_905_);
v_res_907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_907_, 0, _res.v0);
}
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
return v_res_907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_911_; 
v___f_911_ = ((lean_object*)(l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_));
return l_Lean_registerReservedNameAction(v___f_911_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_();
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
return v_res_915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1_spec__1(lean_object* v_00_u03b2_916_){
_start:
{
lean_object* v___x_917_; 
v___x_917_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1___redArg(){
_start:
{
lean_object* v___x_919_; 
v___x_919_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
return v___x_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v___dummy_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1___redArg();
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_922_){
_start:
{
lean_object* v___x_923_; 
v___x_923_ = lean_obj_once(&l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_, &l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn___lam__1___closed__6_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2_);
return v___x_923_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_CtorIdxHInj(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_322451158____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_CtorIdxHInj_0__Lean_Meta_initFn_00___x40_Lean_Meta_CtorIdxHInj_1890846080____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_CtorIdxHInj(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_CtorIdxHInj(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorIdxHInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_CtorIdxHInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_CtorIdxHInj(builtin);
}
#ifdef __cplusplus
}
#endif
