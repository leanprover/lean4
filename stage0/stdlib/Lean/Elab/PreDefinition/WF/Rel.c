// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.Rel
// Imports: public import Lean.Meta.Tactic.Rename public import Lean.Elab.PreDefinition.TerminationMeasure public import Lean.Elab.PreDefinition.FixedParams public import Lean.Meta.ArgsPacker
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
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint32_t l_Lean_Expr_approxDepth(lean_object*);
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_find_ext_expr(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
struct lean_results_1 l_Lean_Elab_FixedParamPerm_instantiateLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedTerminationMeasure_default;
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_ArgsPacker_arities(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_ArgsPacker_uncurryND(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_withDeclName___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "The termination measure's type must not depend on the "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "function's varying parameters, but "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "'s termination measure does:"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Try using `sizeOf` explicitly"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__8_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__9_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Elab.PreDefinition.WF.Rel"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Elab.WF.checkCodomains"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "assertion violation: xs.size = arity\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__13_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "The termination measures of mutually recursive functions "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "must have the same return type, but the termination measure of "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " has type"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "while the termination measure of "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_WF_checkCodomains___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_WF_checkCodomains___closed__0 = (const lean_object*)&l_Lean_Elab_WF_checkCodomains___closed__0_value;
static const lean_ctor_object l_Lean_Elab_WF_checkCodomains___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_WF_checkCodomains___closed__1 = (const lean_object*)&l_Lean_Elab_WF_checkCodomains___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_checkCodomains(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_checkCodomains___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "WellFoundedRelation"};
static const lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 146, 95, 132, 177, 137, 153, 47)}};
static const lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "invImage"};
static const lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 146, 95, 132, 177, 137, 153, 47)}};
static const lean_ctor_object l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(135, 39, 237, 9, 162, 64, 203, 142)}};
static const lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Elab_Term_instInhabitedTermElabM___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_10_; lean_object* v___x_6385__overap_11_; lean_object* v___x_12_; 
v___x_10_ = lean_obj_once(&l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0, &l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0_once, _init_l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___closed__0);
v___x_6385__overap_11_ = lean_panic_fn_borrowed(v___x_10_, v_msg_2_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
v___x_12_ = lean_apply_7(v___x_6385__overap_11_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_12_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_12_);
lean_dec_ref(v___x_12_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1___boxed(lean_object* v_msg_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1(v_msg_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_);
v_res_21_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_21_, 0, _res.v0);
}
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0(lean_object* v_k_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v_b_25_, lean_object* v_c_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v___x_32_; 
lean_inc(v___y_30_);
lean_inc_ref(v___y_29_);
lean_inc(v___y_28_);
lean_inc_ref(v___y_27_);
lean_inc(v___y_24_);
lean_inc_ref(v___y_23_);
v___x_32_ = lean_apply_9(v_k_22_, v_b_25_, v_c_26_, v___y_23_, v___y_24_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_32_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_32_);
lean_dec_ref(v___x_32_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0___boxed(lean_object* v_k_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v_b_36_, lean_object* v_c_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0(v_k_33_, v___y_34_, v___y_35_, v_b_36_, v_c_37_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
lean_dec(v___y_41_);
lean_dec_ref(v___y_40_);
lean_dec(v___y_39_);
lean_dec_ref(v___y_38_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(lean_object* v_type_44_, lean_object* v_maxFVars_x3f_45_, lean_object* v_k_46_, uint8_t v_cleanupAnnotations_47_, uint8_t v_whnfType_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_){
_start:
{
lean_object* v___f_56_; lean_object* v___y_57_; uint8_t v___y_58_; 
lean_inc(v___y_50_);
lean_inc_ref(v___y_49_);
v___f_56_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_56_, 0, v_k_46_);
lean_closure_set(v___f_56_, 1, v___y_49_);
lean_closure_set(v___f_56_, 2, v___y_50_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_44_, v_maxFVars_x3f_45_, v___f_56_, v_cleanupAnnotations_47_, v_whnfType_48_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
if (v___y_58_ == 0)
{
struct lean_results_1 _res = {v___y_57_, v___y_58_};
return _res;
}
else
{
uint8_t v_tag_59_; 
v_tag_59_ = 1;
struct lean_results_1 _res = {v___y_57_, v_tag_59_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg___boxed(lean_object* v_type_60_, lean_object* v_maxFVars_x3f_61_, lean_object* v_k_62_, lean_object* v_cleanupAnnotations_63_, lean_object* v_whnfType_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_72_; uint8_t v_whnfType_boxed_73_; lean_object* v_res_74_; 
v_cleanupAnnotations_boxed_72_ = lean_unbox(v_cleanupAnnotations_63_);
v_whnfType_boxed_73_ = lean_unbox(v_whnfType_64_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(v_type_60_, v_maxFVars_x3f_61_, v_k_62_, v_cleanupAnnotations_boxed_72_, v_whnfType_boxed_73_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5(lean_object* v_00_u03b1_75_, lean_object* v_type_76_, lean_object* v_maxFVars_x3f_77_, lean_object* v_k_78_, uint8_t v_cleanupAnnotations_79_, uint8_t v_whnfType_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(v_type_76_, v_maxFVars_x3f_77_, v_k_78_, v_cleanupAnnotations_79_, v_whnfType_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___boxed(lean_object* v_00_u03b1_90_, lean_object* v_type_91_, lean_object* v_maxFVars_x3f_92_, lean_object* v_k_93_, lean_object* v_cleanupAnnotations_94_, lean_object* v_whnfType_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_103_; uint8_t v_whnfType_boxed_104_; lean_object* v_res_105_; 
v_cleanupAnnotations_boxed_103_ = lean_unbox(v_cleanupAnnotations_94_);
v_whnfType_boxed_104_ = lean_unbox(v_whnfType_95_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5(v_00_u03b1_90_, v_type_91_, v_maxFVars_x3f_92_, v_k_93_, v_cleanupAnnotations_boxed_103_, v_whnfType_boxed_104_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
return v_res_105_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4(lean_object* v_a_106_, lean_object* v_as_107_, size_t v_i_108_, size_t v_stop_109_){
_start:
{
uint8_t v___x_110_; 
v___x_110_ = lean_usize_dec_eq(v_i_108_, v_stop_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = lean_array_uget_borrowed(v_as_107_, v_i_108_);
v___x_112_ = l_Lean_instBEqFVarId_beq(v_a_106_, v___x_111_);
if (v___x_112_ == 0)
{
size_t v___x_113_; size_t v___x_114_; 
v___x_113_ = ((size_t)1ULL);
v___x_114_ = lean_usize_add(v_i_108_, v___x_113_);
v_i_108_ = v___x_114_;
goto _start;
}
else
{
return v___x_112_;
}
}
else
{
uint8_t v___x_116_; 
v___x_116_ = 0;
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4___boxed(lean_object* v_a_117_, lean_object* v_as_118_, lean_object* v_i_119_, lean_object* v_stop_120_){
_start:
{
size_t v_i_boxed_121_; size_t v_stop_boxed_122_; uint8_t v_res_123_; lean_object* v_r_124_; 
v_i_boxed_121_ = lean_unbox_usize(v_i_119_);
lean_dec(v_i_119_);
v_stop_boxed_122_ = lean_unbox_usize(v_stop_120_);
lean_dec(v_stop_120_);
v_res_123_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4(v_a_117_, v_as_118_, v_i_boxed_121_, v_stop_boxed_122_);
lean_dec_ref(v_as_118_);
lean_dec(v_a_117_);
v_r_124_ = lean_box(v_res_123_);
return v_r_124_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3(lean_object* v_as_125_, lean_object* v_a_126_){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_array_get_size(v_as_125_);
v___x_129_ = lean_nat_dec_lt(v___x_127_, v___x_128_);
if (v___x_129_ == 0)
{
return v___x_129_;
}
else
{
size_t v___x_130_; size_t v___x_131_; uint8_t v___x_132_; 
v___x_130_ = ((size_t)0ULL);
v___x_131_ = lean_usize_of_nat(v___x_128_);
v___x_132_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3_spec__4(v_a_126_, v_as_125_, v___x_130_, v___x_131_);
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3___boxed(lean_object* v_as_133_, lean_object* v_a_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3(v_as_133_, v_a_134_);
lean_dec(v_a_134_);
lean_dec_ref(v_as_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(lean_object* v___x_137_, lean_object* v_e_138_){
_start:
{
uint8_t v___x_139_; lean_object* v_d_141_; lean_object* v_b_142_; 
v___x_139_ = l_Lean_Expr_hasFVar(v_e_138_);
if (v___x_139_ == 0)
{
return v___x_139_;
}
else
{
switch(lean_ptr_tag(v_e_138_))
{
case 7:
{
lean_object* v_binderType_145_; lean_object* v_body_146_; 
v_binderType_145_ = lean_ctor_get(v_e_138_, 1);
v_body_146_ = lean_ctor_get(v_e_138_, 2);
v_d_141_ = v_binderType_145_;
v_b_142_ = v_body_146_;
goto v___jp_140_;
}
case 6:
{
lean_object* v_binderType_147_; lean_object* v_body_148_; 
v_binderType_147_ = lean_ctor_get(v_e_138_, 1);
v_body_148_ = lean_ctor_get(v_e_138_, 2);
v_d_141_ = v_binderType_147_;
v_b_142_ = v_body_148_;
goto v___jp_140_;
}
case 10:
{
lean_object* v_expr_149_; 
v_expr_149_ = lean_ctor_get(v_e_138_, 1);
v_e_138_ = v_expr_149_;
goto _start;
}
case 11:
{
lean_object* v_struct_151_; 
v_struct_151_ = lean_ctor_get(v_e_138_, 2);
v_e_138_ = v_struct_151_;
goto _start;
}
case 8:
{
lean_object* v_type_153_; lean_object* v_value_154_; lean_object* v_body_155_; uint8_t v___x_156_; 
v_type_153_ = lean_ctor_get(v_e_138_, 1);
v_value_154_ = lean_ctor_get(v_e_138_, 2);
v_body_155_ = lean_ctor_get(v_e_138_, 3);
v___x_156_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_137_, v_type_153_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; 
v___x_157_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_137_, v_value_154_);
if (v___x_157_ == 0)
{
v_e_138_ = v_body_155_;
goto _start;
}
else
{
return v___x_139_;
}
}
else
{
return v___x_139_;
}
}
case 5:
{
lean_object* v_fn_159_; lean_object* v_arg_160_; uint8_t v___x_161_; 
v_fn_159_ = lean_ctor_get(v_e_138_, 0);
v_arg_160_ = lean_ctor_get(v_e_138_, 1);
v___x_161_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_137_, v_fn_159_);
if (v___x_161_ == 0)
{
v_e_138_ = v_arg_160_;
goto _start;
}
else
{
return v___x_139_;
}
}
default: 
{
if (lean_ptr_tag(v_e_138_) == 1)
{
lean_object* v_fvarId_163_; uint8_t v___x_164_; 
v_fvarId_163_ = lean_ctor_get(v_e_138_, 0);
v___x_164_ = l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3(v___x_137_, v_fvarId_163_);
return v___x_164_;
}
else
{
uint8_t v___x_165_; 
v___x_165_ = 0;
return v___x_165_;
}
}
}
}
v___jp_140_:
{
uint8_t v___x_143_; 
v___x_143_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_137_, v_d_141_);
if (v___x_143_ == 0)
{
v_e_138_ = v_b_142_;
goto _start;
}
else
{
return v___x_139_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4___boxed(lean_object* v___x_166_, lean_object* v_e_167_){
_start:
{
uint8_t v_res_168_; lean_object* v_r_169_; 
v_res_168_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_166_, v_e_167_);
lean_dec_ref(v_e_167_);
lean_dec_ref(v___x_166_);
v_r_169_ = lean_box(v_res_168_);
return v_r_169_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0(lean_object* v___x_170_, lean_object* v_e_171_){
_start:
{
uint8_t v___x_172_; 
v___x_172_ = l_Lean_Expr_hasFVar(v_e_171_);
if (v___x_172_ == 0)
{
uint8_t v___x_173_; 
v___x_173_ = 2;
return v___x_173_;
}
else
{
if (lean_ptr_tag(v_e_171_) == 1)
{
lean_object* v_fvarId_174_; uint8_t v___x_175_; 
v_fvarId_174_ = lean_ctor_get(v_e_171_, 0);
v___x_175_ = l_Array_contains___at___00Lean_Elab_WF_checkCodomains_spec__3(v___x_170_, v_fvarId_174_);
if (v___x_175_ == 0)
{
uint8_t v___x_176_; 
v___x_176_ = 1;
return v___x_176_;
}
else
{
uint8_t v___x_177_; 
v___x_177_ = 0;
return v___x_177_;
}
}
else
{
uint8_t v___x_178_; 
v___x_178_ = 1;
return v___x_178_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0___boxed(lean_object* v___x_179_, lean_object* v_e_180_){
_start:
{
uint8_t v_res_181_; lean_object* v_r_182_; 
v_res_181_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0(v___x_179_, v_e_180_);
lean_dec_ref(v_e_180_);
lean_dec_ref(v___x_179_);
v_r_182_ = lean_box(v_res_181_);
return v_r_182_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2(size_t v_sz_183_, size_t v_i_184_, lean_object* v_bs_185_){
_start:
{
uint8_t v___x_186_; 
v___x_186_ = lean_usize_dec_lt(v_i_184_, v_sz_183_);
if (v___x_186_ == 0)
{
return v_bs_185_;
}
else
{
lean_object* v_v_187_; lean_object* v___x_188_; lean_object* v_bs_x27_189_; lean_object* v___x_190_; size_t v___x_191_; size_t v___x_192_; lean_object* v___x_193_; 
v_v_187_ = lean_array_uget(v_bs_185_, v_i_184_);
v___x_188_ = lean_unsigned_to_nat(0u);
v_bs_x27_189_ = lean_array_uset(v_bs_185_, v_i_184_, v___x_188_);
v___x_190_ = l_Lean_Expr_fvarId_x21(v_v_187_);
lean_dec(v_v_187_);
v___x_191_ = ((size_t)1ULL);
v___x_192_ = lean_usize_add(v_i_184_, v___x_191_);
v___x_193_ = lean_array_uset(v_bs_x27_189_, v_i_184_, v___x_190_);
v_i_184_ = v___x_192_;
v_bs_185_ = v___x_193_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2___boxed(lean_object* v_sz_195_, lean_object* v_i_196_, lean_object* v_bs_197_){
_start:
{
size_t v_sz_boxed_198_; size_t v_i_boxed_199_; lean_object* v_res_200_; 
v_sz_boxed_198_ = lean_unbox_usize(v_sz_195_);
lean_dec(v_sz_195_);
v_i_boxed_199_ = lean_unbox_usize(v_i_196_);
lean_dec(v_i_196_);
v_res_200_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2(v_sz_boxed_198_, v_i_boxed_199_, v_bs_197_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3(lean_object* v_msgData_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v___x_207_; lean_object* v_env_208_; uint8_t v___x_209_; lean_object* v_env_210_; lean_object* v___x_211_; lean_object* v_toCold_212_; lean_object* v_mctx_213_; lean_object* v_lctx_214_; lean_object* v_options_215_; lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v_tag_218_; 
v___x_207_ = lean_st_ref_get(v___y_205_);
v_env_208_ = lean_ctor_get(v___x_207_, 0);
lean_inc_ref(v_env_208_);
lean_dec(v___x_207_);
v___x_209_ = 0;
v_env_210_ = l_Lean_Environment_setRecordingDeps(v_env_208_, v___x_209_);
v___x_211_ = lean_st_ref_get(v___y_203_);
v_toCold_212_ = lean_ctor_get(v___y_204_, 0);
v_mctx_213_ = lean_ctor_get(v___x_211_, 0);
lean_inc_ref(v_mctx_213_);
lean_dec(v___x_211_);
v_lctx_214_ = lean_ctor_get(v___y_202_, 2);
v_options_215_ = lean_ctor_get(v_toCold_212_, 2);
lean_inc_ref(v_options_215_);
lean_inc_ref(v_lctx_214_);
v___x_216_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_216_, 0, v_env_210_);
lean_ctor_set(v___x_216_, 1, v_mctx_213_);
lean_ctor_set(v___x_216_, 2, v_lctx_214_);
lean_ctor_set(v___x_216_, 3, v_options_215_);
v___x_217_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v_msgData_201_);
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3___boxed(lean_object* v_msgData_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3(v_msgData_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11(lean_object* v_x_233_, lean_object* v_x_234_){
_start:
{
if (!lean_is_scalar(v_x_234_))
{
lean_object* v_head_235_; lean_object* v_tail_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_258_; 
v_head_235_ = lean_ctor_get(v_x_234_, 0);
v_tail_236_ = lean_ctor_get(v_x_234_, 1);
v_isSharedCheck_258_ = !lean_is_exclusive(v_x_234_);
if (v_isSharedCheck_258_ == 0)
{
v___x_238_ = v_x_234_;
v_isShared_239_ = v_isSharedCheck_258_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_tail_236_);
lean_inc(v_head_235_);
lean_dec(v_x_234_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_258_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
lean_object* v_before_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_256_; 
v_before_240_ = lean_ctor_get(v_head_235_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v_head_235_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; 
v_unused_257_ = lean_ctor_get(v_head_235_, 1);
lean_dec(v_unused_257_);
v___x_242_ = v_head_235_;
v_isShared_243_ = v_isSharedCheck_256_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_before_240_);
lean_dec(v_head_235_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_256_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_244_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__0));
if (v_isShared_243_ == 0)
{
lean_ctor_set_tag(v___x_242_, 8);
lean_ctor_set(v___x_242_, 1, v___x_244_);
lean_ctor_set(v___x_242_, 0, v_x_233_);
v___x_246_ = v___x_242_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_x_233_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_244_);
v___x_246_ = v_reuseFailAlloc_255_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; lean_object* v___x_249_; 
v___x_247_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__3));
if (v_isShared_239_ == 0)
{
lean_ctor_set_tag(v___x_238_, 8);
lean_ctor_set(v___x_238_, 1, v___x_247_);
lean_ctor_set(v___x_238_, 0, v___x_246_);
v___x_249_ = v___x_238_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_246_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v___x_247_);
v___x_249_ = v_reuseFailAlloc_254_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_250_ = l_Lean_MessageData_ofSyntax(v_before_240_);
v___x_251_ = l_Lean_indentD(v___x_250_);
v___x_252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_249_);
lean_ctor_set(v___x_252_, 1, v___x_251_);
v_x_233_ = v___x_252_;
v_x_234_ = v_tail_236_;
goto _start;
}
}
}
}
}
else
{
return v_x_233_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10(lean_object* v_opts_259_, lean_object* v_opt_260_){
_start:
{
lean_object* v_name_261_; lean_object* v_defValue_262_; lean_object* v_map_263_; lean_object* v___x_264_; 
v_name_261_ = lean_ctor_get(v_opt_260_, 0);
v_defValue_262_ = lean_ctor_get(v_opt_260_, 1);
v_map_263_ = lean_ctor_get(v_opts_259_, 0);
v___x_264_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_263_, v_name_261_);
if (!lean_is_scalar(v___x_264_))
{
lean_object* v_val_266_; 
v_val_266_ = lean_ctor_get(v___x_264_, 0);
lean_inc(v_val_266_);
lean_dec_ref_known(v___x_264_, 1);
if (lean_obj_tag(v_val_266_) == 1)
{
uint8_t v_v_267_; 
v_v_267_ = lean_ctor_get_uint8(v_val_266_, 0);
lean_dec_ref_known(v_val_266_, 0);
return v_v_267_;
}
else
{
uint8_t v___x_268_; 
lean_dec(v_val_266_);
v___x_268_ = lean_unbox(v_defValue_262_);
return v___x_268_;
}
}
else
{
uint8_t v___x_265_; 
v___x_265_ = lean_unbox(v_defValue_262_);
return v___x_265_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10___boxed(lean_object* v_opts_269_, lean_object* v_opt_270_){
_start:
{
uint8_t v_res_271_; lean_object* v_r_272_; 
v_res_271_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10(v_opts_269_, v_opt_270_);
lean_dec_ref(v_opt_270_);
lean_dec_ref(v_opts_269_);
v_r_272_ = lean_box(v_res_271_);
return v_r_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg(lean_object* v_msgData_278_, lean_object* v_macroStack_279_, lean_object* v___y_280_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_282_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_280_);
v___x_283_ = l_Lean_Elab_pp_macroStack;
v___x_284_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__10(v___x_282_, v___x_283_);
lean_dec_ref(v___x_282_);
if (v___x_284_ == 0)
{
uint8_t v_tag_285_; 
lean_dec(v_macroStack_279_);
v_tag_285_ = 0;
struct lean_results_1 _res = {v_msgData_278_, v_tag_285_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_279_))
{
lean_object* v_head_287_; lean_object* v_after_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_303_; 
v_head_287_ = lean_ctor_get(v_macroStack_279_, 0);
lean_inc(v_head_287_);
v_after_288_ = lean_ctor_get(v_head_287_, 1);
v_isSharedCheck_303_ = !lean_is_exclusive(v_head_287_);
if (v_isSharedCheck_303_ == 0)
{
lean_object* v_unused_304_; 
v_unused_304_ = lean_ctor_get(v_head_287_, 0);
lean_dec(v_unused_304_);
v___x_290_ = v_head_287_;
v_isShared_291_ = v_isSharedCheck_303_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_after_288_);
lean_dec(v_head_287_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_303_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_292_; lean_object* v___x_294_; 
v___x_292_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11___closed__0));
if (v_isShared_291_ == 0)
{
lean_ctor_set_tag(v___x_290_, 8);
lean_ctor_set(v___x_290_, 1, v___x_292_);
lean_ctor_set(v___x_290_, 0, v_msgData_278_);
v___x_294_ = v___x_290_;
goto v_reusejp_293_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v_msgData_278_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v___x_292_);
v___x_294_ = v_reuseFailAlloc_302_;
goto v_reusejp_293_;
}
v_reusejp_293_:
{
lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v_msgData_299_; lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_295_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___closed__2));
v___x_296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_294_);
lean_ctor_set(v___x_296_, 1, v___x_295_);
v___x_297_ = l_Lean_MessageData_ofSyntax(v_after_288_);
v___x_298_ = l_Lean_indentD(v___x_297_);
v_msgData_299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_299_, 0, v___x_296_);
lean_ctor_set(v_msgData_299_, 1, v___x_298_);
v___x_300_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4_spec__11(v_msgData_299_, v_macroStack_279_);
v_tag_301_ = 0;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
}
else
{
uint8_t v_tag_286_; 
v_tag_286_ = 0;
struct lean_results_1 _res = {v_msgData_278_, v_tag_286_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_msgData_305_, lean_object* v_macroStack_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg(v_msgData_305_, v_macroStack_306_, v___y_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec_ref(v___y_307_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg(lean_object* v_msg_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
lean_object* v_ref_318_; lean_object* v_macroStack_319_; lean_object* v___x_320_; lean_object* v___y_321_; uint8_t v___y_322_; lean_object* v___y_323_; uint8_t v___y_324_; lean_object* v___x_325_; uint8_t v_tag_326_; 
v_ref_318_ = lean_ctor_get(v___y_315_, 2);
v_macroStack_319_ = lean_ctor_get(v___y_311_, 1);
v___x_320_ = l_Lean_Elab_getBetterRef(v_ref_318_, v_macroStack_319_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__3(v_msg_310_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
lean_inc(v_macroStack_319_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg(v___y_321_, v_macroStack_319_, v___y_315_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
v___x_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_325_, 0, v___x_320_);
lean_ctor_set(v___x_325_, 1, v___y_323_);
v_tag_326_ = 1;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg___boxed(lean_object* v_msg_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg(v_msg_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
return v_res_335_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(lean_object* v_ref_336_, lean_object* v_msg_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
lean_object* v_toCold_345_; lean_object* v_currRecDepth_346_; lean_object* v_ref_347_; uint16_t v_optionFlags_348_; uint8_t v_suppressElabErrors_349_; uint8_t v_checkDeprecated_350_; uint8_t v_isRecordingDeps_351_; lean_object* v_ref_352_; lean_object* v___x_353_; lean_object* v___y_354_; uint8_t v___y_355_; 
v_toCold_345_ = lean_ctor_get(v___y_342_, 0);
v_currRecDepth_346_ = lean_ctor_get(v___y_342_, 1);
v_ref_347_ = lean_ctor_get(v___y_342_, 2);
v_optionFlags_348_ = lean_ctor_get_uint16(v___y_342_, sizeof(void*)*3);
v_suppressElabErrors_349_ = lean_ctor_get_uint8(v___y_342_, sizeof(void*)*3 + 2);
v_checkDeprecated_350_ = lean_ctor_get_uint8(v___y_342_, sizeof(void*)*3 + 3);
v_isRecordingDeps_351_ = lean_ctor_get_uint8(v___y_342_, sizeof(void*)*3 + 4);
v_ref_352_ = l_Lean_replaceRef(v_ref_336_, v_ref_347_);
lean_inc(v_currRecDepth_346_);
lean_inc_ref(v_toCold_345_);
v___x_353_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_353_, 0, v_toCold_345_);
lean_ctor_set(v___x_353_, 1, v_currRecDepth_346_);
lean_ctor_set(v___x_353_, 2, v_ref_352_);
lean_ctor_set_uint16(v___x_353_, sizeof(void*)*3, v_optionFlags_348_);
lean_ctor_set_uint8(v___x_353_, sizeof(void*)*3 + 2, v_suppressElabErrors_349_);
lean_ctor_set_uint8(v___x_353_, sizeof(void*)*3 + 3, v_checkDeprecated_350_);
lean_ctor_set_uint8(v___x_353_, sizeof(void*)*3 + 4, v_isRecordingDeps_351_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg(v_msg_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___x_353_, v___y_343_);
v___y_354_ = _res.v0;
v___y_355_ = _res.v1;
}
lean_dec_ref_known(v___x_353_, 3);
struct lean_results_1 _res = {v___y_354_, v___y_355_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg___boxed(lean_object* v_ref_356_, lean_object* v_msg_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(v_ref_356_, v_msg_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v_ref_356_);
return v_res_365_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1(void){
_start:
{
lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_367_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__0));
v___x_368_ = l_Lean_stringToMessageData(v___x_367_);
return v___x_368_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3(void){
_start:
{
lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_370_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__2));
v___x_371_ = l_Lean_stringToMessageData(v___x_370_);
return v___x_371_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__4));
v___x_374_ = l_Lean_stringToMessageData(v___x_373_);
return v___x_374_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__6));
v___x_377_ = l_Lean_stringToMessageData(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14(void){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_386_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__13));
v___x_387_ = lean_unsigned_to_nat(6u);
v___x_388_ = lean_unsigned_to_nat(33u);
v___x_389_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__12));
v___x_390_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__11));
v___x_391_ = l_mkPanicMessageWithDecl(v___x_390_, v___x_389_, v___x_388_, v___x_387_, v___x_386_);
return v___x_391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1(lean_object* v___x_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_ref_395_, lean_object* v_xs_396_, lean_object* v_codomain_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_423_ = lean_array_get_size(v_xs_396_);
v___x_424_ = lean_nat_dec_eq(v___x_423_, v___x_392_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; 
lean_dec_ref(v_codomain_397_);
lean_dec_ref(v_xs_396_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
v___x_425_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__14);
return l_panic___at___00Lean_Elab_WF_checkCodomains_spec__1(v___x_425_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
}
else
{
uint8_t v___x_428_; 
v___x_428_ = l_Lean_Expr_hasFVar(v_codomain_397_);
if (v___x_428_ == 0)
{
uint8_t v_tag_429_; 
lean_dec_ref(v_xs_396_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
v_tag_429_ = 0;
struct lean_results_1 _res = {v_codomain_397_, v_tag_429_};
return _res;
}
else
{
size_t v_sz_430_; size_t v___x_431_; lean_object* v___x_432_; uint32_t v___x_433_; uint32_t v___x_434_; uint8_t v___x_435_; 
v_sz_430_ = lean_array_size(v_xs_396_);
v___x_431_ = ((size_t)0ULL);
v___x_432_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_WF_checkCodomains_spec__2(v_sz_430_, v___x_431_, v_xs_396_);
v___x_433_ = l_Lean_Expr_approxDepth(v_codomain_397_);
v___x_434_ = 6;
v___x_435_ = lean_uint32_dec_lt(v___x_433_, v___x_434_);
if (v___x_435_ == 0)
{
lean_object* v___f_436_; lean_object* v___x_437_; 
v___f_436_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_436_, 0, v___x_432_);
v___x_437_ = lean_find_ext_expr(v___f_436_, v_codomain_397_);
lean_dec_ref(v___f_436_);
if (!lean_is_scalar(v___x_437_))
{
lean_dec_ref_known(v___x_437_, 1);
goto v___jp_405_;
}
else
{
uint8_t v_tag_438_; 
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v_codomain_397_, v_tag_438_};
return _res;
}
}
else
{
uint8_t v___x_439_; 
v___x_439_ = l___private_Lean_Expr_0__Lean_Expr_hasAnyVar_visit___at___00Lean_Elab_WF_checkCodomains_spec__4(v___x_432_, v_codomain_397_);
lean_dec_ref(v___x_432_);
if (v___x_439_ == 0)
{
uint8_t v_tag_440_; 
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
v_tag_440_ = 0;
struct lean_results_1 _res = {v_codomain_397_, v_tag_440_};
return _res;
}
else
{
goto v___jp_405_;
}
}
}
}
v___jp_405_:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___y_419_; uint8_t v___y_420_; 
v___x_406_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__1);
v___x_407_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__3);
v___x_408_ = l_Lean_MessageData_ofName(v_a_393_);
v___x_409_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_407_);
lean_ctor_set(v___x_409_, 1, v___x_408_);
v___x_410_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__5);
v___x_411_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_411_, 0, v___x_409_);
lean_ctor_set(v___x_411_, 1, v___x_410_);
v___x_412_ = l_Lean_indentExpr(v_a_394_);
v___x_413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_411_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
v___x_414_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7);
v___x_415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_415_, 0, v___x_413_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
v___x_416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_406_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__10));
v___x_418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(v_ref_395_, v___x_418_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
uint8_t v_tag_421_; 
lean_dec(v___y_419_);
v_tag_421_ = 0;
struct lean_results_1 _res = {v_codomain_397_, v_tag_421_};
return _res;
}
else
{
uint8_t v_tag_422_; 
lean_dec_ref(v_codomain_397_);
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_422_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___boxed(lean_object* v___x_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_ref_444_, lean_object* v_xs_445_, lean_object* v_codomain_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1(v___x_441_, v_a_442_, v_a_443_, v_ref_444_, v_xs_445_, v_codomain_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
lean_dec(v_ref_444_);
lean_dec(v___x_441_);
return v_res_454_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0(void){
_start:
{
lean_object* v___x_455_; 
v___x_455_ = l_Array_instInhabited___redArg();
return v___x_455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8(lean_object* v_fixedParamPerms_456_, lean_object* v_fixedArgs_457_, lean_object* v_as_458_, size_t v_sz_459_, size_t v_i_460_, lean_object* v_b_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
uint8_t v___x_469_; 
v___x_469_ = lean_usize_dec_lt(v_i_460_, v_sz_459_);
if (v___x_469_ == 0)
{
uint8_t v_tag_470_; 
lean_dec_ref(v_fixedArgs_457_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_b_461_, v_tag_470_};
return _res;
}
else
{
lean_object* v_snd_471_; lean_object* v_snd_472_; lean_object* v_snd_473_; lean_object* v_fst_474_; lean_object* v___x_476_; uint8_t v_isShared_477_; uint8_t v_isSharedCheck_608_; 
v_snd_471_ = lean_ctor_get(v_b_461_, 1);
lean_inc(v_snd_471_);
v_snd_472_ = lean_ctor_get(v_snd_471_, 1);
lean_inc(v_snd_472_);
v_snd_473_ = lean_ctor_get(v_snd_472_, 1);
lean_inc(v_snd_473_);
v_fst_474_ = lean_ctor_get(v_b_461_, 0);
v_isSharedCheck_608_ = !lean_is_exclusive(v_b_461_);
if (v_isSharedCheck_608_ == 0)
{
lean_object* v_unused_609_; 
v_unused_609_ = lean_ctor_get(v_b_461_, 1);
lean_dec(v_unused_609_);
v___x_476_ = v_b_461_;
v_isShared_477_ = v_isSharedCheck_608_;
goto v_resetjp_475_;
}
else
{
lean_inc(v_fst_474_);
lean_dec(v_b_461_);
v___x_476_ = lean_box(0);
v_isShared_477_ = v_isSharedCheck_608_;
goto v_resetjp_475_;
}
v_resetjp_475_:
{
lean_object* v_fst_478_; lean_object* v___x_480_; uint8_t v_isShared_481_; uint8_t v_isSharedCheck_606_; 
v_fst_478_ = lean_ctor_get(v_snd_471_, 0);
v_isSharedCheck_606_ = !lean_is_exclusive(v_snd_471_);
if (v_isSharedCheck_606_ == 0)
{
lean_object* v_unused_607_; 
v_unused_607_ = lean_ctor_get(v_snd_471_, 1);
lean_dec(v_unused_607_);
v___x_480_ = v_snd_471_;
v_isShared_481_ = v_isSharedCheck_606_;
goto v_resetjp_479_;
}
else
{
lean_inc(v_fst_478_);
lean_dec(v_snd_471_);
v___x_480_ = lean_box(0);
v_isShared_481_ = v_isSharedCheck_606_;
goto v_resetjp_479_;
}
v_resetjp_479_:
{
lean_object* v_fst_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_604_; 
v_fst_482_ = lean_ctor_get(v_snd_472_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v_snd_472_);
if (v_isSharedCheck_604_ == 0)
{
lean_object* v_unused_605_; 
v_unused_605_ = lean_ctor_get(v_snd_472_, 1);
lean_dec(v_unused_605_);
v___x_484_ = v_snd_472_;
v_isShared_485_ = v_isSharedCheck_604_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_fst_482_);
lean_dec(v_snd_472_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_604_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v_array_486_; lean_object* v_start_487_; lean_object* v_stop_488_; uint8_t v___x_489_; 
v_array_486_ = lean_ctor_get(v_snd_473_, 0);
v_start_487_ = lean_ctor_get(v_snd_473_, 1);
v_stop_488_ = lean_ctor_get(v_snd_473_, 2);
v___x_489_ = lean_nat_dec_lt(v_start_487_, v_stop_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_491_; 
lean_dec_ref(v_fixedArgs_457_);
if (v_isShared_485_ == 0)
{
v___x_491_ = v___x_484_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_499_; 
v_reuseFailAlloc_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_499_, 0, v_fst_482_);
lean_ctor_set(v_reuseFailAlloc_499_, 1, v_snd_473_);
v___x_491_ = v_reuseFailAlloc_499_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
lean_object* v___x_493_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 1, v___x_491_);
v___x_493_ = v___x_480_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_498_; 
v_reuseFailAlloc_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_498_, 0, v_fst_478_);
lean_ctor_set(v_reuseFailAlloc_498_, 1, v___x_491_);
v___x_493_ = v_reuseFailAlloc_498_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___x_495_; 
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 1, v___x_493_);
v___x_495_ = v___x_476_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_fst_474_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v___x_493_);
v___x_495_ = v_reuseFailAlloc_497_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
uint8_t v_tag_496_; 
v_tag_496_ = 0;
struct lean_results_1 _res = {v___x_495_, v_tag_496_};
return _res;
}
}
}
}
else
{
lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_600_; 
lean_inc(v_stop_488_);
lean_inc(v_start_487_);
lean_inc_ref(v_array_486_);
v_isSharedCheck_600_ = !lean_is_exclusive(v_snd_473_);
if (v_isSharedCheck_600_ == 0)
{
lean_object* v_unused_601_; lean_object* v_unused_602_; lean_object* v_unused_603_; 
v_unused_601_ = lean_ctor_get(v_snd_473_, 2);
lean_dec(v_unused_601_);
v_unused_602_ = lean_ctor_get(v_snd_473_, 1);
lean_dec(v_unused_602_);
v_unused_603_ = lean_ctor_get(v_snd_473_, 0);
lean_dec(v_unused_603_);
v___x_501_ = v_snd_473_;
v_isShared_502_ = v_isSharedCheck_600_;
goto v_resetjp_500_;
}
else
{
lean_dec(v_snd_473_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_600_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_array_503_; lean_object* v_start_504_; lean_object* v_stop_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
v_array_503_ = lean_ctor_get(v_fst_482_, 0);
v_start_504_ = lean_ctor_get(v_fst_482_, 1);
v_stop_505_ = lean_ctor_get(v_fst_482_, 2);
v___x_506_ = lean_array_fget(v_array_486_, v_start_487_);
v___x_507_ = lean_unsigned_to_nat(1u);
v___x_508_ = lean_nat_add(v_start_487_, v___x_507_);
lean_dec(v_start_487_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 1, v___x_508_);
v___x_510_ = v___x_501_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_array_486_);
lean_ctor_set(v_reuseFailAlloc_599_, 1, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_599_, 2, v_stop_488_);
v___x_510_ = v_reuseFailAlloc_599_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
uint8_t v___x_511_; 
v___x_511_ = lean_nat_dec_lt(v_start_504_, v_stop_505_);
if (v___x_511_ == 0)
{
lean_object* v___x_513_; 
lean_dec(v___x_506_);
lean_dec_ref(v_fixedArgs_457_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v___x_510_);
v___x_513_ = v___x_484_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v_fst_482_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v___x_510_);
v___x_513_ = v_reuseFailAlloc_521_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_515_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 1, v___x_513_);
v___x_515_ = v___x_480_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_fst_478_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v___x_513_);
v___x_515_ = v_reuseFailAlloc_520_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 1, v___x_515_);
v___x_517_ = v___x_476_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_fst_474_);
lean_ctor_set(v_reuseFailAlloc_519_, 1, v___x_515_);
v___x_517_ = v_reuseFailAlloc_519_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
uint8_t v_tag_518_; 
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
}
}
}
else
{
lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_595_; 
lean_inc(v_stop_505_);
lean_inc(v_start_504_);
lean_inc_ref(v_array_503_);
v_isSharedCheck_595_ = !lean_is_exclusive(v_fst_482_);
if (v_isSharedCheck_595_ == 0)
{
lean_object* v_unused_596_; lean_object* v_unused_597_; lean_object* v_unused_598_; 
v_unused_596_ = lean_ctor_get(v_fst_482_, 2);
lean_dec(v_unused_596_);
v_unused_597_ = lean_ctor_get(v_fst_482_, 1);
lean_dec(v_unused_597_);
v_unused_598_ = lean_ctor_get(v_fst_482_, 0);
lean_dec(v_unused_598_);
v___x_523_ = v_fst_482_;
v_isShared_524_ = v_isSharedCheck_595_;
goto v_resetjp_522_;
}
else
{
lean_dec(v_fst_482_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_595_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v_next_525_; lean_object* v_upperBound_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_530_; 
v_next_525_ = lean_ctor_get(v_fst_478_, 0);
lean_inc(v_next_525_);
v_upperBound_526_ = lean_ctor_get(v_fst_478_, 1);
v___x_527_ = lean_array_fget(v_array_503_, v_start_504_);
v___x_528_ = lean_nat_add(v_start_504_, v___x_507_);
lean_dec(v_start_504_);
if (v_isShared_524_ == 0)
{
lean_ctor_set(v___x_523_, 1, v___x_528_);
v___x_530_ = v___x_523_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_array_503_);
lean_ctor_set(v_reuseFailAlloc_594_, 1, v___x_528_);
lean_ctor_set(v_reuseFailAlloc_594_, 2, v_stop_505_);
v___x_530_ = v_reuseFailAlloc_594_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
if (!lean_is_scalar(v_next_525_))
{
lean_object* v_val_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_593_; 
v_val_542_ = lean_ctor_get(v_next_525_, 0);
v_isSharedCheck_593_ = !lean_is_exclusive(v_next_525_);
if (v_isSharedCheck_593_ == 0)
{
v___x_544_ = v_next_525_;
v_isShared_545_ = v_isSharedCheck_593_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_val_542_);
lean_dec(v_next_525_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_593_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
uint8_t v___x_546_; 
v___x_546_ = lean_nat_dec_lt(v_val_542_, v_upperBound_526_);
if (v___x_546_ == 0)
{
lean_del_object(v___x_544_);
lean_dec(v_val_542_);
lean_dec(v___x_527_);
lean_dec(v___x_506_);
lean_dec_ref(v_fixedArgs_457_);
goto v___jp_531_;
}
else
{
lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_590_; 
lean_inc(v_upperBound_526_);
lean_del_object(v___x_484_);
lean_del_object(v___x_480_);
lean_del_object(v___x_476_);
v_isSharedCheck_590_ = !lean_is_exclusive(v_fst_478_);
if (v_isSharedCheck_590_ == 0)
{
lean_object* v_unused_591_; lean_object* v_unused_592_; 
v_unused_591_ = lean_ctor_get(v_fst_478_, 1);
lean_dec(v_unused_591_);
v_unused_592_ = lean_ctor_get(v_fst_478_, 0);
lean_dec(v_unused_592_);
v___x_548_ = v_fst_478_;
v_isShared_549_ = v_isSharedCheck_590_;
goto v_resetjp_547_;
}
else
{
lean_dec(v_fst_478_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_590_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v_ref_550_; lean_object* v_fn_551_; lean_object* v___x_552_; lean_object* v_a_553_; lean_object* v___x_554_; lean_object* v___x_556_; 
v_ref_550_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_ref_550_);
v_fn_551_ = lean_ctor_get(v___x_506_, 1);
lean_inc_ref(v_fn_551_);
lean_dec(v___x_506_);
v___x_552_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0);
v_a_553_ = lean_array_uget_borrowed(v_as_458_, v_i_460_);
v___x_554_ = lean_nat_add(v_val_542_, v___x_507_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 0, v___x_554_);
v___x_556_ = v___x_544_;
goto v_reusejp_555_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_554_);
v___x_556_ = v_reuseFailAlloc_589_;
goto v_reusejp_555_;
}
v_reusejp_555_:
{
lean_object* v___x_558_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v___x_556_);
v___x_558_ = v___x_548_;
goto v_reusejp_557_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_556_);
lean_ctor_set(v_reuseFailAlloc_588_, 1, v_upperBound_526_);
v___x_558_ = v_reuseFailAlloc_588_;
goto v_reusejp_557_;
}
v_reusejp_557_:
{
lean_object* v___x_559_; 
v___x_559_ = lean_infer_type(v_fn_551_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
if (lean_ptr_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_585_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_585_ == 0)
{
v___x_562_ = v___x_559_;
v_isShared_563_ = v_isSharedCheck_585_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_a_560_);
lean_dec(v___x_559_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_585_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v_perms_564_; lean_object* v___x_565_; lean_object* v___y_566_; uint8_t v___y_567_; 
v_perms_564_ = lean_ctor_get(v_fixedParamPerms_456_, 1);
v___x_565_ = lean_array_get_borrowed(v___x_552_, v_perms_564_, v_val_542_);
lean_dec(v_val_542_);
lean_inc_ref(v_fixedArgs_457_);
lean_inc(v___x_565_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateForall(v___x_565_, v_a_560_, v_fixedArgs_457_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
lean_object* v___f_568_; lean_object* v___x_570_; 
lean_inc(v___y_566_);
lean_inc(v_a_553_);
lean_inc(v___x_527_);
v___f_568_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___boxed), 13, 4);
lean_closure_set(v___f_568_, 0, v___x_527_);
lean_closure_set(v___f_568_, 1, v_a_553_);
lean_closure_set(v___f_568_, 2, v___y_566_);
lean_closure_set(v___f_568_, 3, v_ref_550_);
if (v_isShared_563_ == 0)
{
lean_ctor_set_tag(v___x_562_, 1);
lean_ctor_set(v___x_562_, 0, v___x_527_);
v___x_570_ = v___x_562_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_527_);
v___x_570_ = v_reuseFailAlloc_583_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
uint8_t v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v___x_571_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(v___y_566_, v___x_570_, v___f_568_, v___x_571_, v___x_571_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; size_t v___x_578_; size_t v___x_579_; 
v___x_574_ = lean_array_push(v_fst_474_, v___y_572_);
v___x_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_530_);
lean_ctor_set(v___x_575_, 1, v___x_510_);
v___x_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_558_);
lean_ctor_set(v___x_576_, 1, v___x_575_);
v___x_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_574_);
lean_ctor_set(v___x_577_, 1, v___x_576_);
v___x_578_ = ((size_t)1ULL);
v___x_579_ = lean_usize_add(v_i_460_, v___x_578_);
v_i_460_ = v___x_579_;
v_b_461_ = v___x_577_;
goto _start;
}
else
{
uint8_t v_tag_582_; 
lean_dec_ref(v___x_558_);
lean_dec_ref(v___x_530_);
lean_dec_ref(v___x_510_);
lean_dec(v_fst_474_);
lean_dec_ref(v_fixedArgs_457_);
v_tag_582_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_582_};
return _res;
}
}
}
else
{
uint8_t v_tag_584_; 
lean_del_object(v___x_562_);
lean_dec_ref(v___x_558_);
lean_dec(v_ref_550_);
lean_dec_ref(v___x_530_);
lean_dec(v___x_527_);
lean_dec_ref(v___x_510_);
lean_dec(v_fst_474_);
lean_dec_ref(v_fixedArgs_457_);
v_tag_584_ = 1;
struct lean_results_1 _res = {v___y_566_, v_tag_584_};
return _res;
}
}
}
else
{
lean_object* v_a_586_; uint8_t v_tag_587_; 
lean_dec_ref(v___x_558_);
lean_dec(v_ref_550_);
lean_dec(v_val_542_);
lean_dec_ref(v___x_530_);
lean_dec(v___x_527_);
lean_dec_ref(v___x_510_);
lean_dec(v_fst_474_);
lean_dec_ref(v_fixedArgs_457_);
v_a_586_ = lean_ctor_get(v___x_559_, 0);
lean_inc(v_a_586_);
lean_dec_ref_known(v___x_559_, 1);
v_tag_587_ = 1;
struct lean_results_1 _res = {v_a_586_, v_tag_587_};
return _res;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_527_);
lean_dec(v___x_506_);
lean_dec_ref(v_fixedArgs_457_);
goto v___jp_531_;
}
v___jp_531_:
{
lean_object* v___x_533_; 
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v___x_510_);
lean_ctor_set(v___x_484_, 0, v___x_530_);
v___x_533_ = v___x_484_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v___x_530_);
lean_ctor_set(v_reuseFailAlloc_541_, 1, v___x_510_);
v___x_533_ = v_reuseFailAlloc_541_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
lean_object* v___x_535_; 
if (v_isShared_481_ == 0)
{
lean_ctor_set(v___x_480_, 1, v___x_533_);
v___x_535_ = v___x_480_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_fst_478_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v___x_533_);
v___x_535_ = v_reuseFailAlloc_540_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_537_; 
if (v_isShared_477_ == 0)
{
lean_ctor_set(v___x_476_, 1, v___x_535_);
v___x_537_ = v___x_476_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v_fst_474_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v___x_535_);
v___x_537_ = v_reuseFailAlloc_539_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
uint8_t v_tag_538_; 
v_tag_538_ = 0;
struct lean_results_1 _res = {v___x_537_, v_tag_538_};
return _res;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___boxed(lean_object* v_fixedParamPerms_610_, lean_object* v_fixedArgs_611_, lean_object* v_as_612_, lean_object* v_sz_613_, lean_object* v_i_614_, lean_object* v_b_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
size_t v_sz_boxed_623_; size_t v_i_boxed_624_; lean_object* v_res_625_; 
v_sz_boxed_623_ = lean_unbox_usize(v_sz_613_);
lean_dec(v_sz_613_);
v_i_boxed_624_ = lean_unbox_usize(v_i_614_);
lean_dec(v_i_614_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8(v_fixedParamPerms_610_, v_fixedArgs_611_, v_as_612_, v_sz_boxed_623_, v_i_boxed_624_, v_b_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec_ref(v_as_612_);
lean_dec_ref(v_fixedParamPerms_610_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6(lean_object* v_fixedParamPerms_626_, lean_object* v_fixedArgs_627_, lean_object* v_as_628_, size_t v_sz_629_, size_t v_i_630_, lean_object* v_b_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
uint8_t v___x_639_; 
v___x_639_ = lean_usize_dec_lt(v_i_630_, v_sz_629_);
if (v___x_639_ == 0)
{
uint8_t v_tag_640_; 
lean_dec_ref(v_fixedArgs_627_);
v_tag_640_ = 0;
struct lean_results_1 _res = {v_b_631_, v_tag_640_};
return _res;
}
else
{
lean_object* v_snd_641_; lean_object* v_snd_642_; lean_object* v_snd_643_; lean_object* v_fst_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_778_; 
v_snd_641_ = lean_ctor_get(v_b_631_, 1);
lean_inc(v_snd_641_);
v_snd_642_ = lean_ctor_get(v_snd_641_, 1);
lean_inc(v_snd_642_);
v_snd_643_ = lean_ctor_get(v_snd_642_, 1);
lean_inc(v_snd_643_);
v_fst_644_ = lean_ctor_get(v_b_631_, 0);
v_isSharedCheck_778_ = !lean_is_exclusive(v_b_631_);
if (v_isSharedCheck_778_ == 0)
{
lean_object* v_unused_779_; 
v_unused_779_ = lean_ctor_get(v_b_631_, 1);
lean_dec(v_unused_779_);
v___x_646_ = v_b_631_;
v_isShared_647_ = v_isSharedCheck_778_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_fst_644_);
lean_dec(v_b_631_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_778_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v_fst_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_776_; 
v_fst_648_ = lean_ctor_get(v_snd_641_, 0);
v_isSharedCheck_776_ = !lean_is_exclusive(v_snd_641_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; 
v_unused_777_ = lean_ctor_get(v_snd_641_, 1);
lean_dec(v_unused_777_);
v___x_650_ = v_snd_641_;
v_isShared_651_ = v_isSharedCheck_776_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_fst_648_);
lean_dec(v_snd_641_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_776_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v_fst_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_774_; 
v_fst_652_ = lean_ctor_get(v_snd_642_, 0);
v_isSharedCheck_774_ = !lean_is_exclusive(v_snd_642_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; 
v_unused_775_ = lean_ctor_get(v_snd_642_, 1);
lean_dec(v_unused_775_);
v___x_654_ = v_snd_642_;
v_isShared_655_ = v_isSharedCheck_774_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_fst_652_);
lean_dec(v_snd_642_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_774_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v_array_656_; lean_object* v_start_657_; lean_object* v_stop_658_; uint8_t v___x_659_; 
v_array_656_ = lean_ctor_get(v_snd_643_, 0);
v_start_657_ = lean_ctor_get(v_snd_643_, 1);
v_stop_658_ = lean_ctor_get(v_snd_643_, 2);
v___x_659_ = lean_nat_dec_lt(v_start_657_, v_stop_658_);
if (v___x_659_ == 0)
{
lean_object* v___x_661_; 
lean_dec_ref(v_fixedArgs_627_);
if (v_isShared_655_ == 0)
{
v___x_661_ = v___x_654_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_fst_652_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_snd_643_);
v___x_661_ = v_reuseFailAlloc_669_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
lean_object* v___x_663_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v___x_661_);
v___x_663_ = v___x_650_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v_fst_648_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v___x_661_);
v___x_663_ = v_reuseFailAlloc_668_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
lean_object* v___x_665_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 1, v___x_663_);
v___x_665_ = v___x_646_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_fst_644_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v___x_663_);
v___x_665_ = v_reuseFailAlloc_667_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
uint8_t v_tag_666_; 
v_tag_666_ = 0;
struct lean_results_1 _res = {v___x_665_, v_tag_666_};
return _res;
}
}
}
}
else
{
lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_770_; 
lean_inc(v_stop_658_);
lean_inc(v_start_657_);
lean_inc_ref(v_array_656_);
v_isSharedCheck_770_ = !lean_is_exclusive(v_snd_643_);
if (v_isSharedCheck_770_ == 0)
{
lean_object* v_unused_771_; lean_object* v_unused_772_; lean_object* v_unused_773_; 
v_unused_771_ = lean_ctor_get(v_snd_643_, 2);
lean_dec(v_unused_771_);
v_unused_772_ = lean_ctor_get(v_snd_643_, 1);
lean_dec(v_unused_772_);
v_unused_773_ = lean_ctor_get(v_snd_643_, 0);
lean_dec(v_unused_773_);
v___x_671_ = v_snd_643_;
v_isShared_672_ = v_isSharedCheck_770_;
goto v_resetjp_670_;
}
else
{
lean_dec(v_snd_643_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_770_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v_array_673_; lean_object* v_start_674_; lean_object* v_stop_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_680_; 
v_array_673_ = lean_ctor_get(v_fst_652_, 0);
v_start_674_ = lean_ctor_get(v_fst_652_, 1);
v_stop_675_ = lean_ctor_get(v_fst_652_, 2);
v___x_676_ = lean_array_fget(v_array_656_, v_start_657_);
v___x_677_ = lean_unsigned_to_nat(1u);
v___x_678_ = lean_nat_add(v_start_657_, v___x_677_);
lean_dec(v_start_657_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v___x_678_);
v___x_680_ = v___x_671_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_array_656_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v___x_678_);
lean_ctor_set(v_reuseFailAlloc_769_, 2, v_stop_658_);
v___x_680_ = v_reuseFailAlloc_769_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
uint8_t v___x_681_; 
v___x_681_ = lean_nat_dec_lt(v_start_674_, v_stop_675_);
if (v___x_681_ == 0)
{
lean_object* v___x_683_; 
lean_dec(v___x_676_);
lean_dec_ref(v_fixedArgs_627_);
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v___x_680_);
v___x_683_ = v___x_654_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v_fst_652_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_680_);
v___x_683_ = v_reuseFailAlloc_691_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
lean_object* v___x_685_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v___x_683_);
v___x_685_ = v___x_650_;
goto v_reusejp_684_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_fst_648_);
lean_ctor_set(v_reuseFailAlloc_690_, 1, v___x_683_);
v___x_685_ = v_reuseFailAlloc_690_;
goto v_reusejp_684_;
}
v_reusejp_684_:
{
lean_object* v___x_687_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 1, v___x_685_);
v___x_687_ = v___x_646_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_fst_644_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v___x_685_);
v___x_687_ = v_reuseFailAlloc_689_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
uint8_t v_tag_688_; 
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
return _res;
}
}
}
}
else
{
lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_765_; 
lean_inc(v_stop_675_);
lean_inc(v_start_674_);
lean_inc_ref(v_array_673_);
v_isSharedCheck_765_ = !lean_is_exclusive(v_fst_652_);
if (v_isSharedCheck_765_ == 0)
{
lean_object* v_unused_766_; lean_object* v_unused_767_; lean_object* v_unused_768_; 
v_unused_766_ = lean_ctor_get(v_fst_652_, 2);
lean_dec(v_unused_766_);
v_unused_767_ = lean_ctor_get(v_fst_652_, 1);
lean_dec(v_unused_767_);
v_unused_768_ = lean_ctor_get(v_fst_652_, 0);
lean_dec(v_unused_768_);
v___x_693_ = v_fst_652_;
v_isShared_694_ = v_isSharedCheck_765_;
goto v_resetjp_692_;
}
else
{
lean_dec(v_fst_652_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_765_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v_next_695_; lean_object* v_upperBound_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_700_; 
v_next_695_ = lean_ctor_get(v_fst_648_, 0);
lean_inc(v_next_695_);
v_upperBound_696_ = lean_ctor_get(v_fst_648_, 1);
v___x_697_ = lean_array_fget(v_array_673_, v_start_674_);
v___x_698_ = lean_nat_add(v_start_674_, v___x_677_);
lean_dec(v_start_674_);
if (v_isShared_694_ == 0)
{
lean_ctor_set(v___x_693_, 1, v___x_698_);
v___x_700_ = v___x_693_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_array_673_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_764_, 2, v_stop_675_);
v___x_700_ = v_reuseFailAlloc_764_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
if (!lean_is_scalar(v_next_695_))
{
lean_object* v_val_712_; lean_object* v___x_714_; uint8_t v_isShared_715_; uint8_t v_isSharedCheck_763_; 
v_val_712_ = lean_ctor_get(v_next_695_, 0);
v_isSharedCheck_763_ = !lean_is_exclusive(v_next_695_);
if (v_isSharedCheck_763_ == 0)
{
v___x_714_ = v_next_695_;
v_isShared_715_ = v_isSharedCheck_763_;
goto v_resetjp_713_;
}
else
{
lean_inc(v_val_712_);
lean_dec(v_next_695_);
v___x_714_ = lean_box(0);
v_isShared_715_ = v_isSharedCheck_763_;
goto v_resetjp_713_;
}
v_resetjp_713_:
{
uint8_t v___x_716_; 
v___x_716_ = lean_nat_dec_lt(v_val_712_, v_upperBound_696_);
if (v___x_716_ == 0)
{
lean_del_object(v___x_714_);
lean_dec(v_val_712_);
lean_dec(v___x_697_);
lean_dec(v___x_676_);
lean_dec_ref(v_fixedArgs_627_);
goto v___jp_701_;
}
else
{
lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_760_; 
lean_inc(v_upperBound_696_);
lean_del_object(v___x_654_);
lean_del_object(v___x_650_);
lean_del_object(v___x_646_);
v_isSharedCheck_760_ = !lean_is_exclusive(v_fst_648_);
if (v_isSharedCheck_760_ == 0)
{
lean_object* v_unused_761_; lean_object* v_unused_762_; 
v_unused_761_ = lean_ctor_get(v_fst_648_, 1);
lean_dec(v_unused_761_);
v_unused_762_ = lean_ctor_get(v_fst_648_, 0);
lean_dec(v_unused_762_);
v___x_718_ = v_fst_648_;
v_isShared_719_ = v_isSharedCheck_760_;
goto v_resetjp_717_;
}
else
{
lean_dec(v_fst_648_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_760_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v_ref_720_; lean_object* v_fn_721_; lean_object* v___x_722_; lean_object* v_a_723_; lean_object* v___x_724_; lean_object* v___x_726_; 
v_ref_720_ = lean_ctor_get(v___x_676_, 0);
lean_inc(v_ref_720_);
v_fn_721_ = lean_ctor_get(v___x_676_, 1);
lean_inc_ref(v_fn_721_);
lean_dec(v___x_676_);
v___x_722_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0);
v_a_723_ = lean_array_uget_borrowed(v_as_628_, v_i_630_);
v___x_724_ = lean_nat_add(v_val_712_, v___x_677_);
if (v_isShared_715_ == 0)
{
lean_ctor_set(v___x_714_, 0, v___x_724_);
v___x_726_ = v___x_714_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v___x_724_);
v___x_726_ = v_reuseFailAlloc_759_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
lean_object* v___x_728_; 
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 0, v___x_726_);
v___x_728_ = v___x_718_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v___x_726_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_upperBound_696_);
v___x_728_ = v_reuseFailAlloc_758_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
lean_object* v___x_729_; 
v___x_729_ = lean_infer_type(v_fn_721_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
if (lean_ptr_tag(v___x_729_) == 0)
{
lean_object* v_a_730_; lean_object* v___x_732_; uint8_t v_isShared_733_; uint8_t v_isSharedCheck_755_; 
v_a_730_ = lean_ctor_get(v___x_729_, 0);
v_isSharedCheck_755_ = !lean_is_exclusive(v___x_729_);
if (v_isSharedCheck_755_ == 0)
{
v___x_732_ = v___x_729_;
v_isShared_733_ = v_isSharedCheck_755_;
goto v_resetjp_731_;
}
else
{
lean_inc(v_a_730_);
lean_dec(v___x_729_);
v___x_732_ = lean_box(0);
v_isShared_733_ = v_isSharedCheck_755_;
goto v_resetjp_731_;
}
v_resetjp_731_:
{
lean_object* v_perms_734_; lean_object* v___x_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v_perms_734_ = lean_ctor_get(v_fixedParamPerms_626_, 1);
v___x_735_ = lean_array_get_borrowed(v___x_722_, v_perms_734_, v_val_712_);
lean_dec(v_val_712_);
lean_inc_ref(v_fixedArgs_627_);
lean_inc(v___x_735_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateForall(v___x_735_, v_a_730_, v_fixedArgs_627_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v___f_738_; lean_object* v___x_740_; 
lean_inc(v___y_736_);
lean_inc(v_a_723_);
lean_inc(v___x_697_);
v___f_738_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___boxed), 13, 4);
lean_closure_set(v___f_738_, 0, v___x_697_);
lean_closure_set(v___f_738_, 1, v_a_723_);
lean_closure_set(v___f_738_, 2, v___y_736_);
lean_closure_set(v___f_738_, 3, v_ref_720_);
if (v_isShared_733_ == 0)
{
lean_ctor_set_tag(v___x_732_, 1);
lean_ctor_set(v___x_732_, 0, v___x_697_);
v___x_740_ = v___x_732_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v___x_697_);
v___x_740_ = v_reuseFailAlloc_753_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
uint8_t v___x_741_; lean_object* v___y_742_; uint8_t v___y_743_; 
v___x_741_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_WF_checkCodomains_spec__5___redArg(v___y_736_, v___x_740_, v___f_738_, v___x_741_, v___x_741_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
v___y_742_ = _res.v0;
v___y_743_ = _res.v1;
}
if (v___y_743_ == 0)
{
lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; size_t v___x_748_; size_t v___x_749_; 
v___x_744_ = lean_array_push(v_fst_644_, v___y_742_);
v___x_745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_745_, 0, v___x_700_);
lean_ctor_set(v___x_745_, 1, v___x_680_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v___x_728_);
lean_ctor_set(v___x_746_, 1, v___x_745_);
v___x_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_747_, 0, v___x_744_);
lean_ctor_set(v___x_747_, 1, v___x_746_);
v___x_748_ = ((size_t)1ULL);
v___x_749_ = lean_usize_add(v_i_630_, v___x_748_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8(v_fixedParamPerms_626_, v_fixedArgs_627_, v_as_628_, v_sz_629_, v___x_749_, v___x_747_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_, v___y_637_);
}
else
{
uint8_t v_tag_752_; 
lean_dec_ref(v___x_728_);
lean_dec_ref(v___x_700_);
lean_dec_ref(v___x_680_);
lean_dec(v_fst_644_);
lean_dec_ref(v_fixedArgs_627_);
v_tag_752_ = 1;
struct lean_results_1 _res = {v___y_742_, v_tag_752_};
return _res;
}
}
}
else
{
uint8_t v_tag_754_; 
lean_del_object(v___x_732_);
lean_dec_ref(v___x_728_);
lean_dec(v_ref_720_);
lean_dec_ref(v___x_700_);
lean_dec(v___x_697_);
lean_dec_ref(v___x_680_);
lean_dec(v_fst_644_);
lean_dec_ref(v_fixedArgs_627_);
v_tag_754_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_754_};
return _res;
}
}
}
else
{
lean_object* v_a_756_; uint8_t v_tag_757_; 
lean_dec_ref(v___x_728_);
lean_dec(v_ref_720_);
lean_dec(v_val_712_);
lean_dec_ref(v___x_700_);
lean_dec(v___x_697_);
lean_dec_ref(v___x_680_);
lean_dec(v_fst_644_);
lean_dec_ref(v_fixedArgs_627_);
v_a_756_ = lean_ctor_get(v___x_729_, 0);
lean_inc(v_a_756_);
lean_dec_ref_known(v___x_729_, 1);
v_tag_757_ = 1;
struct lean_results_1 _res = {v_a_756_, v_tag_757_};
return _res;
}
}
}
}
}
}
}
else
{
lean_dec(v___x_697_);
lean_dec(v___x_676_);
lean_dec_ref(v_fixedArgs_627_);
goto v___jp_701_;
}
v___jp_701_:
{
lean_object* v___x_703_; 
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 1, v___x_680_);
lean_ctor_set(v___x_654_, 0, v___x_700_);
v___x_703_ = v___x_654_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_711_, 1, v___x_680_);
v___x_703_ = v_reuseFailAlloc_711_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_705_; 
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v___x_703_);
v___x_705_ = v___x_650_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_fst_648_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___x_703_);
v___x_705_ = v_reuseFailAlloc_710_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
lean_object* v___x_707_; 
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 1, v___x_705_);
v___x_707_ = v___x_646_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_709_; 
v_reuseFailAlloc_709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_709_, 0, v_fst_644_);
lean_ctor_set(v_reuseFailAlloc_709_, 1, v___x_705_);
v___x_707_ = v_reuseFailAlloc_709_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
uint8_t v_tag_708_; 
v_tag_708_ = 0;
struct lean_results_1 _res = {v___x_707_, v_tag_708_};
return _res;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___boxed(lean_object* v_fixedParamPerms_780_, lean_object* v_fixedArgs_781_, lean_object* v_as_782_, lean_object* v_sz_783_, lean_object* v_i_784_, lean_object* v_b_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
size_t v_sz_boxed_793_; size_t v_i_boxed_794_; lean_object* v_res_795_; 
v_sz_boxed_793_ = lean_unbox_usize(v_sz_783_);
lean_dec(v_sz_783_);
v_i_boxed_794_ = lean_unbox_usize(v_i_784_);
lean_dec(v_i_784_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6(v_fixedParamPerms_780_, v_fixedArgs_781_, v_as_782_, v_sz_boxed_793_, v_i_boxed_794_, v_b_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec_ref(v_as_782_);
lean_dec_ref(v_fixedParamPerms_780_);
return v_res_795_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_797_; lean_object* v___x_798_; 
v___x_797_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__0));
v___x_798_ = l_Lean_stringToMessageData(v___x_797_);
return v___x_798_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_800_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__2));
v___x_801_ = l_Lean_stringToMessageData(v___x_800_);
return v___x_801_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__4));
v___x_804_ = l_Lean_stringToMessageData(v___x_803_);
return v___x_804_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_806_; lean_object* v___x_807_; 
v___x_806_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__6));
v___x_807_ = l_Lean_stringToMessageData(v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg(lean_object* v_upperBound_808_, lean_object* v___x_809_, lean_object* v___x_810_, lean_object* v_termMeasures_811_, lean_object* v_names_812_, lean_object* v_a_813_, lean_object* v_b_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
lean_object* v_a_823_; uint8_t v___x_828_; 
v___x_828_ = lean_nat_dec_lt(v_a_813_, v_upperBound_808_);
if (v___x_828_ == 0)
{
uint8_t v_tag_829_; 
lean_dec(v_a_813_);
lean_dec_ref(v___x_810_);
v_tag_829_ = 0;
struct lean_results_1 _res = {v_b_814_, v_tag_829_};
return _res;
}
else
{
lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___y_835_; uint8_t v___y_836_; 
v___x_830_ = l_Lean_Elab_instInhabitedTerminationMeasure_default;
v___x_831_ = lean_box(0);
v___x_832_ = lean_unsigned_to_nat(0u);
v___x_833_ = lean_box(0);
v___x_834_ = lean_array_fget_borrowed(v___x_809_, v_a_813_);
lean_inc(v___x_834_);
lean_inc_ref(v___x_810_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v___x_810_, v___x_834_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
uint8_t v___x_837_; 
v___x_837_ = lean_unbox(v___y_835_);
lean_dec(v___y_835_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; lean_object* v_ref_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___y_863_; uint8_t v___y_864_; 
v___x_838_ = lean_array_get_borrowed(v___x_830_, v_termMeasures_811_, v_a_813_);
v_ref_839_ = lean_ctor_get(v___x_838_, 0);
v___x_840_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__1);
v___x_841_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__3);
v___x_842_ = lean_array_get_borrowed(v___x_831_, v_names_812_, v___x_832_);
lean_inc(v___x_842_);
v___x_843_ = l_Lean_MessageData_ofName(v___x_842_);
v___x_844_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_844_, 0, v___x_841_);
lean_ctor_set(v___x_844_, 1, v___x_843_);
v___x_845_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__5);
v___x_846_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
v___x_847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_847_, 0, v___x_840_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
lean_inc_ref(v___x_810_);
v___x_848_ = l_Lean_indentExpr(v___x_810_);
v___x_849_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__7);
v___x_850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_850_, 0, v___x_848_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
v___x_851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_851_, 0, v___x_847_);
lean_ctor_set(v___x_851_, 1, v___x_850_);
v___x_852_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___closed__7);
v___x_853_ = lean_array_get_borrowed(v___x_831_, v_names_812_, v_a_813_);
lean_inc(v___x_853_);
v___x_854_ = l_Lean_MessageData_ofName(v___x_853_);
v___x_855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_855_, 0, v___x_852_);
lean_ctor_set(v___x_855_, 1, v___x_854_);
v___x_856_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
lean_ctor_set(v___x_856_, 1, v___x_845_);
lean_inc(v___x_834_);
v___x_857_ = l_Lean_indentExpr(v___x_834_);
v___x_858_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_858_, 0, v___x_856_);
lean_ctor_set(v___x_858_, 1, v___x_857_);
v___x_859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_859_, 0, v___x_858_);
lean_ctor_set(v___x_859_, 1, v___x_849_);
v___x_860_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_860_, 0, v___x_851_);
lean_ctor_set(v___x_860_, 1, v___x_859_);
v___x_861_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6___lam__1___closed__10));
v___x_862_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_862_, 0, v___x_860_);
lean_ctor_set(v___x_862_, 1, v___x_861_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(v_ref_839_, v___x_862_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v___y_863_ = _res.v0;
v___y_864_ = _res.v1;
}
if (v___y_864_ == 0)
{
lean_dec(v___y_863_);
v_a_823_ = v___x_833_;
goto v___jp_822_;
}
else
{
lean_dec(v_a_813_);
lean_dec_ref(v___x_810_);
struct lean_results_1 _res = {v___y_863_, v___y_864_};
return _res;
}
}
else
{
v_a_823_ = v___x_833_;
goto v___jp_822_;
}
}
else
{
uint8_t v_tag_865_; 
lean_dec(v_a_813_);
lean_dec_ref(v___x_810_);
v_tag_865_ = 1;
struct lean_results_1 _res = {v___y_835_, v_tag_865_};
return _res;
}
}
v___jp_822_:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = lean_unsigned_to_nat(1u);
v___x_825_ = lean_nat_add(v_a_813_, v___x_824_);
lean_dec(v_a_813_);
v_a_813_ = v___x_825_;
v_b_814_ = v_a_823_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg___boxed(lean_object* v_upperBound_866_, lean_object* v___x_867_, lean_object* v___x_868_, lean_object* v_termMeasures_869_, lean_object* v_names_870_, lean_object* v_a_871_, lean_object* v_b_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg(v_upperBound_866_, v___x_867_, v___x_868_, v_termMeasures_869_, v_names_870_, v_a_871_, v_b_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec_ref(v_names_870_);
lean_dec_ref(v_termMeasures_869_);
lean_dec_ref(v___x_867_);
lean_dec(v_upperBound_866_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_checkCodomains(lean_object* v_names_885_, lean_object* v_fixedParamPerms_886_, lean_object* v_fixedArgs_887_, lean_object* v_arities_888_, lean_object* v_termMeasures_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_){
_start:
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v_codomains_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; size_t v_sz_910_; size_t v___x_911_; lean_object* v___y_912_; uint8_t v___y_913_; 
v___x_897_ = l_Lean_instInhabitedExpr;
v___x_898_ = lean_unsigned_to_nat(0u);
v_codomains_899_ = ((lean_object*)(l_Lean_Elab_WF_checkCodomains___closed__0));
v___x_900_ = lean_array_get_size(v_names_885_);
v___x_901_ = ((lean_object*)(l_Lean_Elab_WF_checkCodomains___closed__1));
v___x_902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_901_);
lean_ctor_set(v___x_902_, 1, v___x_900_);
v___x_903_ = lean_array_get_size(v_arities_888_);
v___x_904_ = l_Array_toSubarray___redArg(v_arities_888_, v___x_898_, v___x_903_);
v___x_905_ = lean_array_get_size(v_termMeasures_889_);
lean_inc_ref(v_termMeasures_889_);
v___x_906_ = l_Array_toSubarray___redArg(v_termMeasures_889_, v___x_898_, v___x_905_);
v___x_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_907_, 0, v___x_904_);
lean_ctor_set(v___x_907_, 1, v___x_906_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_902_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_909_, 0, v_codomains_899_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v_sz_910_ = lean_array_size(v_names_885_);
v___x_911_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6(v_fixedParamPerms_886_, v_fixedArgs_887_, v_names_885_, v_sz_910_, v___x_911_, v___x_909_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
if (v___y_913_ == 0)
{
lean_object* v_fst_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
v_fst_914_ = lean_ctor_get(v___y_912_, 0);
lean_inc(v_fst_914_);
lean_dec(v___y_912_);
v___x_915_ = lean_unsigned_to_nat(1u);
v___x_916_ = lean_array_get_size(v_fst_914_);
v___x_917_ = lean_array_get(v___x_897_, v_fst_914_, v___x_898_);
v___x_918_ = lean_box(0);
lean_inc(v___x_917_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg(v___x_916_, v_fst_914_, v___x_917_, v_termMeasures_889_, v_names_885_, v___x_915_, v___x_918_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
lean_dec_ref(v_termMeasures_889_);
lean_dec(v_fst_914_);
if (v___y_920_ == 0)
{
uint8_t v_tag_921_; 
lean_dec(v___y_919_);
v_tag_921_ = 0;
struct lean_results_1 _res = {v___x_917_, v_tag_921_};
return _res;
}
else
{
uint8_t v_tag_922_; 
lean_dec(v___x_917_);
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_922_};
return _res;
}
}
else
{
uint8_t v_tag_923_; 
lean_dec_ref(v_termMeasures_889_);
v_tag_923_ = 1;
struct lean_results_1 _res = {v___y_912_, v_tag_923_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_checkCodomains___boxed(lean_object* v_names_924_, lean_object* v_fixedParamPerms_925_, lean_object* v_fixedArgs_926_, lean_object* v_arities_927_, lean_object* v_termMeasures_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_, lean_object* v_a_935_){
_start:
{
lean_object* v_res_936_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_checkCodomains(v_names_924_, v_fixedParamPerms_925_, v_fixedArgs_926_, v_arities_927_, v_termMeasures_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_, v_a_934_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v_a_934_);
lean_dec_ref(v_a_933_);
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec_ref(v_fixedParamPerms_925_);
lean_dec_ref(v_names_924_);
return v_res_936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0(lean_object* v_00_u03b1_937_, lean_object* v_ref_938_, lean_object* v_msg_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___redArg(v_ref_938_, v_msg_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0___boxed(lean_object* v_00_u03b1_949_, lean_object* v_ref_950_, lean_object* v_msg_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v_res_959_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0(v_00_u03b1_949_, v_ref_950_, v_msg_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
v_res_959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_959_, 0, _res.v0);
}
lean_dec(v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec(v_ref_950_);
return v_res_959_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7(lean_object* v_upperBound_960_, lean_object* v___x_961_, lean_object* v___x_962_, lean_object* v_termMeasures_963_, lean_object* v_names_964_, lean_object* v_inst_965_, lean_object* v_R_966_, lean_object* v_a_967_, lean_object* v_b_968_, lean_object* v_c_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___redArg(v_upperBound_960_, v___x_961_, v___x_962_, v_termMeasures_963_, v_names_964_, v_a_967_, v_b_968_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7___boxed(lean_object** _args){
lean_object* v_upperBound_979_ = _args[0];
lean_object* v___x_980_ = _args[1];
lean_object* v___x_981_ = _args[2];
lean_object* v_termMeasures_982_ = _args[3];
lean_object* v_names_983_ = _args[4];
lean_object* v_inst_984_ = _args[5];
lean_object* v_R_985_ = _args[6];
lean_object* v_a_986_ = _args[7];
lean_object* v_b_987_ = _args[8];
lean_object* v_c_988_ = _args[9];
lean_object* v___y_989_ = _args[10];
lean_object* v___y_990_ = _args[11];
lean_object* v___y_991_ = _args[12];
lean_object* v___y_992_ = _args[13];
lean_object* v___y_993_ = _args[14];
lean_object* v___y_994_ = _args[15];
lean_object* v___y_995_ = _args[16];
_start:
{
lean_object* v_res_996_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_WF_checkCodomains_spec__7(v_upperBound_979_, v___x_980_, v___x_981_, v_termMeasures_982_, v_names_983_, v_inst_984_, v_R_985_, v_a_986_, v_b_987_, v_c_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_);
v_res_996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_996_, 0, _res.v0);
}
lean_dec(v___y_994_);
lean_dec_ref(v___y_993_);
lean_dec(v___y_992_);
lean_dec_ref(v___y_991_);
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec_ref(v_names_983_);
lean_dec_ref(v_termMeasures_982_);
lean_dec_ref(v___x_980_);
lean_dec(v_upperBound_979_);
return v_res_996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0(lean_object* v_00_u03b1_997_, lean_object* v_msg_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___redArg(v_msg_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1008_, lean_object* v_msg_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
lean_object* v_res_1017_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0(v_00_u03b1_1008_, v_msg_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v___y_1015_);
lean_dec_ref(v___y_1014_);
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
return v_res_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4(lean_object* v_msgData_1018_, lean_object* v_macroStack_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___redArg(v_msgData_1018_, v_macroStack_1019_, v___y_1024_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4___boxed(lean_object* v_msgData_1029_, lean_object* v_macroStack_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_WF_checkCodomains_spec__0_spec__0_spec__4(v_msgData_1029_, v_macroStack_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
return v_res_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg(lean_object* v_e_1039_, lean_object* v___y_1040_){
_start:
{
uint8_t v___x_1042_; 
v___x_1042_ = l_Lean_Expr_hasMVar(v_e_1039_);
if (v___x_1042_ == 0)
{
uint8_t v_tag_1043_; 
v_tag_1043_ = 0;
struct lean_results_1 _res = {v_e_1039_, v_tag_1043_};
return _res;
}
else
{
lean_object* v___x_1044_; lean_object* v_mctx_1045_; lean_object* v___x_1046_; lean_object* v_fst_1047_; lean_object* v_snd_1048_; lean_object* v___x_1049_; lean_object* v_cache_1050_; lean_object* v_zetaDeltaFVarIds_1051_; lean_object* v_postponed_1052_; lean_object* v_diag_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1062_; 
v___x_1044_ = lean_st_ref_get(v___y_1040_);
v_mctx_1045_ = lean_ctor_get(v___x_1044_, 0);
lean_inc_ref(v_mctx_1045_);
lean_dec(v___x_1044_);
v___x_1046_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1039_, v_mctx_1045_);
v_fst_1047_ = lean_ctor_get(v___x_1046_, 0);
lean_inc(v_fst_1047_);
v_snd_1048_ = lean_ctor_get(v___x_1046_, 1);
lean_inc(v_snd_1048_);
lean_dec_ref(v___x_1046_);
v___x_1049_ = lean_st_ref_take(v___y_1040_);
v_cache_1050_ = lean_ctor_get(v___x_1049_, 1);
v_zetaDeltaFVarIds_1051_ = lean_ctor_get(v___x_1049_, 2);
v_postponed_1052_ = lean_ctor_get(v___x_1049_, 3);
v_diag_1053_ = lean_ctor_get(v___x_1049_, 4);
v_isSharedCheck_1062_ = !lean_is_exclusive(v___x_1049_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v___x_1049_, 0);
lean_dec(v_unused_1063_);
v___x_1055_ = v___x_1049_;
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_diag_1053_);
lean_inc(v_postponed_1052_);
lean_inc(v_zetaDeltaFVarIds_1051_);
lean_inc(v_cache_1050_);
lean_dec(v___x_1049_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1062_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1058_; 
if (v_isShared_1056_ == 0)
{
lean_ctor_set(v___x_1055_, 0, v_snd_1048_);
v___x_1058_ = v___x_1055_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_snd_1048_);
lean_ctor_set(v_reuseFailAlloc_1061_, 1, v_cache_1050_);
lean_ctor_set(v_reuseFailAlloc_1061_, 2, v_zetaDeltaFVarIds_1051_);
lean_ctor_set(v_reuseFailAlloc_1061_, 3, v_postponed_1052_);
lean_ctor_set(v_reuseFailAlloc_1061_, 4, v_diag_1053_);
v___x_1058_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; uint8_t v_tag_1060_; 
v___x_1059_ = lean_st_ref_put(v___y_1040_, v___x_1058_);
v_tag_1060_ = 0;
struct lean_results_1 _res = {v_fst_1047_, v_tag_1060_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg___boxed(lean_object* v_e_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v_res_1067_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg(v_e_1064_, v___y_1065_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v___y_1065_);
return v_res_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1(lean_object* v_e_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg(v_e_1068_, v___y_1072_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___boxed(lean_object* v_e_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_res_1086_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1(v_e_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1086_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec_ref(v___y_1079_);
return v_res_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg(lean_object* v_fixedParamPerms_1087_, lean_object* v_fixedArgs_1088_, size_t v_sz_1089_, size_t v_i_1090_, lean_object* v_bs_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
uint8_t v___x_1097_; 
v___x_1097_ = lean_usize_dec_lt(v_i_1090_, v_sz_1089_);
if (v___x_1097_ == 0)
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_fixedArgs_1088_);
v_tag_1098_ = 0;
struct lean_results_1 _res = {v_bs_1091_, v_tag_1098_};
return _res;
}
else
{
lean_object* v_v_1099_; lean_object* v_perms_1100_; lean_object* v_fn_1101_; lean_object* v___x_1102_; lean_object* v_bs_x27_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; 
v_v_1099_ = lean_array_uget_borrowed(v_bs_1091_, v_i_1090_);
v_perms_1100_ = lean_ctor_get(v_fixedParamPerms_1087_, 1);
v_fn_1101_ = lean_ctor_get(v_v_1099_, 1);
lean_inc_ref(v_fn_1101_);
v___x_1102_ = lean_unsigned_to_nat(0u);
v_bs_x27_1103_ = lean_array_uset(v_bs_1091_, v_i_1090_, v___x_1102_);
v___x_1104_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_WF_checkCodomains_spec__6_spec__8___closed__0);
v___x_1105_ = lean_usize_to_nat(v_i_1090_);
v___x_1106_ = lean_array_get_borrowed(v___x_1104_, v_perms_1100_, v___x_1105_);
lean_dec(v___x_1105_);
lean_inc_ref(v_fixedArgs_1088_);
lean_inc(v___x_1106_);
{
struct lean_results_1 _res = l_Lean_Elab_FixedParamPerm_instantiateLambda(v___x_1106_, v_fn_1101_, v_fixedArgs_1088_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
size_t v___x_1109_; size_t v___x_1110_; lean_object* v___x_1111_; 
v___x_1109_ = ((size_t)1ULL);
v___x_1110_ = lean_usize_add(v_i_1090_, v___x_1109_);
v___x_1111_ = lean_array_uset(v_bs_x27_1103_, v_i_1090_, v___y_1107_);
v_i_1090_ = v___x_1110_;
v_bs_1091_ = v___x_1111_;
goto _start;
}
else
{
uint8_t v_tag_1114_; 
lean_dec_ref(v_bs_x27_1103_);
lean_dec_ref(v_fixedArgs_1088_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1107_, v_tag_1114_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg___boxed(lean_object* v_fixedParamPerms_1115_, lean_object* v_fixedArgs_1116_, lean_object* v_sz_1117_, lean_object* v_i_1118_, lean_object* v_bs_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
size_t v_sz_boxed_1125_; size_t v_i_boxed_1126_; lean_object* v_res_1127_; 
v_sz_boxed_1125_ = lean_unbox_usize(v_sz_1117_);
lean_dec(v_sz_1117_);
v_i_boxed_1126_ = lean_unbox_usize(v_i_1118_);
lean_dec(v_i_1118_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg(v_fixedParamPerms_1115_, v_fixedArgs_1116_, v_sz_boxed_1125_, v_i_boxed_1126_, v_bs_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec_ref(v_fixedParamPerms_1115_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel___redArg___lam__0(lean_object* v_argType_1135_, lean_object* v_argsPacker_1136_, lean_object* v_declNames_1137_, lean_object* v_fixedParamPerms_1138_, lean_object* v_fixedArgs_1139_, lean_object* v_termMeasures_1140_, lean_object* v_k_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v___y_1149_; uint8_t v___y_1150_; 
lean_inc_ref(v_argType_1135_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_argType_1135_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1149_ = _res.v0;
v___y_1150_ = _res.v1;
}
if (v___y_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___y_1152_; uint8_t v___y_1153_; 
lean_inc_ref(v_argsPacker_1136_);
v___x_1151_ = l_Lean_Meta_ArgsPacker_arities(v_argsPacker_1136_);
lean_inc_ref(v_termMeasures_1140_);
lean_inc_ref(v_fixedArgs_1139_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_checkCodomains(v_declNames_1137_, v_fixedParamPerms_1138_, v_fixedArgs_1139_, v___x_1151_, v_termMeasures_1140_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1152_ = _res.v0;
v___y_1153_ = _res.v1;
}
if (v___y_1153_ == 0)
{
lean_object* v___y_1154_; uint8_t v___y_1155_; 
lean_inc(v___y_1152_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_1152_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
size_t v_sz_1156_; size_t v___x_1157_; lean_object* v___y_1158_; uint8_t v___y_1159_; 
v_sz_1156_ = lean_array_size(v_termMeasures_1140_);
v___x_1157_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg(v_fixedParamPerms_1138_, v_fixedArgs_1139_, v_sz_1156_, v___x_1157_, v_termMeasures_1140_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1158_ = _res.v0;
v___y_1159_ = _res.v1;
}
if (v___y_1159_ == 0)
{
lean_object* v___y_1160_; uint8_t v___y_1161_; 
{
struct lean_results_1 _res = l_Lean_Meta_ArgsPacker_uncurryND(v_argsPacker_1136_, v___y_1158_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
lean_dec(v___y_1158_);
lean_dec_ref(v_argsPacker_1136_);
if (v___y_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___y_1168_; uint8_t v___y_1169_; 
v___x_1162_ = ((lean_object*)(l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__1));
v___x_1163_ = lean_box(0);
v___x_1164_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1164_, 0, v___y_1154_);
lean_ctor_set(v___x_1164_, 1, v___x_1163_);
lean_inc_ref(v___x_1164_);
v___x_1165_ = l_Lean_Expr_const___override(v___x_1162_, v___x_1164_);
lean_inc(v___y_1152_);
v___x_1166_ = l_Lean_Expr_app___override(v___x_1165_, v___y_1152_);
v___x_1167_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___x_1166_, v___x_1167_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1168_ = _res.v0;
v___y_1169_ = _res.v1;
}
if (v___y_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; lean_object* v___x_1176_; 
v___x_1170_ = ((lean_object*)(l_Lean_Elab_WF_elabWFRel___redArg___lam__0___closed__3));
v___x_1171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___y_1149_);
lean_ctor_set(v___x_1171_, 1, v___x_1164_);
v___x_1172_ = l_Lean_Expr_const___override(v___x_1170_, v___x_1171_);
v___x_1173_ = l_Lean_mkApp4(v___x_1172_, v_argType_1135_, v___y_1152_, v___y_1160_, v___y_1168_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_WF_elabWFRel_spec__1___redArg(v___x_1173_, v___y_1145_);
v___y_1174_ = _res.v0;
v___y_1175_ = _res.v1;
}
v___x_1176_ = lean_apply_8(v_k_1141_, v___y_1174_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1176_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1176_);
lean_dec_ref(v___x_1176_);
return _res;
}
else
{
uint8_t v_tag_1177_; 
lean_dec_ref_known(v___x_1164_, 2);
lean_dec(v___y_1160_);
lean_dec(v___y_1152_);
lean_dec(v___y_1149_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_argType_1135_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1168_, v_tag_1177_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
lean_dec(v___y_1154_);
lean_dec(v___y_1152_);
lean_dec(v___y_1149_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_argType_1135_);
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1178_};
return _res;
}
}
else
{
uint8_t v_tag_1179_; 
lean_dec(v___y_1154_);
lean_dec(v___y_1152_);
lean_dec(v___y_1149_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_argsPacker_1136_);
lean_dec_ref(v_argType_1135_);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v___y_1158_, v_tag_1179_};
return _res;
}
}
else
{
uint8_t v_tag_1180_; 
lean_dec(v___y_1152_);
lean_dec(v___y_1149_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_termMeasures_1140_);
lean_dec_ref(v_fixedArgs_1139_);
lean_dec_ref(v_argsPacker_1136_);
lean_dec_ref(v_argType_1135_);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1180_};
return _res;
}
}
else
{
uint8_t v_tag_1181_; 
lean_dec(v___y_1149_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_termMeasures_1140_);
lean_dec_ref(v_fixedArgs_1139_);
lean_dec_ref(v_argsPacker_1136_);
lean_dec_ref(v_argType_1135_);
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1152_, v_tag_1181_};
return _res;
}
}
else
{
uint8_t v_tag_1182_; 
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_k_1141_);
lean_dec_ref(v_termMeasures_1140_);
lean_dec_ref(v_fixedArgs_1139_);
lean_dec_ref(v_argsPacker_1136_);
lean_dec_ref(v_argType_1135_);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___y_1149_, v_tag_1182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___redArg___lam__0___boxed(lean_object* v_argType_1183_, lean_object* v_argsPacker_1184_, lean_object* v_declNames_1185_, lean_object* v_fixedParamPerms_1186_, lean_object* v_fixedArgs_1187_, lean_object* v_termMeasures_1188_, lean_object* v_k_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_){
_start:
{
lean_object* v_res_1197_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_elabWFRel___redArg___lam__0(v_argType_1183_, v_argsPacker_1184_, v_declNames_1185_, v_fixedParamPerms_1186_, v_fixedArgs_1187_, v_termMeasures_1188_, v_k_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_);
v_res_1197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1197_, 0, _res.v0);
}
lean_dec_ref(v_fixedParamPerms_1186_);
lean_dec_ref(v_declNames_1185_);
return v_res_1197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel___redArg(lean_object* v_declNames_1198_, lean_object* v_unaryPreDefName_1199_, lean_object* v_fixedParamPerms_1200_, lean_object* v_fixedArgs_1201_, lean_object* v_argsPacker_1202_, lean_object* v_argType_1203_, lean_object* v_termMeasures_1204_, lean_object* v_k_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v___f_1213_; 
v___f_1213_ = lean_alloc_closure((void*)(l_Lean_Elab_WF_elabWFRel___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1213_, 0, v_argType_1203_);
lean_closure_set(v___f_1213_, 1, v_argsPacker_1202_);
lean_closure_set(v___f_1213_, 2, v_declNames_1198_);
lean_closure_set(v___f_1213_, 3, v_fixedParamPerms_1200_);
lean_closure_set(v___f_1213_, 4, v_fixedArgs_1201_);
lean_closure_set(v___f_1213_, 5, v_termMeasures_1204_);
lean_closure_set(v___f_1213_, 6, v_k_1205_);
return l_Lean_Elab_Term_withDeclName___redArg(v_unaryPreDefName_1199_, v___f_1213_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___redArg___boxed(lean_object* v_declNames_1216_, lean_object* v_unaryPreDefName_1217_, lean_object* v_fixedParamPerms_1218_, lean_object* v_fixedArgs_1219_, lean_object* v_argsPacker_1220_, lean_object* v_argType_1221_, lean_object* v_termMeasures_1222_, lean_object* v_k_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_){
_start:
{
lean_object* v_res_1231_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_elabWFRel___redArg(v_declNames_1216_, v_unaryPreDefName_1217_, v_fixedParamPerms_1218_, v_fixedArgs_1219_, v_argsPacker_1220_, v_argType_1221_, v_termMeasures_1222_, v_k_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_);
v_res_1231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1231_, 0, _res.v0);
}
lean_dec(v_a_1229_);
lean_dec_ref(v_a_1228_);
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
return v_res_1231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_WF_elabWFRel(lean_object* v_00_u03b1_1232_, lean_object* v_declNames_1233_, lean_object* v_unaryPreDefName_1234_, lean_object* v_fixedParamPerms_1235_, lean_object* v_fixedArgs_1236_, lean_object* v_argsPacker_1237_, lean_object* v_argType_1238_, lean_object* v_termMeasures_1239_, lean_object* v_k_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_){
_start:
{
return l_Lean_Elab_WF_elabWFRel___redArg(v_declNames_1233_, v_unaryPreDefName_1234_, v_fixedParamPerms_1235_, v_fixedArgs_1236_, v_argsPacker_1237_, v_argType_1238_, v_termMeasures_1239_, v_k_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_WF_elabWFRel___boxed(lean_object* v_00_u03b1_1250_, lean_object* v_declNames_1251_, lean_object* v_unaryPreDefName_1252_, lean_object* v_fixedParamPerms_1253_, lean_object* v_fixedArgs_1254_, lean_object* v_argsPacker_1255_, lean_object* v_argType_1256_, lean_object* v_termMeasures_1257_, lean_object* v_k_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_){
_start:
{
lean_object* v_res_1266_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_elabWFRel(v_00_u03b1_1250_, v_declNames_1251_, v_unaryPreDefName_1252_, v_fixedParamPerms_1253_, v_fixedArgs_1254_, v_argsPacker_1255_, v_argType_1256_, v_termMeasures_1257_, v_k_1258_, v_a_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec(v_a_1264_);
lean_dec_ref(v_a_1263_);
lean_dec(v_a_1262_);
lean_dec_ref(v_a_1261_);
lean_dec(v_a_1260_);
lean_dec_ref(v_a_1259_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0(lean_object* v_fixedParamPerms_1267_, lean_object* v_fixedArgs_1268_, lean_object* v_as_1269_, size_t v_sz_1270_, size_t v_i_1271_, lean_object* v_bs_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___redArg(v_fixedParamPerms_1267_, v_fixedArgs_1268_, v_sz_1270_, v_i_1271_, v_bs_1272_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0___boxed(lean_object* v_fixedParamPerms_1282_, lean_object* v_fixedArgs_1283_, lean_object* v_as_1284_, lean_object* v_sz_1285_, lean_object* v_i_1286_, lean_object* v_bs_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
size_t v_sz_boxed_1295_; size_t v_i_boxed_1296_; lean_object* v_res_1297_; 
v_sz_boxed_1295_ = lean_unbox_usize(v_sz_1285_);
lean_dec(v_sz_1285_);
v_i_boxed_1296_ = lean_unbox_usize(v_i_1286_);
lean_dec(v_i_1286_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_WF_elabWFRel_spec__0(v_fixedParamPerms_1282_, v_fixedArgs_1283_, v_as_1284_, v_sz_boxed_1295_, v_i_boxed_1296_, v_bs_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec_ref(v_as_1284_);
lean_dec_ref(v_fixedParamPerms_1282_);
return v_res_1297_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Rename(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_TerminationMeasure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Rel(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Rename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_TerminationMeasure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_Rel(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Rename(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_TerminationMeasure(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_FixedParams(uint8_t builtin);
lean_object* initialize_Lean_Meta_ArgsPacker(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_Rel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Rename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_TerminationMeasure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_FixedParams(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ArgsPacker(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Rel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_Rel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_Rel(builtin);
}
#ifdef __cplusplus
}
#endif
