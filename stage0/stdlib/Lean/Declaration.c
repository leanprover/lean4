// Lean compiler output
// Module: Lean.Declaration
// Imports: public import Lean.Expr import Init.Data.Ord.UInt import Init.Data.ToString.Macro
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
uint8_t lean_uint32_dec_lt(uint32_t, uint32_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_List_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedReducibilityHints_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedReducibilityHints;
LEAN_EXPORT uint8_t l_Lean_instBEqReducibilityHints_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqReducibilityHints_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqReducibilityHints___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqReducibilityHints_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqReducibilityHints___closed__0 = (const lean_object*)&l_Lean_instBEqReducibilityHints___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqReducibilityHints = (const lean_object*)&l_Lean_instBEqReducibilityHints___closed__0_value;
LEAN_EXPORT uint32_t lean_reducibility_hints_get_height(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_getHeightEx___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_lt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_compare(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_compare___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_ReducibilityHints_instOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ReducibilityHints_compare___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_ReducibilityHints_instOrd___closed__0 = (const lean_object*)&l_Lean_ReducibilityHints_instOrd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_ReducibilityHints_instOrd = (const lean_object*)&l_Lean_ReducibilityHints_instOrd___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_isAbbrev(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_isAbbrev___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_isRegular(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_isRegular___boxed(lean_object*);
static const lean_string_object l_Lean_instInhabitedConstantVal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_instInhabitedConstantVal_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedConstantVal_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedConstantVal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedConstantVal_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_instInhabitedConstantVal_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedConstantVal_default___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedConstantVal_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstantVal_default___closed__2;
static lean_once_cell_t l_Lean_instInhabitedConstantVal_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstantVal_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstantVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstantVal;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqConstantVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqConstantVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqConstantVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqConstantVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqConstantVal___closed__0 = (const lean_object*)&l_Lean_instBEqConstantVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqConstantVal = (const lean_object*)&l_Lean_instBEqConstantVal___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedAxiomVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedAxiomVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAxiomVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedAxiomVal;
LEAN_EXPORT uint8_t l_Lean_instBEqAxiomVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqAxiomVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqAxiomVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqAxiomVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqAxiomVal___closed__0 = (const lean_object*)&l_Lean_instBEqAxiomVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqAxiomVal = (const lean_object*)&l_Lean_instBEqAxiomVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_axiom_val(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkAxiomValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_axiom_val_is_unsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AxiomVal_isUnsafeEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedDefinitionSafety_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedDefinitionSafety;
LEAN_EXPORT uint8_t l_Lean_instBEqDefinitionSafety_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqDefinitionSafety_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqDefinitionSafety___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqDefinitionSafety_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqDefinitionSafety___closed__0 = (const lean_object*)&l_Lean_instBEqDefinitionSafety___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqDefinitionSafety = (const lean_object*)&l_Lean_instBEqDefinitionSafety___closed__0_value;
static const lean_string_object l_Lean_instReprDefinitionSafety_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.DefinitionSafety.unsafe"};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__0 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprDefinitionSafety_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__1 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__1_value;
static const lean_string_object l_Lean_instReprDefinitionSafety_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.DefinitionSafety.safe"};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__2 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__2_value;
static const lean_ctor_object l_Lean_instReprDefinitionSafety_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__2_value)}};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__3 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__3_value;
static const lean_string_object l_Lean_instReprDefinitionSafety_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.DefinitionSafety.partial"};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__4 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__4_value;
static const lean_ctor_object l_Lean_instReprDefinitionSafety_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__4_value)}};
static const lean_object* l_Lean_instReprDefinitionSafety_repr___closed__5 = (const lean_object*)&l_Lean_instReprDefinitionSafety_repr___closed__5_value;
static lean_once_cell_t l_Lean_instReprDefinitionSafety_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprDefinitionSafety_repr___closed__6;
static lean_once_cell_t l_Lean_instReprDefinitionSafety_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprDefinitionSafety_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_instReprDefinitionSafety_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprDefinitionSafety_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprDefinitionSafety___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprDefinitionSafety_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprDefinitionSafety___closed__0 = (const lean_object*)&l_Lean_instReprDefinitionSafety___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprDefinitionSafety = (const lean_object*)&l_Lean_instReprDefinitionSafety___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedDefinitionVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDefinitionVal_default___closed__0;
static const lean_ctor_object l_Lean_instInhabitedDefinitionVal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_instInhabitedDefinitionVal_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedDefinitionVal_default___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedDefinitionVal_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDefinitionVal_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDefinitionVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDefinitionVal;
LEAN_EXPORT uint8_t l_Lean_instBEqDefinitionVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqDefinitionVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqDefinitionVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqDefinitionVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqDefinitionVal___closed__0 = (const lean_object*)&l_Lean_instBEqDefinitionVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqDefinitionVal = (const lean_object*)&l_Lean_instBEqDefinitionVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_definition_val(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_definition_val_get_safety(lean_object*);
LEAN_EXPORT lean_object* l_Lean_DefinitionVal_getSafetyEx___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedTheoremVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTheoremVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTheoremVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTheoremVal;
LEAN_EXPORT uint8_t l_Lean_instBEqTheoremVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqTheoremVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqTheoremVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqTheoremVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqTheoremVal___closed__0 = (const lean_object*)&l_Lean_instBEqTheoremVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqTheoremVal = (const lean_object*)&l_Lean_instBEqTheoremVal___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedOpaqueVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedOpaqueVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedOpaqueVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedOpaqueVal;
LEAN_EXPORT uint8_t l_Lean_instBEqOpaqueVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqOpaqueVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqOpaqueVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqOpaqueVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqOpaqueVal___closed__0 = (const lean_object*)&l_Lean_instBEqOpaqueVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqOpaqueVal = (const lean_object*)&l_Lean_instBEqOpaqueVal___closed__0_value;
LEAN_EXPORT uint8_t lean_opaque_val_is_unsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_OpaqueVal_isUnsafeEx___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedConstructor_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstructor_default___closed__0;
static lean_once_cell_t l_Lean_instInhabitedConstructor_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstructor_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstructor_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstructor;
LEAN_EXPORT uint8_t l_Lean_instBEqConstructor_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqConstructor_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqConstructor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqConstructor_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqConstructor___closed__0 = (const lean_object*)&l_Lean_instBEqConstructor___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqConstructor = (const lean_object*)&l_Lean_instBEqConstructor___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedInductiveType_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedInductiveType_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedInductiveType_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedInductiveType;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqInductiveType_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqInductiveType_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqInductiveType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqInductiveType_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqInductiveType___closed__0 = (const lean_object*)&l_Lean_instBEqInductiveType___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqInductiveType = (const lean_object*)&l_Lean_instBEqInductiveType___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_inductive_type(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkInductiveTypeEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_inductive_type_is_impredicative(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveType_isImpredicativeEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_type_is_k(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveType_isKEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_type_has_projections(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasProjectionsEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_type_has_eta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasEtaEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_type_has_large_elim(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasLargeElimEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_axiomDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_axiomDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_defnDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_defnDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_thmDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_thmDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_opaqueDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_opaqueDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_quotDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_quotDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_mutualDefnDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_mutualDefnDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_inductDecl_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_inductDecl_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedDeclaration_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedDeclaration_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclaration_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedDeclaration;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqDeclaration_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqDeclaration_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqDeclaration___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqDeclaration_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqDeclaration___closed__0 = (const lean_object*)&l_Lean_instBEqDeclaration___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqDeclaration = (const lean_object*)&l_Lean_instBEqDeclaration___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_inductive_decl(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkInductiveDeclEs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_is_unsafe_inductive_decl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_isUnsafeInductiveDeclEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Declaration_definitionVal_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_Declaration_definitionVal_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Lean.Declaration"};
static const lean_object* l_Lean_Declaration_definitionVal_x21___closed__0 = (const lean_object*)&l_Lean_Declaration_definitionVal_x21___closed__0_value;
static const lean_string_object l_Lean_Declaration_definitionVal_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Declaration.definitionVal!"};
static const lean_object* l_Lean_Declaration_definitionVal_x21___closed__1 = (const lean_object*)&l_Lean_Declaration_definitionVal_x21___closed__1_value;
static const lean_string_object l_Lean_Declaration_definitionVal_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Expected a `Declaration.defnDecl`."};
static const lean_object* l_Lean_Declaration_definitionVal_x21___closed__2 = (const lean_object*)&l_Lean_Declaration_definitionVal_x21___closed__2_value;
static lean_once_cell_t l_Lean_Declaration_definitionVal_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Declaration_definitionVal_x21___closed__3;
LEAN_EXPORT lean_object* l_Lean_Declaration_definitionVal_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_definitionVal_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Declaration_getTopLevelNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l_Lean_Declaration_getTopLevelNames___closed__0 = (const lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__0_value;
static const lean_ctor_object l_Lean_Declaration_getTopLevelNames___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l_Lean_Declaration_getTopLevelNames___closed__1 = (const lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__1_value;
static const lean_ctor_object l_Lean_Declaration_getTopLevelNames___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Declaration_getTopLevelNames___closed__2 = (const lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Declaration_getTopLevelNames(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getNames_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rec"};
static const lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 106, 38, 217, 182, 144, 186, 220)}};
static const lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Declaration_getNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Declaration_getNames___closed__0 = (const lean_object*)&l_Lean_Declaration_getNames___closed__0_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Lean_Declaration_getNames___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__1_value_aux_0),((lean_object*)&l_Lean_Declaration_getNames___closed__0_value),LEAN_SCALAR_PTR_LITERAL(255, 113, 137, 82, 82, 132, 58, 248)}};
static const lean_object* l_Lean_Declaration_getNames___closed__1 = (const lean_object*)&l_Lean_Declaration_getNames___closed__1_value;
static const lean_string_object l_Lean_Declaration_getNames___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l_Lean_Declaration_getNames___closed__2 = (const lean_object*)&l_Lean_Declaration_getNames___closed__2_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Lean_Declaration_getNames___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__3_value_aux_0),((lean_object*)&l_Lean_Declaration_getNames___closed__2_value),LEAN_SCALAR_PTR_LITERAL(91, 125, 38, 34, 222, 200, 201, 80)}};
static const lean_object* l_Lean_Declaration_getNames___closed__3 = (const lean_object*)&l_Lean_Declaration_getNames___closed__3_value;
static const lean_string_object l_Lean_Declaration_getNames___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l_Lean_Declaration_getNames___closed__4 = (const lean_object*)&l_Lean_Declaration_getNames___closed__4_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Lean_Declaration_getNames___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__5_value_aux_0),((lean_object*)&l_Lean_Declaration_getNames___closed__4_value),LEAN_SCALAR_PTR_LITERAL(150, 213, 121, 152, 109, 27, 137, 60)}};
static const lean_object* l_Lean_Declaration_getNames___closed__5 = (const lean_object*)&l_Lean_Declaration_getNames___closed__5_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Declaration_getNames___closed__6 = (const lean_object*)&l_Lean_Declaration_getNames___closed__6_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__3_value),((lean_object*)&l_Lean_Declaration_getNames___closed__6_value)}};
static const lean_object* l_Lean_Declaration_getNames___closed__7 = (const lean_object*)&l_Lean_Declaration_getNames___closed__7_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getNames___closed__1_value),((lean_object*)&l_Lean_Declaration_getNames___closed__7_value)}};
static const lean_object* l_Lean_Declaration_getNames___closed__8 = (const lean_object*)&l_Lean_Declaration_getNames___closed__8_value;
static const lean_ctor_object l_Lean_Declaration_getNames___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Declaration_getTopLevelNames___closed__1_value),((lean_object*)&l_Lean_Declaration_getNames___closed__8_value)}};
static const lean_object* l_Lean_Declaration_getNames___closed__9 = (const lean_object*)&l_Lean_Declaration_getNames___closed__9_value;
static const lean_array_object l_Lean_Declaration_getNames___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Declaration_getNames___closed__10 = (const lean_object*)&l_Lean_Declaration_getNames___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_Declaration_getNames(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedInductiveVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedInductiveVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedInductiveVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedInductiveVal;
LEAN_EXPORT uint8_t l_Lean_instBEqInductiveVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqInductiveVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqInductiveVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqInductiveVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqInductiveVal___closed__0 = (const lean_object*)&l_Lean_instBEqInductiveVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqInductiveVal = (const lean_object*)&l_Lean_instBEqInductiveVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_inductive_val(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkInductiveValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_is_rec(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isRecEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_is_unsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isUnsafeEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_is_impredicative(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isImpredicativeEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_is_k(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isKEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_has_projections(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasProjectionsEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_has_eta(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasEtaEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_inductive_val_has_large_elim(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasLargeElimEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numCtors___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_InductiveVal_isNested(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isNested___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object*);
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numTypeFormers___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedConstructorVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstructorVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstructorVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstructorVal;
LEAN_EXPORT uint8_t l_Lean_instBEqConstructorVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqConstructorVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqConstructorVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqConstructorVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqConstructorVal___closed__0 = (const lean_object*)&l_Lean_instBEqConstructorVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqConstructorVal = (const lean_object*)&l_Lean_instBEqConstructorVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_constructor_val(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkConstructorValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_constructor_val_is_unsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstructorVal_isUnsafeEx___boxed(lean_object*);
static lean_once_cell_t l_Lean_instInhabitedRecursorRule_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedRecursorRule_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedRecursorRule_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedRecursorRule;
LEAN_EXPORT uint8_t l_Lean_instBEqRecursorRule_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqRecursorRule_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqRecursorRule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqRecursorRule_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqRecursorRule___closed__0 = (const lean_object*)&l_Lean_instBEqRecursorRule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqRecursorRule = (const lean_object*)&l_Lean_instBEqRecursorRule___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedRecursorVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedRecursorVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedRecursorVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedRecursorVal;
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instBEqRecursorVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqRecursorVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqRecursorVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqRecursorVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqRecursorVal___closed__0 = (const lean_object*)&l_Lean_instBEqRecursorVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqRecursorVal = (const lean_object*)&l_Lean_instBEqRecursorVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_recursor_val(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkRecursorValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lean_recursor_k(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_kEx___boxed(lean_object*);
LEAN_EXPORT uint8_t lean_recursor_is_unsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_isUnsafeEx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorIdx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstIndexIdx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstIndexIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstMinorIdx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstMinorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Declaration_0__Lean_RecursorVal_getMajorInduct_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorInduct(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_instInhabitedQuotKind_default;
LEAN_EXPORT uint8_t l_Lean_instInhabitedQuotKind;
LEAN_EXPORT uint8_t l_Lean_instBEqQuotKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_instBEqQuotKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqQuotKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqQuotKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqQuotKind___closed__0 = (const lean_object*)&l_Lean_instBEqQuotKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqQuotKind = (const lean_object*)&l_Lean_instBEqQuotKind___closed__0_value;
static lean_once_cell_t l_Lean_instInhabitedQuotVal_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedQuotVal_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedQuotVal_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedQuotVal;
LEAN_EXPORT uint8_t l_Lean_instBEqQuotVal_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqQuotVal_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqQuotVal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqQuotVal_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqQuotVal___closed__0 = (const lean_object*)&l_Lean_instBEqQuotVal___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqQuotVal = (const lean_object*)&l_Lean_instBEqQuotVal___closed__0_value;
LEAN_EXPORT lean_object* lean_mk_quot_val(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_mkQuotValEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_axiomInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_axiomInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_defnInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_defnInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_thmInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_thmInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_opaqueInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_opaqueInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_quotInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_quotInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_recInfo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_recInfo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instInhabitedConstantInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedConstantInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstantInfo_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedConstantInfo;
LEAN_EXPORT uint8_t l_Lean_instBEqConstantInfo_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instBEqConstantInfo_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instBEqConstantInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqConstantInfo_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instBEqConstantInfo___closed__0 = (const lean_object*)&l_Lean_instBEqConstantInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instBEqConstantInfo = (const lean_object*)&l_Lean_instBEqConstantInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_toConstantVal(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_toConstantVal___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isUnsafe___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isPartial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isPartial___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_name(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_name___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_levelParams___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_numLevelParams(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_numLevelParams___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_type(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_type___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_hasValue(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hasValue___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_ConstantInfo_value_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_ConstantInfo_value_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.ConstantInfo.value!"};
static const lean_object* l_Lean_ConstantInfo_value_x21___closed__0 = (const lean_object*)&l_Lean_ConstantInfo_value_x21___closed__0_value;
static const lean_string_object l_Lean_ConstantInfo_value_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "declaration with value expected"};
static const lean_object* l_Lean_ConstantInfo_value_x21___closed__1 = (const lean_object*)&l_Lean_ConstantInfo_value_x21___closed__1_value;
static lean_once_cell_t l_Lean_ConstantInfo_value_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstantInfo_value_x21___closed__2;
static lean_once_cell_t l_Lean_ConstantInfo_value_x21___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstantInfo_value_x21___closed__3;
static const lean_string_object l_Lean_ConstantInfo_value_x21___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "declaration with value expected, but "};
static const lean_object* l_Lean_ConstantInfo_value_x21___closed__4 = (const lean_object*)&l_Lean_ConstantInfo_value_x21___closed__4_value;
static const lean_string_object l_Lean_ConstantInfo_value_x21___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " has none"};
static const lean_object* l_Lean_ConstantInfo_value_x21___closed__5 = (const lean_object*)&l_Lean_ConstantInfo_value_x21___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x21(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hints(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hints___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isCtor(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isCtor___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isAxiom(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isAxiom___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isInductive(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isInductive___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isDefinition(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isDefinition___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isTheorem(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isTheorem___boxed(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_ConstantInfo_inductiveVal_x21_spec__0(lean_object*);
static const lean_string_object l_Lean_ConstantInfo_inductiveVal_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.ConstantInfo.inductiveVal!"};
static const lean_object* l_Lean_ConstantInfo_inductiveVal_x21___closed__0 = (const lean_object*)&l_Lean_ConstantInfo_inductiveVal_x21___closed__0_value;
static const lean_string_object l_Lean_ConstantInfo_inductiveVal_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Expected a `ConstantInfo.inductInfo`."};
static const lean_object* l_Lean_ConstantInfo_inductiveVal_x21___closed__1 = (const lean_object*)&l_Lean_ConstantInfo_inductiveVal_x21___closed__1_value;
static lean_once_cell_t l_Lean_ConstantInfo_inductiveVal_x21___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ConstantInfo_inductiveVal_x21___closed__2;
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductiveVal_x21(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductiveVal_x21___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_all(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_all___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkRecName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_ReducibilityHints_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 2)
{
uint32_t v_a_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_a_7_ = lean_ctor_get_uint32(v_t_5_, 0);
v___x_8_ = lean_box_uint32(v_a_7_);
v___x_9_ = lean_apply_1(v_k_6_, v___x_8_);
return v___x_9_;
}
else
{
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___redArg___boxed(lean_object* v_t_10_, lean_object* v_k_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_10_, v_k_11_);
lean_dec(v_t_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim(lean_object* v_motive_13_, lean_object* v_ctorIdx_14_, lean_object* v_t_15_, lean_object* v_h_16_, lean_object* v_k_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_15_, v_k_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_ctorElim___boxed(lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_ReducibilityHints_ctorElim(v_motive_19_, v_ctorIdx_20_, v_t_21_, v_h_22_, v_k_23_);
lean_dec(v_t_21_);
lean_dec(v_ctorIdx_20_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___redArg(lean_object* v_t_25_, lean_object* v_opaque_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_25_, v_opaque_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___redArg___boxed(lean_object* v_t_28_, lean_object* v_opaque_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_ReducibilityHints_opaque_elim___redArg(v_t_28_, v_opaque_29_);
lean_dec(v_t_28_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim(lean_object* v_motive_31_, lean_object* v_t_32_, lean_object* v_h_33_, lean_object* v_opaque_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_32_, v_opaque_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_opaque_elim___boxed(lean_object* v_motive_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_opaque_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_ReducibilityHints_opaque_elim(v_motive_36_, v_t_37_, v_h_38_, v_opaque_39_);
lean_dec(v_t_37_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___redArg(lean_object* v_t_41_, lean_object* v_abbrev_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_41_, v_abbrev_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___redArg___boxed(lean_object* v_t_44_, lean_object* v_abbrev_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Lean_ReducibilityHints_abbrev_elim___redArg(v_t_44_, v_abbrev_45_);
lean_dec(v_t_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim(lean_object* v_motive_47_, lean_object* v_t_48_, lean_object* v_h_49_, lean_object* v_abbrev_50_){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_48_, v_abbrev_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_abbrev_elim___boxed(lean_object* v_motive_52_, lean_object* v_t_53_, lean_object* v_h_54_, lean_object* v_abbrev_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l_Lean_ReducibilityHints_abbrev_elim(v_motive_52_, v_t_53_, v_h_54_, v_abbrev_55_);
lean_dec(v_t_53_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___redArg(lean_object* v_t_57_, lean_object* v_regular_58_){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_57_, v_regular_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___redArg___boxed(lean_object* v_t_60_, lean_object* v_regular_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_ReducibilityHints_regular_elim___redArg(v_t_60_, v_regular_61_);
lean_dec(v_t_60_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim(lean_object* v_motive_63_, lean_object* v_t_64_, lean_object* v_h_65_, lean_object* v_regular_66_){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = l_Lean_ReducibilityHints_ctorElim___redArg(v_t_64_, v_regular_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_regular_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_regular_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_ReducibilityHints_regular_elim(v_motive_68_, v_t_69_, v_h_70_, v_regular_71_);
lean_dec(v_t_69_);
return v_res_72_;
}
}
static lean_object* _init_l_Lean_instInhabitedReducibilityHints_default(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_instInhabitedReducibilityHints(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_box(0);
return v___x_74_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqReducibilityHints_beq(lean_object* v_x_75_, lean_object* v_x_76_){
_start:
{
if (!lean_is_scalar(v_x_75_))
{
if (lean_obj_tag(v_x_76_) == 2)
{
uint32_t v_a_81_; uint32_t v_a_82_; uint8_t v___x_83_; 
v_a_81_ = lean_ctor_get_uint32(v_x_75_, 0);
v_a_82_ = lean_ctor_get_uint32(v_x_76_, 0);
v___x_83_ = lean_uint32_dec_eq(v_a_81_, v_a_82_);
return v___x_83_;
}
else
{
uint8_t v___x_84_; 
v___x_84_ = 0;
return v___x_84_;
}
}
else
switch(lean_unbox(v_x_75_))
{
case 0:
{
if (lean_obj_tag(v_x_76_) == 0)
{
uint8_t v___x_77_; 
v___x_77_ = 1;
return v___x_77_;
}
else
{
uint8_t v___x_78_; 
v___x_78_ = 0;
return v___x_78_;
}
}
case 1:
{
if (lean_obj_tag(v_x_76_) == 1)
{
uint8_t v___x_79_; 
v___x_79_ = 1;
return v___x_79_;
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqReducibilityHints_beq___boxed(lean_object* v_x_85_, lean_object* v_x_86_){
_start:
{
uint8_t v_res_87_; lean_object* v_r_88_; 
v_res_87_ = l_Lean_instBEqReducibilityHints_beq(v_x_85_, v_x_86_);
lean_dec(v_x_86_);
lean_dec(v_x_85_);
v_r_88_ = lean_box(v_res_87_);
return v_r_88_;
}
}
LEAN_EXPORT uint32_t lean_reducibility_hints_get_height(lean_object* v_h_91_){
_start:
{
if (lean_obj_tag(v_h_91_) == 2)
{
uint32_t v_a_92_; 
v_a_92_ = lean_ctor_get_uint32(v_h_91_, 0);
return v_a_92_;
}
else
{
uint32_t v___x_93_; 
v___x_93_ = 0;
return v___x_93_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_getHeightEx___boxed(lean_object* v_h_94_){
_start:
{
uint32_t v_res_95_; lean_object* v_r_96_; 
v_res_95_ = lean_reducibility_hints_get_height(v_h_94_);
lean_dec(v_h_94_);
v_r_96_ = lean_box_uint32(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_lt(lean_object* v_x_97_, lean_object* v_x_98_){
_start:
{
switch(lean_obj_tag(v_x_97_))
{
case 1:
{
if (lean_obj_tag(v_x_98_) == 1)
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
else
{
uint8_t v___x_100_; 
v___x_100_ = 1;
return v___x_100_;
}
}
case 2:
{
switch(lean_obj_tag(v_x_98_))
{
case 2:
{
uint32_t v_a_101_; uint32_t v_a_102_; uint8_t v___x_103_; 
v_a_101_ = lean_ctor_get_uint32(v_x_97_, 0);
v_a_102_ = lean_ctor_get_uint32(v_x_98_, 0);
v___x_103_ = lean_uint32_dec_lt(v_a_102_, v_a_101_);
return v___x_103_;
}
case 0:
{
uint8_t v___x_104_; 
v___x_104_ = 1;
return v___x_104_;
}
default: 
{
uint8_t v___x_105_; 
v___x_105_ = 0;
return v___x_105_;
}
}
}
default: 
{
uint8_t v___x_106_; 
v___x_106_ = 0;
return v___x_106_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_lt___boxed(lean_object* v_x_107_, lean_object* v_x_108_){
_start:
{
uint8_t v_res_109_; lean_object* v_r_110_; 
v_res_109_ = l_Lean_ReducibilityHints_lt(v_x_107_, v_x_108_);
lean_dec(v_x_108_);
lean_dec(v_x_107_);
v_r_110_ = lean_box(v_res_109_);
return v_r_110_;
}
}
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_compare(lean_object* v_x_111_, lean_object* v_x_112_){
_start:
{
if (!lean_is_scalar(v_x_111_))
{
if (!lean_is_scalar(v_x_112_))
{
uint32_t v_a_119_; uint32_t v_a_120_; uint8_t v___x_121_; 
v_a_119_ = lean_ctor_get_uint32(v_x_111_, 0);
v_a_120_ = lean_ctor_get_uint32(v_x_112_, 0);
v___x_121_ = lean_uint32_dec_lt(v_a_120_, v_a_119_);
if (v___x_121_ == 0)
{
uint8_t v___x_122_; 
v___x_122_ = lean_uint32_dec_eq(v_a_120_, v_a_119_);
if (v___x_122_ == 0)
{
uint8_t v___x_123_; 
v___x_123_ = 2;
return v___x_123_;
}
else
{
uint8_t v___x_124_; 
v___x_124_ = 1;
return v___x_124_;
}
}
else
{
uint8_t v___x_125_; 
v___x_125_ = 0;
return v___x_125_;
}
}
else
switch(lean_unbox(v_x_112_))
{
case 0:
{
uint8_t v___x_117_; 
v___x_117_ = 0;
return v___x_117_;
}
case 1:
{
uint8_t v___x_118_; 
v___x_118_ = 2;
return v___x_118_;
}
default: LEAN_UNREACHABLE();
}
}
else
switch(lean_unbox(v_x_111_))
{
case 0:
{
if (lean_obj_tag(v_x_112_) == 0)
{
uint8_t v___x_113_; 
v___x_113_ = 1;
return v___x_113_;
}
else
{
uint8_t v___x_114_; 
v___x_114_ = 2;
return v___x_114_;
}
}
case 1:
{
if (lean_obj_tag(v_x_112_) == 1)
{
uint8_t v___x_115_; 
v___x_115_ = 1;
return v___x_115_;
}
else
{
uint8_t v___x_116_; 
v___x_116_ = 0;
return v___x_116_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_compare___boxed(lean_object* v_x_126_, lean_object* v_x_127_){
_start:
{
uint8_t v_res_128_; lean_object* v_r_129_; 
v_res_128_ = l_Lean_ReducibilityHints_compare(v_x_126_, v_x_127_);
lean_dec(v_x_127_);
lean_dec(v_x_126_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_isAbbrev(lean_object* v_x_132_){
_start:
{
if (lean_obj_tag(v_x_132_) == 1)
{
uint8_t v___x_133_; 
v___x_133_ = 1;
return v___x_133_;
}
else
{
uint8_t v___x_134_; 
v___x_134_ = 0;
return v___x_134_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_isAbbrev___boxed(lean_object* v_x_135_){
_start:
{
uint8_t v_res_136_; lean_object* v_r_137_; 
v_res_136_ = l_Lean_ReducibilityHints_isAbbrev(v_x_135_);
lean_dec(v_x_135_);
v_r_137_ = lean_box(v_res_136_);
return v_r_137_;
}
}
LEAN_EXPORT uint8_t l_Lean_ReducibilityHints_isRegular(lean_object* v_x_138_){
_start:
{
if (lean_obj_tag(v_x_138_) == 2)
{
uint8_t v___x_139_; 
v___x_139_ = 1;
return v___x_139_;
}
else
{
uint8_t v___x_140_; 
v___x_140_ = 0;
return v___x_140_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ReducibilityHints_isRegular___boxed(lean_object* v_x_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_Lean_ReducibilityHints_isRegular(v_x_141_);
lean_dec(v_x_141_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantVal_default___closed__2(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_box(0);
v___x_148_ = ((lean_object*)(l_Lean_instInhabitedConstantVal_default___closed__1));
v___x_149_ = l_Lean_Expr_const___override(v___x_148_, v___x_147_);
return v___x_149_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantVal_default___closed__3(void){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_150_ = lean_obj_once(&l_Lean_instInhabitedConstantVal_default___closed__2, &l_Lean_instInhabitedConstantVal_default___closed__2_once, _init_l_Lean_instInhabitedConstantVal_default___closed__2);
v___x_151_ = lean_box(0);
v___x_152_ = lean_box(0);
v___x_153_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
lean_ctor_set(v___x_153_, 1, v___x_151_);
lean_ctor_set(v___x_153_, 2, v___x_150_);
return v___x_153_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantVal_default(void){
_start:
{
lean_object* v___x_154_; 
v___x_154_ = lean_obj_once(&l_Lean_instInhabitedConstantVal_default___closed__3, &l_Lean_instInhabitedConstantVal_default___closed__3_once, _init_l_Lean_instInhabitedConstantVal_default___closed__3);
return v___x_154_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantVal(void){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = l_Lean_instInhabitedConstantVal_default;
return v___x_155_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(lean_object* v_x_156_, lean_object* v_x_157_){
_start:
{
if (!lean_is_scalar(v_x_156_))
{
if (!lean_is_scalar(v_x_157_))
{
lean_object* v_head_161_; lean_object* v_tail_162_; lean_object* v_head_163_; lean_object* v_tail_164_; uint8_t v___x_165_; 
v_head_161_ = lean_ctor_get(v_x_156_, 0);
v_tail_162_ = lean_ctor_get(v_x_156_, 1);
v_head_163_ = lean_ctor_get(v_x_157_, 0);
v_tail_164_ = lean_ctor_get(v_x_157_, 1);
v___x_165_ = lean_name_eq(v_head_161_, v_head_163_);
if (v___x_165_ == 0)
{
return v___x_165_;
}
else
{
v_x_156_ = v_tail_162_;
v_x_157_ = v_tail_164_;
goto _start;
}
}
else
{
uint8_t v___x_160_; 
v___x_160_ = 0;
return v___x_160_;
}
}
else
{
if (!lean_is_scalar(v_x_157_))
{
uint8_t v___x_159_; 
v___x_159_ = 0;
return v___x_159_;
}
else
{
uint8_t v___x_158_; 
v___x_158_ = 1;
return v___x_158_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0___boxed(lean_object* v_x_167_, lean_object* v_x_168_){
_start:
{
uint8_t v_res_169_; lean_object* v_r_170_; 
v_res_169_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_x_167_, v_x_168_);
lean_dec(v_x_168_);
lean_dec(v_x_167_);
v_r_170_ = lean_box(v_res_169_);
return v_r_170_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqConstantVal_beq(lean_object* v_x_171_, lean_object* v_x_172_){
_start:
{
lean_object* v_name_173_; lean_object* v_levelParams_174_; lean_object* v_type_175_; lean_object* v_name_176_; lean_object* v_levelParams_177_; lean_object* v_type_178_; uint8_t v___x_179_; 
v_name_173_ = lean_ctor_get(v_x_171_, 0);
v_levelParams_174_ = lean_ctor_get(v_x_171_, 1);
v_type_175_ = lean_ctor_get(v_x_171_, 2);
v_name_176_ = lean_ctor_get(v_x_172_, 0);
v_levelParams_177_ = lean_ctor_get(v_x_172_, 1);
v_type_178_ = lean_ctor_get(v_x_172_, 2);
v___x_179_ = lean_name_eq(v_name_173_, v_name_176_);
if (v___x_179_ == 0)
{
return v___x_179_;
}
else
{
uint8_t v___x_180_; 
v___x_180_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_levelParams_174_, v_levelParams_177_);
if (v___x_180_ == 0)
{
return v___x_180_;
}
else
{
uint8_t v___x_181_; 
v___x_181_ = lean_expr_eqv(v_type_175_, v_type_178_);
return v___x_181_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqConstantVal_beq___boxed(lean_object* v_x_182_, lean_object* v_x_183_){
_start:
{
uint8_t v_res_184_; lean_object* v_r_185_; 
v_res_184_ = l_Lean_instBEqConstantVal_beq(v_x_182_, v_x_183_);
lean_dec_ref(v_x_183_);
lean_dec_ref(v_x_182_);
v_r_185_ = lean_box(v_res_184_);
return v_r_185_;
}
}
static lean_object* _init_l_Lean_instInhabitedAxiomVal_default___closed__0(void){
_start:
{
uint8_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_188_ = 0;
v___x_189_ = l_Lean_instInhabitedConstantVal_default;
v___x_190_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_190_, 0, v___x_189_);
lean_ctor_set_uint8(v___x_190_, sizeof(void*)*1, v___x_188_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_instInhabitedAxiomVal_default(void){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = lean_obj_once(&l_Lean_instInhabitedAxiomVal_default___closed__0, &l_Lean_instInhabitedAxiomVal_default___closed__0_once, _init_l_Lean_instInhabitedAxiomVal_default___closed__0);
return v___x_191_;
}
}
static lean_object* _init_l_Lean_instInhabitedAxiomVal(void){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Lean_instInhabitedAxiomVal_default;
return v___x_192_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqAxiomVal_beq(lean_object* v_x_193_, lean_object* v_x_194_){
_start:
{
lean_object* v_toConstantVal_195_; uint8_t v_isUnsafe_196_; lean_object* v_toConstantVal_197_; uint8_t v_isUnsafe_198_; uint8_t v___x_199_; 
v_toConstantVal_195_ = lean_ctor_get(v_x_193_, 0);
v_isUnsafe_196_ = lean_ctor_get_uint8(v_x_193_, sizeof(void*)*1);
v_toConstantVal_197_ = lean_ctor_get(v_x_194_, 0);
v_isUnsafe_198_ = lean_ctor_get_uint8(v_x_194_, sizeof(void*)*1);
v___x_199_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_195_, v_toConstantVal_197_);
if (v___x_199_ == 0)
{
return v___x_199_;
}
else
{
if (v_isUnsafe_198_ == 0)
{
if (v_isUnsafe_196_ == 0)
{
return v___x_199_;
}
else
{
return v_isUnsafe_198_;
}
}
else
{
return v_isUnsafe_196_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqAxiomVal_beq___boxed(lean_object* v_x_200_, lean_object* v_x_201_){
_start:
{
uint8_t v_res_202_; lean_object* v_r_203_; 
v_res_202_ = l_Lean_instBEqAxiomVal_beq(v_x_200_, v_x_201_);
lean_dec_ref(v_x_201_);
lean_dec_ref(v_x_200_);
v_r_203_ = lean_box(v_res_202_);
return v_r_203_;
}
}
LEAN_EXPORT lean_object* lean_mk_axiom_val(lean_object* v_name_206_, lean_object* v_levelParams_207_, lean_object* v_type_208_, uint8_t v_isUnsafe_209_){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_210_, 0, v_name_206_);
lean_ctor_set(v___x_210_, 1, v_levelParams_207_);
lean_ctor_set(v___x_210_, 2, v_type_208_);
v___x_211_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_211_, 0, v___x_210_);
lean_ctor_set_uint8(v___x_211_, sizeof(void*)*1, v_isUnsafe_209_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkAxiomValEx___boxed(lean_object* v_name_212_, lean_object* v_levelParams_213_, lean_object* v_type_214_, lean_object* v_isUnsafe_215_){
_start:
{
uint8_t v_isUnsafe_boxed_216_; lean_object* v_res_217_; 
v_isUnsafe_boxed_216_ = lean_unbox(v_isUnsafe_215_);
v_res_217_ = lean_mk_axiom_val(v_name_212_, v_levelParams_213_, v_type_214_, v_isUnsafe_boxed_216_);
return v_res_217_;
}
}
LEAN_EXPORT uint8_t lean_axiom_val_is_unsafe(lean_object* v_v_218_){
_start:
{
uint8_t v_isUnsafe_219_; 
v_isUnsafe_219_ = lean_ctor_get_uint8(v_v_218_, sizeof(void*)*1);
return v_isUnsafe_219_;
}
}
LEAN_EXPORT lean_object* l_Lean_AxiomVal_isUnsafeEx___boxed(lean_object* v_v_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = lean_axiom_val_is_unsafe(v_v_220_);
lean_dec_ref(v_v_220_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorIdx___impl(uint8_t v_x_223_){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_box(v_x_223_);
v___x_225_ = lean_obj_tag_nat(v___x_224_);
lean_dec(v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorIdx___impl___boxed(lean_object* v_x_226_){
_start:
{
uint8_t v_x_4__boxed_227_; lean_object* v_res_228_; 
v_x_4__boxed_227_ = lean_unbox(v_x_226_);
v_res_228_ = l_Lean_DefinitionSafety_ctorIdx___impl(v_x_4__boxed_227_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___redArg(lean_object* v_k_229_){
_start:
{
lean_inc(v_k_229_);
return v_k_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___redArg___boxed(lean_object* v_k_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_DefinitionSafety_ctorElim___redArg(v_k_230_);
lean_dec(v_k_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim(lean_object* v_motive_232_, lean_object* v_ctorIdx_233_, uint8_t v_t_234_, lean_object* v_h_235_, lean_object* v_k_236_){
_start:
{
lean_inc(v_k_236_);
return v_k_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_ctorElim___boxed(lean_object* v_motive_237_, lean_object* v_ctorIdx_238_, lean_object* v_t_239_, lean_object* v_h_240_, lean_object* v_k_241_){
_start:
{
uint8_t v_t_boxed_242_; lean_object* v_res_243_; 
v_t_boxed_242_ = lean_unbox(v_t_239_);
v_res_243_ = l_Lean_DefinitionSafety_ctorElim(v_motive_237_, v_ctorIdx_238_, v_t_boxed_242_, v_h_240_, v_k_241_);
lean_dec(v_k_241_);
lean_dec(v_ctorIdx_238_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___redArg(lean_object* v_unsafe_244_){
_start:
{
lean_inc(v_unsafe_244_);
return v_unsafe_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___redArg___boxed(lean_object* v_unsafe_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_DefinitionSafety_unsafe_elim___redArg(v_unsafe_245_);
lean_dec(v_unsafe_245_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim(lean_object* v_motive_247_, uint8_t v_t_248_, lean_object* v_h_249_, lean_object* v_unsafe_250_){
_start:
{
lean_inc(v_unsafe_250_);
return v_unsafe_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_unsafe_elim___boxed(lean_object* v_motive_251_, lean_object* v_t_252_, lean_object* v_h_253_, lean_object* v_unsafe_254_){
_start:
{
uint8_t v_t_boxed_255_; lean_object* v_res_256_; 
v_t_boxed_255_ = lean_unbox(v_t_252_);
v_res_256_ = l_Lean_DefinitionSafety_unsafe_elim(v_motive_251_, v_t_boxed_255_, v_h_253_, v_unsafe_254_);
lean_dec(v_unsafe_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___redArg(lean_object* v_safe_257_){
_start:
{
lean_inc(v_safe_257_);
return v_safe_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___redArg___boxed(lean_object* v_safe_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_DefinitionSafety_safe_elim___redArg(v_safe_258_);
lean_dec(v_safe_258_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim(lean_object* v_motive_260_, uint8_t v_t_261_, lean_object* v_h_262_, lean_object* v_safe_263_){
_start:
{
lean_inc(v_safe_263_);
return v_safe_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_safe_elim___boxed(lean_object* v_motive_264_, lean_object* v_t_265_, lean_object* v_h_266_, lean_object* v_safe_267_){
_start:
{
uint8_t v_t_boxed_268_; lean_object* v_res_269_; 
v_t_boxed_268_ = lean_unbox(v_t_265_);
v_res_269_ = l_Lean_DefinitionSafety_safe_elim(v_motive_264_, v_t_boxed_268_, v_h_266_, v_safe_267_);
lean_dec(v_safe_267_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___redArg(lean_object* v_partial_270_){
_start:
{
lean_inc(v_partial_270_);
return v_partial_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___redArg___boxed(lean_object* v_partial_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Lean_DefinitionSafety_partial_elim___redArg(v_partial_271_);
lean_dec(v_partial_271_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim(lean_object* v_motive_273_, uint8_t v_t_274_, lean_object* v_h_275_, lean_object* v_partial_276_){
_start:
{
lean_inc(v_partial_276_);
return v_partial_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionSafety_partial_elim___boxed(lean_object* v_motive_277_, lean_object* v_t_278_, lean_object* v_h_279_, lean_object* v_partial_280_){
_start:
{
uint8_t v_t_boxed_281_; lean_object* v_res_282_; 
v_t_boxed_281_ = lean_unbox(v_t_278_);
v_res_282_ = l_Lean_DefinitionSafety_partial_elim(v_motive_277_, v_t_boxed_281_, v_h_279_, v_partial_280_);
lean_dec(v_partial_280_);
return v_res_282_;
}
}
static uint8_t _init_l_Lean_instInhabitedDefinitionSafety_default(void){
_start:
{
uint8_t v___x_283_; 
v___x_283_ = 0;
return v___x_283_;
}
}
static uint8_t _init_l_Lean_instInhabitedDefinitionSafety(void){
_start:
{
uint8_t v___x_284_; 
v___x_284_ = 0;
return v___x_284_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqDefinitionSafety_beq(uint8_t v_x_285_, uint8_t v_y_286_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_287_ = lean_box(v_x_285_);
v___x_288_ = lean_obj_tag_nat(v___x_287_);
lean_dec(v___x_287_);
v___x_289_ = lean_box(v_y_286_);
v___x_290_ = lean_obj_tag_nat(v___x_289_);
lean_dec(v___x_289_);
v___x_291_ = lean_nat_dec_eq(v___x_288_, v___x_290_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqDefinitionSafety_beq___boxed(lean_object* v_x_292_, lean_object* v_y_293_){
_start:
{
uint8_t v_x_24__boxed_294_; uint8_t v_y_25__boxed_295_; uint8_t v_res_296_; lean_object* v_r_297_; 
v_x_24__boxed_294_ = lean_unbox(v_x_292_);
v_y_25__boxed_295_ = lean_unbox(v_y_293_);
v_res_296_ = l_Lean_instBEqDefinitionSafety_beq(v_x_24__boxed_294_, v_y_25__boxed_295_);
v_r_297_ = lean_box(v_res_296_);
return v_r_297_;
}
}
static lean_object* _init_l_Lean_instReprDefinitionSafety_repr___closed__6(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(2u);
v___x_310_ = lean_nat_to_int(v___x_309_);
return v___x_310_;
}
}
static lean_object* _init_l_Lean_instReprDefinitionSafety_repr___closed__7(void){
_start:
{
lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_nat_to_int(v___x_311_);
return v___x_312_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprDefinitionSafety_repr(uint8_t v_x_313_, lean_object* v_prec_314_){
_start:
{
lean_object* v___y_316_; lean_object* v___y_323_; lean_object* v___y_330_; 
switch(v_x_313_)
{
case 0:
{
lean_object* v___x_336_; uint8_t v___x_337_; 
v___x_336_ = lean_unsigned_to_nat(1024u);
v___x_337_ = lean_nat_dec_le(v___x_336_, v_prec_314_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; 
v___x_338_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__6, &l_Lean_instReprDefinitionSafety_repr___closed__6_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__6);
v___y_316_ = v___x_338_;
goto v___jp_315_;
}
else
{
lean_object* v___x_339_; 
v___x_339_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__7, &l_Lean_instReprDefinitionSafety_repr___closed__7_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__7);
v___y_316_ = v___x_339_;
goto v___jp_315_;
}
}
case 1:
{
lean_object* v___x_340_; uint8_t v___x_341_; 
v___x_340_ = lean_unsigned_to_nat(1024u);
v___x_341_ = lean_nat_dec_le(v___x_340_, v_prec_314_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; 
v___x_342_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__6, &l_Lean_instReprDefinitionSafety_repr___closed__6_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__6);
v___y_323_ = v___x_342_;
goto v___jp_322_;
}
else
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__7, &l_Lean_instReprDefinitionSafety_repr___closed__7_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__7);
v___y_323_ = v___x_343_;
goto v___jp_322_;
}
}
case 2:
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = lean_unsigned_to_nat(1024u);
v___x_345_ = lean_nat_dec_le(v___x_344_, v_prec_314_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; 
v___x_346_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__6, &l_Lean_instReprDefinitionSafety_repr___closed__6_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__6);
v___y_330_ = v___x_346_;
goto v___jp_329_;
}
else
{
lean_object* v___x_347_; 
v___x_347_ = lean_obj_once(&l_Lean_instReprDefinitionSafety_repr___closed__7, &l_Lean_instReprDefinitionSafety_repr___closed__7_once, _init_l_Lean_instReprDefinitionSafety_repr___closed__7);
v___y_330_ = v___x_347_;
goto v___jp_329_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_315_:
{
lean_object* v___x_317_; lean_object* v___x_318_; uint8_t v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; 
v___x_317_ = ((lean_object*)(l_Lean_instReprDefinitionSafety_repr___closed__1));
lean_inc(v___y_316_);
v___x_318_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_318_, 0, v___y_316_);
lean_ctor_set(v___x_318_, 1, v___x_317_);
v___x_319_ = 0;
v___x_320_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_320_, 0, v___x_318_);
lean_ctor_set_uint8(v___x_320_, sizeof(void*)*1, v___x_319_);
v___x_321_ = l_Repr_addAppParen(v___x_320_, v_prec_314_);
return v___x_321_;
}
v___jp_322_:
{
lean_object* v___x_324_; lean_object* v___x_325_; uint8_t v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_324_ = ((lean_object*)(l_Lean_instReprDefinitionSafety_repr___closed__3));
lean_inc(v___y_323_);
v___x_325_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_325_, 0, v___y_323_);
lean_ctor_set(v___x_325_, 1, v___x_324_);
v___x_326_ = 0;
v___x_327_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_327_, 0, v___x_325_);
lean_ctor_set_uint8(v___x_327_, sizeof(void*)*1, v___x_326_);
v___x_328_ = l_Repr_addAppParen(v___x_327_, v_prec_314_);
return v___x_328_;
}
v___jp_329_:
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_331_ = ((lean_object*)(l_Lean_instReprDefinitionSafety_repr___closed__5));
lean_inc(v___y_330_);
v___x_332_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_332_, 0, v___y_330_);
lean_ctor_set(v___x_332_, 1, v___x_331_);
v___x_333_ = 0;
v___x_334_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_334_, 0, v___x_332_);
lean_ctor_set_uint8(v___x_334_, sizeof(void*)*1, v___x_333_);
v___x_335_ = l_Repr_addAppParen(v___x_334_, v_prec_314_);
return v___x_335_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprDefinitionSafety_repr___boxed(lean_object* v_x_348_, lean_object* v_prec_349_){
_start:
{
uint8_t v_x_171__boxed_350_; lean_object* v_res_351_; 
v_x_171__boxed_350_ = lean_unbox(v_x_348_);
v_res_351_ = l_Lean_instReprDefinitionSafety_repr(v_x_171__boxed_350_, v_prec_349_);
lean_dec(v_prec_349_);
return v_res_351_;
}
}
static lean_object* _init_l_Lean_instInhabitedDefinitionVal_default___closed__0(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_354_ = lean_box(0);
v___x_355_ = ((lean_object*)(l_Lean_instInhabitedConstantVal_default___closed__1));
v___x_356_ = l_Lean_Expr_const___override(v___x_355_, v___x_354_);
return v___x_356_;
}
}
static lean_object* _init_l_Lean_instInhabitedDefinitionVal_default___closed__2(void){
_start:
{
lean_object* v___x_360_; uint8_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_360_ = ((lean_object*)(l_Lean_instInhabitedDefinitionVal_default___closed__1));
v___x_361_ = 0;
v___x_362_ = lean_box(0);
v___x_363_ = lean_obj_once(&l_Lean_instInhabitedDefinitionVal_default___closed__0, &l_Lean_instInhabitedDefinitionVal_default___closed__0_once, _init_l_Lean_instInhabitedDefinitionVal_default___closed__0);
v___x_364_ = l_Lean_instInhabitedConstantVal_default;
v___x_365_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_365_, 0, v___x_364_);
lean_ctor_set(v___x_365_, 1, v___x_363_);
lean_ctor_set(v___x_365_, 2, v___x_362_);
lean_ctor_set(v___x_365_, 3, v___x_360_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*4, v___x_361_);
return v___x_365_;
}
}
static lean_object* _init_l_Lean_instInhabitedDefinitionVal_default(void){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = lean_obj_once(&l_Lean_instInhabitedDefinitionVal_default___closed__2, &l_Lean_instInhabitedDefinitionVal_default___closed__2_once, _init_l_Lean_instInhabitedDefinitionVal_default___closed__2);
return v___x_366_;
}
}
static lean_object* _init_l_Lean_instInhabitedDefinitionVal(void){
_start:
{
lean_object* v___x_367_; 
v___x_367_ = l_Lean_instInhabitedDefinitionVal_default;
return v___x_367_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqDefinitionVal_beq(lean_object* v_x_368_, lean_object* v_x_369_){
_start:
{
lean_object* v_toConstantVal_370_; lean_object* v_value_371_; lean_object* v_hints_372_; uint8_t v_safety_373_; lean_object* v_all_374_; lean_object* v_toConstantVal_375_; lean_object* v_value_376_; lean_object* v_hints_377_; uint8_t v_safety_378_; lean_object* v_all_379_; uint8_t v___x_380_; 
v_toConstantVal_370_ = lean_ctor_get(v_x_368_, 0);
v_value_371_ = lean_ctor_get(v_x_368_, 1);
v_hints_372_ = lean_ctor_get(v_x_368_, 2);
v_safety_373_ = lean_ctor_get_uint8(v_x_368_, sizeof(void*)*4);
v_all_374_ = lean_ctor_get(v_x_368_, 3);
v_toConstantVal_375_ = lean_ctor_get(v_x_369_, 0);
v_value_376_ = lean_ctor_get(v_x_369_, 1);
v_hints_377_ = lean_ctor_get(v_x_369_, 2);
v_safety_378_ = lean_ctor_get_uint8(v_x_369_, sizeof(void*)*4);
v_all_379_ = lean_ctor_get(v_x_369_, 3);
v___x_380_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_370_, v_toConstantVal_375_);
if (v___x_380_ == 0)
{
return v___x_380_;
}
else
{
uint8_t v___x_381_; 
v___x_381_ = lean_expr_eqv(v_value_371_, v_value_376_);
if (v___x_381_ == 0)
{
return v___x_381_;
}
else
{
uint8_t v___x_382_; 
v___x_382_ = l_Lean_instBEqReducibilityHints_beq(v_hints_372_, v_hints_377_);
if (v___x_382_ == 0)
{
return v___x_382_;
}
else
{
uint8_t v___x_383_; 
v___x_383_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_373_, v_safety_378_);
if (v___x_383_ == 0)
{
return v___x_383_;
}
else
{
uint8_t v___x_384_; 
v___x_384_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_374_, v_all_379_);
return v___x_384_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqDefinitionVal_beq___boxed(lean_object* v_x_385_, lean_object* v_x_386_){
_start:
{
uint8_t v_res_387_; lean_object* v_r_388_; 
v_res_387_ = l_Lean_instBEqDefinitionVal_beq(v_x_385_, v_x_386_);
lean_dec_ref(v_x_386_);
lean_dec_ref(v_x_385_);
v_r_388_ = lean_box(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT lean_object* lean_mk_definition_val(lean_object* v_name_391_, lean_object* v_levelParams_392_, lean_object* v_type_393_, lean_object* v_value_394_, lean_object* v_hints_395_, uint8_t v_safety_396_, lean_object* v_all_397_){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_398_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_398_, 0, v_name_391_);
lean_ctor_set(v___x_398_, 1, v_levelParams_392_);
lean_ctor_set(v___x_398_, 2, v_type_393_);
v___x_399_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_399_, 0, v___x_398_);
lean_ctor_set(v___x_399_, 1, v_value_394_);
lean_ctor_set(v___x_399_, 2, v_hints_395_);
lean_ctor_set(v___x_399_, 3, v_all_397_);
lean_ctor_set_uint8(v___x_399_, sizeof(void*)*4, v_safety_396_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValEx___boxed(lean_object* v_name_400_, lean_object* v_levelParams_401_, lean_object* v_type_402_, lean_object* v_value_403_, lean_object* v_hints_404_, lean_object* v_safety_405_, lean_object* v_all_406_){
_start:
{
uint8_t v_safety_boxed_407_; lean_object* v_res_408_; 
v_safety_boxed_407_ = lean_unbox(v_safety_405_);
v_res_408_ = lean_mk_definition_val(v_name_400_, v_levelParams_401_, v_type_402_, v_value_403_, v_hints_404_, v_safety_boxed_407_, v_all_406_);
return v_res_408_;
}
}
LEAN_EXPORT uint8_t lean_definition_val_get_safety(lean_object* v_v_409_){
_start:
{
uint8_t v_safety_410_; 
v_safety_410_ = lean_ctor_get_uint8(v_v_409_, sizeof(void*)*4);
return v_safety_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_DefinitionVal_getSafetyEx___boxed(lean_object* v_v_411_){
_start:
{
uint8_t v_res_412_; lean_object* v_r_413_; 
v_res_412_ = lean_definition_val_get_safety(v_v_411_);
lean_dec_ref(v_v_411_);
v_r_413_ = lean_box(v_res_412_);
return v_r_413_;
}
}
static lean_object* _init_l_Lean_instInhabitedTheoremVal_default___closed__0(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_414_ = ((lean_object*)(l_Lean_instInhabitedDefinitionVal_default___closed__1));
v___x_415_ = lean_obj_once(&l_Lean_instInhabitedDefinitionVal_default___closed__0, &l_Lean_instInhabitedDefinitionVal_default___closed__0_once, _init_l_Lean_instInhabitedDefinitionVal_default___closed__0);
v___x_416_ = l_Lean_instInhabitedConstantVal_default;
v___x_417_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
lean_ctor_set(v___x_417_, 1, v___x_415_);
lean_ctor_set(v___x_417_, 2, v___x_414_);
return v___x_417_;
}
}
static lean_object* _init_l_Lean_instInhabitedTheoremVal_default(void){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = lean_obj_once(&l_Lean_instInhabitedTheoremVal_default___closed__0, &l_Lean_instInhabitedTheoremVal_default___closed__0_once, _init_l_Lean_instInhabitedTheoremVal_default___closed__0);
return v___x_418_;
}
}
static lean_object* _init_l_Lean_instInhabitedTheoremVal(void){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_instInhabitedTheoremVal_default;
return v___x_419_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqTheoremVal_beq(lean_object* v_x_420_, lean_object* v_x_421_){
_start:
{
lean_object* v_toConstantVal_422_; lean_object* v_value_423_; lean_object* v_all_424_; lean_object* v_toConstantVal_425_; lean_object* v_value_426_; lean_object* v_all_427_; uint8_t v___x_428_; 
v_toConstantVal_422_ = lean_ctor_get(v_x_420_, 0);
v_value_423_ = lean_ctor_get(v_x_420_, 1);
v_all_424_ = lean_ctor_get(v_x_420_, 2);
v_toConstantVal_425_ = lean_ctor_get(v_x_421_, 0);
v_value_426_ = lean_ctor_get(v_x_421_, 1);
v_all_427_ = lean_ctor_get(v_x_421_, 2);
v___x_428_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_422_, v_toConstantVal_425_);
if (v___x_428_ == 0)
{
return v___x_428_;
}
else
{
uint8_t v___x_429_; 
v___x_429_ = lean_expr_eqv(v_value_423_, v_value_426_);
if (v___x_429_ == 0)
{
return v___x_429_;
}
else
{
uint8_t v___x_430_; 
v___x_430_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_424_, v_all_427_);
return v___x_430_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqTheoremVal_beq___boxed(lean_object* v_x_431_, lean_object* v_x_432_){
_start:
{
uint8_t v_res_433_; lean_object* v_r_434_; 
v_res_433_ = l_Lean_instBEqTheoremVal_beq(v_x_431_, v_x_432_);
lean_dec_ref(v_x_432_);
lean_dec_ref(v_x_431_);
v_r_434_ = lean_box(v_res_433_);
return v_r_434_;
}
}
static lean_object* _init_l_Lean_instInhabitedOpaqueVal_default___closed__0(void){
_start:
{
lean_object* v___x_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_437_ = ((lean_object*)(l_Lean_instInhabitedDefinitionVal_default___closed__1));
v___x_438_ = 0;
v___x_439_ = lean_obj_once(&l_Lean_instInhabitedDefinitionVal_default___closed__0, &l_Lean_instInhabitedDefinitionVal_default___closed__0_once, _init_l_Lean_instInhabitedDefinitionVal_default___closed__0);
v___x_440_ = l_Lean_instInhabitedConstantVal_default;
v___x_441_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_441_, 0, v___x_440_);
lean_ctor_set(v___x_441_, 1, v___x_439_);
lean_ctor_set(v___x_441_, 2, v___x_437_);
lean_ctor_set_uint8(v___x_441_, sizeof(void*)*3, v___x_438_);
return v___x_441_;
}
}
static lean_object* _init_l_Lean_instInhabitedOpaqueVal_default(void){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = lean_obj_once(&l_Lean_instInhabitedOpaqueVal_default___closed__0, &l_Lean_instInhabitedOpaqueVal_default___closed__0_once, _init_l_Lean_instInhabitedOpaqueVal_default___closed__0);
return v___x_442_;
}
}
static lean_object* _init_l_Lean_instInhabitedOpaqueVal(void){
_start:
{
lean_object* v___x_443_; 
v___x_443_ = l_Lean_instInhabitedOpaqueVal_default;
return v___x_443_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqOpaqueVal_beq(lean_object* v_x_444_, lean_object* v_x_445_){
_start:
{
lean_object* v_toConstantVal_446_; lean_object* v_value_447_; uint8_t v_isUnsafe_448_; lean_object* v_all_449_; lean_object* v_toConstantVal_450_; lean_object* v_value_451_; uint8_t v_isUnsafe_452_; lean_object* v_all_453_; uint8_t v___x_454_; 
v_toConstantVal_446_ = lean_ctor_get(v_x_444_, 0);
v_value_447_ = lean_ctor_get(v_x_444_, 1);
v_isUnsafe_448_ = lean_ctor_get_uint8(v_x_444_, sizeof(void*)*3);
v_all_449_ = lean_ctor_get(v_x_444_, 2);
v_toConstantVal_450_ = lean_ctor_get(v_x_445_, 0);
v_value_451_ = lean_ctor_get(v_x_445_, 1);
v_isUnsafe_452_ = lean_ctor_get_uint8(v_x_445_, sizeof(void*)*3);
v_all_453_ = lean_ctor_get(v_x_445_, 2);
v___x_454_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_446_, v_toConstantVal_450_);
if (v___x_454_ == 0)
{
return v___x_454_;
}
else
{
uint8_t v___x_455_; 
v___x_455_ = lean_expr_eqv(v_value_447_, v_value_451_);
if (v___x_455_ == 0)
{
return v___x_455_;
}
else
{
if (v_isUnsafe_452_ == 0)
{
if (v_isUnsafe_448_ == 0)
{
uint8_t v___x_456_; 
v___x_456_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_449_, v_all_453_);
return v___x_456_;
}
else
{
return v_isUnsafe_452_;
}
}
else
{
if (v_isUnsafe_448_ == 0)
{
return v_isUnsafe_448_;
}
else
{
uint8_t v___x_457_; 
v___x_457_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_449_, v_all_453_);
return v___x_457_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqOpaqueVal_beq___boxed(lean_object* v_x_458_, lean_object* v_x_459_){
_start:
{
uint8_t v_res_460_; lean_object* v_r_461_; 
v_res_460_ = l_Lean_instBEqOpaqueVal_beq(v_x_458_, v_x_459_);
lean_dec_ref(v_x_459_);
lean_dec_ref(v_x_458_);
v_r_461_ = lean_box(v_res_460_);
return v_r_461_;
}
}
LEAN_EXPORT uint8_t lean_opaque_val_is_unsafe(lean_object* v_v_464_){
_start:
{
uint8_t v_isUnsafe_465_; 
v_isUnsafe_465_ = lean_ctor_get_uint8(v_v_464_, sizeof(void*)*3);
return v_isUnsafe_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_OpaqueVal_isUnsafeEx___boxed(lean_object* v_v_466_){
_start:
{
uint8_t v_res_467_; lean_object* v_r_468_; 
v_res_467_ = lean_opaque_val_is_unsafe(v_v_466_);
lean_dec_ref(v_v_466_);
v_r_468_ = lean_box(v_res_467_);
return v_r_468_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructor_default___closed__0(void){
_start:
{
lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_469_ = lean_box(0);
v___x_470_ = ((lean_object*)(l_Lean_instInhabitedConstantVal_default___closed__1));
v___x_471_ = l_Lean_Expr_const___override(v___x_470_, v___x_469_);
return v___x_471_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructor_default___closed__1(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = lean_obj_once(&l_Lean_instInhabitedConstructor_default___closed__0, &l_Lean_instInhabitedConstructor_default___closed__0_once, _init_l_Lean_instInhabitedConstructor_default___closed__0);
v___x_473_ = lean_box(0);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
lean_ctor_set(v___x_474_, 1, v___x_472_);
return v___x_474_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructor_default(void){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = lean_obj_once(&l_Lean_instInhabitedConstructor_default___closed__1, &l_Lean_instInhabitedConstructor_default___closed__1_once, _init_l_Lean_instInhabitedConstructor_default___closed__1);
return v___x_475_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructor(void){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_instInhabitedConstructor_default;
return v___x_476_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqConstructor_beq(lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
lean_object* v_name_479_; lean_object* v_type_480_; lean_object* v_name_481_; lean_object* v_type_482_; uint8_t v___x_483_; 
v_name_479_ = lean_ctor_get(v_x_477_, 0);
v_type_480_ = lean_ctor_get(v_x_477_, 1);
v_name_481_ = lean_ctor_get(v_x_478_, 0);
v_type_482_ = lean_ctor_get(v_x_478_, 1);
v___x_483_ = lean_name_eq(v_name_479_, v_name_481_);
if (v___x_483_ == 0)
{
return v___x_483_;
}
else
{
uint8_t v___x_484_; 
v___x_484_ = lean_expr_eqv(v_type_480_, v_type_482_);
return v___x_484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqConstructor_beq___boxed(lean_object* v_x_485_, lean_object* v_x_486_){
_start:
{
uint8_t v_res_487_; lean_object* v_r_488_; 
v_res_487_ = l_Lean_instBEqConstructor_beq(v_x_485_, v_x_486_);
lean_dec_ref(v_x_486_);
lean_dec_ref(v_x_485_);
v_r_488_ = lean_box(v_res_487_);
return v_r_488_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveType_default___closed__0(void){
_start:
{
uint8_t v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_491_ = 0;
v___x_492_ = lean_box(0);
v___x_493_ = lean_obj_once(&l_Lean_instInhabitedConstructor_default___closed__0, &l_Lean_instInhabitedConstructor_default___closed__0_once, _init_l_Lean_instInhabitedConstructor_default___closed__0);
v___x_494_ = lean_box(0);
v___x_495_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v___x_493_);
lean_ctor_set(v___x_495_, 2, v___x_492_);
lean_ctor_set_uint8(v___x_495_, sizeof(void*)*3, v___x_491_);
lean_ctor_set_uint8(v___x_495_, sizeof(void*)*3 + 1, v___x_491_);
lean_ctor_set_uint8(v___x_495_, sizeof(void*)*3 + 2, v___x_491_);
lean_ctor_set_uint8(v___x_495_, sizeof(void*)*3 + 3, v___x_491_);
lean_ctor_set_uint8(v___x_495_, sizeof(void*)*3 + 4, v___x_491_);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveType_default(void){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = lean_obj_once(&l_Lean_instInhabitedInductiveType_default___closed__0, &l_Lean_instInhabitedInductiveType_default___closed__0_once, _init_l_Lean_instInhabitedInductiveType_default___closed__0);
return v___x_496_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveType(void){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Lean_instInhabitedInductiveType_default;
return v___x_497_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0(lean_object* v_x_498_, lean_object* v_x_499_){
_start:
{
if (!lean_is_scalar(v_x_498_))
{
if (!lean_is_scalar(v_x_499_))
{
lean_object* v_head_503_; lean_object* v_tail_504_; lean_object* v_head_505_; lean_object* v_tail_506_; uint8_t v___x_507_; 
v_head_503_ = lean_ctor_get(v_x_498_, 0);
v_tail_504_ = lean_ctor_get(v_x_498_, 1);
v_head_505_ = lean_ctor_get(v_x_499_, 0);
v_tail_506_ = lean_ctor_get(v_x_499_, 1);
v___x_507_ = l_Lean_instBEqConstructor_beq(v_head_503_, v_head_505_);
if (v___x_507_ == 0)
{
return v___x_507_;
}
else
{
v_x_498_ = v_tail_504_;
v_x_499_ = v_tail_506_;
goto _start;
}
}
else
{
uint8_t v___x_502_; 
v___x_502_ = 0;
return v___x_502_;
}
}
else
{
if (!lean_is_scalar(v_x_499_))
{
uint8_t v___x_501_; 
v___x_501_ = 0;
return v___x_501_;
}
else
{
uint8_t v___x_500_; 
v___x_500_ = 1;
return v___x_500_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0___boxed(lean_object* v_x_509_, lean_object* v_x_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0(v_x_509_, v_x_510_);
lean_dec(v_x_510_);
lean_dec(v_x_509_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqInductiveType_beq(lean_object* v_x_513_, lean_object* v_x_514_){
_start:
{
lean_object* v_name_515_; lean_object* v_type_516_; lean_object* v_ctors_517_; uint8_t v_isImpredicative_518_; uint8_t v_isK_519_; uint8_t v_hasProjections_520_; uint8_t v_hasEta_521_; uint8_t v_hasLargeElim_522_; lean_object* v_name_523_; lean_object* v_type_524_; lean_object* v_ctors_525_; uint8_t v_isImpredicative_526_; uint8_t v_isK_527_; uint8_t v_hasProjections_528_; uint8_t v_hasEta_529_; uint8_t v_hasLargeElim_530_; uint8_t v___y_532_; uint8_t v___y_534_; uint8_t v___y_536_; uint8_t v___y_538_; uint8_t v___x_539_; 
v_name_515_ = lean_ctor_get(v_x_513_, 0);
v_type_516_ = lean_ctor_get(v_x_513_, 1);
v_ctors_517_ = lean_ctor_get(v_x_513_, 2);
v_isImpredicative_518_ = lean_ctor_get_uint8(v_x_513_, sizeof(void*)*3);
v_isK_519_ = lean_ctor_get_uint8(v_x_513_, sizeof(void*)*3 + 1);
v_hasProjections_520_ = lean_ctor_get_uint8(v_x_513_, sizeof(void*)*3 + 2);
v_hasEta_521_ = lean_ctor_get_uint8(v_x_513_, sizeof(void*)*3 + 3);
v_hasLargeElim_522_ = lean_ctor_get_uint8(v_x_513_, sizeof(void*)*3 + 4);
v_name_523_ = lean_ctor_get(v_x_514_, 0);
v_type_524_ = lean_ctor_get(v_x_514_, 1);
v_ctors_525_ = lean_ctor_get(v_x_514_, 2);
v_isImpredicative_526_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*3);
v_isK_527_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*3 + 1);
v_hasProjections_528_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*3 + 2);
v_hasEta_529_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*3 + 3);
v_hasLargeElim_530_ = lean_ctor_get_uint8(v_x_514_, sizeof(void*)*3 + 4);
v___x_539_ = lean_name_eq(v_name_515_, v_name_523_);
if (v___x_539_ == 0)
{
return v___x_539_;
}
else
{
uint8_t v___x_540_; 
v___x_540_ = lean_expr_eqv(v_type_516_, v_type_524_);
if (v___x_540_ == 0)
{
return v___x_540_;
}
else
{
uint8_t v___x_541_; 
v___x_541_ = l_List_beq___at___00Lean_instBEqInductiveType_beq_spec__0(v_ctors_517_, v_ctors_525_);
if (v___x_541_ == 0)
{
return v___x_541_;
}
else
{
if (v_isImpredicative_526_ == 0)
{
if (v_isImpredicative_518_ == 0)
{
v___y_538_ = v___x_541_;
goto v___jp_537_;
}
else
{
return v_isImpredicative_526_;
}
}
else
{
if (v_isImpredicative_518_ == 0)
{
return v_isImpredicative_518_;
}
else
{
v___y_538_ = v_isImpredicative_518_;
goto v___jp_537_;
}
}
}
}
}
v___jp_531_:
{
if (v_hasLargeElim_530_ == 0)
{
if (v_hasLargeElim_522_ == 0)
{
return v___y_532_;
}
else
{
return v_hasLargeElim_530_;
}
}
else
{
return v_hasLargeElim_522_;
}
}
v___jp_533_:
{
if (v_hasEta_529_ == 0)
{
if (v_hasEta_521_ == 0)
{
v___y_532_ = v___y_534_;
goto v___jp_531_;
}
else
{
return v_hasEta_529_;
}
}
else
{
if (v_hasEta_521_ == 0)
{
return v_hasEta_521_;
}
else
{
v___y_532_ = v_hasEta_521_;
goto v___jp_531_;
}
}
}
v___jp_535_:
{
if (v_hasProjections_528_ == 0)
{
if (v_hasProjections_520_ == 0)
{
v___y_534_ = v___y_536_;
goto v___jp_533_;
}
else
{
return v_hasProjections_528_;
}
}
else
{
if (v_hasProjections_520_ == 0)
{
return v_hasProjections_520_;
}
else
{
v___y_534_ = v_hasProjections_520_;
goto v___jp_533_;
}
}
}
v___jp_537_:
{
if (v_isK_527_ == 0)
{
if (v_isK_519_ == 0)
{
v___y_536_ = v___y_538_;
goto v___jp_535_;
}
else
{
return v_isK_527_;
}
}
else
{
if (v_isK_519_ == 0)
{
return v_isK_519_;
}
else
{
v___y_536_ = v_isK_519_;
goto v___jp_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqInductiveType_beq___boxed(lean_object* v_x_542_, lean_object* v_x_543_){
_start:
{
uint8_t v_res_544_; lean_object* v_r_545_; 
v_res_544_ = l_Lean_instBEqInductiveType_beq(v_x_542_, v_x_543_);
lean_dec_ref(v_x_543_);
lean_dec_ref(v_x_542_);
v_r_545_ = lean_box(v_res_544_);
return v_r_545_;
}
}
LEAN_EXPORT lean_object* lean_mk_inductive_type(lean_object* v_name_548_, lean_object* v_type_549_, lean_object* v_ctors_550_, uint8_t v_isImpredicative_551_, uint8_t v_isK_552_, uint8_t v_hasProjections_553_, uint8_t v_hasEta_554_, uint8_t v_hasLargeElim_555_){
_start:
{
lean_object* v___x_556_; 
v___x_556_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_556_, 0, v_name_548_);
lean_ctor_set(v___x_556_, 1, v_type_549_);
lean_ctor_set(v___x_556_, 2, v_ctors_550_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3, v_isImpredicative_551_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 1, v_isK_552_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 2, v_hasProjections_553_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 3, v_hasEta_554_);
lean_ctor_set_uint8(v___x_556_, sizeof(void*)*3 + 4, v_hasLargeElim_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInductiveTypeEx___boxed(lean_object* v_name_557_, lean_object* v_type_558_, lean_object* v_ctors_559_, lean_object* v_isImpredicative_560_, lean_object* v_isK_561_, lean_object* v_hasProjections_562_, lean_object* v_hasEta_563_, lean_object* v_hasLargeElim_564_){
_start:
{
uint8_t v_isImpredicative_boxed_565_; uint8_t v_isK_boxed_566_; uint8_t v_hasProjections_boxed_567_; uint8_t v_hasEta_boxed_568_; uint8_t v_hasLargeElim_boxed_569_; lean_object* v_res_570_; 
v_isImpredicative_boxed_565_ = lean_unbox(v_isImpredicative_560_);
v_isK_boxed_566_ = lean_unbox(v_isK_561_);
v_hasProjections_boxed_567_ = lean_unbox(v_hasProjections_562_);
v_hasEta_boxed_568_ = lean_unbox(v_hasEta_563_);
v_hasLargeElim_boxed_569_ = lean_unbox(v_hasLargeElim_564_);
v_res_570_ = lean_mk_inductive_type(v_name_557_, v_type_558_, v_ctors_559_, v_isImpredicative_boxed_565_, v_isK_boxed_566_, v_hasProjections_boxed_567_, v_hasEta_boxed_568_, v_hasLargeElim_boxed_569_);
return v_res_570_;
}
}
LEAN_EXPORT uint8_t lean_inductive_type_is_impredicative(lean_object* v_v_571_){
_start:
{
uint8_t v_isImpredicative_572_; 
v_isImpredicative_572_ = lean_ctor_get_uint8(v_v_571_, sizeof(void*)*3);
return v_isImpredicative_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveType_isImpredicativeEx___boxed(lean_object* v_v_573_){
_start:
{
uint8_t v_res_574_; lean_object* v_r_575_; 
v_res_574_ = lean_inductive_type_is_impredicative(v_v_573_);
lean_dec_ref(v_v_573_);
v_r_575_ = lean_box(v_res_574_);
return v_r_575_;
}
}
LEAN_EXPORT uint8_t lean_inductive_type_is_k(lean_object* v_v_576_){
_start:
{
uint8_t v_isK_577_; 
v_isK_577_ = lean_ctor_get_uint8(v_v_576_, sizeof(void*)*3 + 1);
return v_isK_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveType_isKEx___boxed(lean_object* v_v_578_){
_start:
{
uint8_t v_res_579_; lean_object* v_r_580_; 
v_res_579_ = lean_inductive_type_is_k(v_v_578_);
lean_dec_ref(v_v_578_);
v_r_580_ = lean_box(v_res_579_);
return v_r_580_;
}
}
LEAN_EXPORT uint8_t lean_inductive_type_has_projections(lean_object* v_v_581_){
_start:
{
uint8_t v_hasProjections_582_; 
v_hasProjections_582_ = lean_ctor_get_uint8(v_v_581_, sizeof(void*)*3 + 2);
return v_hasProjections_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasProjectionsEx___boxed(lean_object* v_v_583_){
_start:
{
uint8_t v_res_584_; lean_object* v_r_585_; 
v_res_584_ = lean_inductive_type_has_projections(v_v_583_);
lean_dec_ref(v_v_583_);
v_r_585_ = lean_box(v_res_584_);
return v_r_585_;
}
}
LEAN_EXPORT uint8_t lean_inductive_type_has_eta(lean_object* v_v_586_){
_start:
{
uint8_t v_hasEta_587_; 
v_hasEta_587_ = lean_ctor_get_uint8(v_v_586_, sizeof(void*)*3 + 3);
return v_hasEta_587_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasEtaEx___boxed(lean_object* v_v_588_){
_start:
{
uint8_t v_res_589_; lean_object* v_r_590_; 
v_res_589_ = lean_inductive_type_has_eta(v_v_588_);
lean_dec_ref(v_v_588_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT uint8_t lean_inductive_type_has_large_elim(lean_object* v_v_591_){
_start:
{
uint8_t v_hasLargeElim_592_; 
v_hasLargeElim_592_ = lean_ctor_get_uint8(v_v_591_, sizeof(void*)*3 + 4);
return v_hasLargeElim_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveType_hasLargeElimEx___boxed(lean_object* v_v_593_){
_start:
{
uint8_t v_res_594_; lean_object* v_r_595_; 
v_res_594_ = lean_inductive_type_has_large_elim(v_v_593_);
lean_dec_ref(v_v_593_);
v_r_595_ = lean_box(v_res_594_);
return v_r_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorIdx___impl(lean_object* v_x_596_){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = lean_obj_tag_nat(v_x_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorIdx___impl___boxed(lean_object* v_x_598_){
_start:
{
lean_object* v_res_599_; 
v_res_599_ = l_Lean_Declaration_ctorIdx___impl(v_x_598_);
lean_dec(v_x_598_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim___redArg(lean_object* v_t_600_, lean_object* v_k_601_){
_start:
{
switch(lean_obj_tag(v_t_600_))
{
case 4:
{
return v_k_601_;
}
case 5:
{
lean_object* v_defns_602_; lean_object* v___x_603_; 
v_defns_602_ = lean_ctor_get(v_t_600_, 0);
lean_inc(v_defns_602_);
lean_dec_ref_known(v_t_600_, 1);
v___x_603_ = lean_apply_1(v_k_601_, v_defns_602_);
return v___x_603_;
}
case 6:
{
lean_object* v_lparams_604_; lean_object* v_nparams_605_; lean_object* v_types_606_; uint8_t v_isUnsafe_607_; lean_object* v___x_608_; lean_object* v___x_609_; 
v_lparams_604_ = lean_ctor_get(v_t_600_, 0);
lean_inc(v_lparams_604_);
v_nparams_605_ = lean_ctor_get(v_t_600_, 1);
lean_inc(v_nparams_605_);
v_types_606_ = lean_ctor_get(v_t_600_, 2);
lean_inc(v_types_606_);
v_isUnsafe_607_ = lean_ctor_get_uint8(v_t_600_, sizeof(void*)*3);
lean_dec_ref_known(v_t_600_, 3);
v___x_608_ = lean_box(v_isUnsafe_607_);
v___x_609_ = lean_apply_4(v_k_601_, v_lparams_604_, v_nparams_605_, v_types_606_, v___x_608_);
return v___x_609_;
}
default: 
{
lean_object* v_val_610_; lean_object* v___x_611_; 
v_val_610_ = lean_ctor_get(v_t_600_, 0);
lean_inc_ref(v_val_610_);
lean_dec(v_t_600_);
v___x_611_ = lean_apply_1(v_k_601_, v_val_610_);
return v___x_611_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim(lean_object* v_motive_612_, lean_object* v_ctorIdx_613_, lean_object* v_t_614_, lean_object* v_h_615_, lean_object* v_k_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = l_Lean_Declaration_ctorElim___redArg(v_t_614_, v_k_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_ctorElim___boxed(lean_object* v_motive_618_, lean_object* v_ctorIdx_619_, lean_object* v_t_620_, lean_object* v_h_621_, lean_object* v_k_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_Declaration_ctorElim(v_motive_618_, v_ctorIdx_619_, v_t_620_, v_h_621_, v_k_622_);
lean_dec(v_ctorIdx_619_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_axiomDecl_elim___redArg(lean_object* v_t_624_, lean_object* v_axiomDecl_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Lean_Declaration_ctorElim___redArg(v_t_624_, v_axiomDecl_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_axiomDecl_elim(lean_object* v_motive_627_, lean_object* v_t_628_, lean_object* v_h_629_, lean_object* v_axiomDecl_630_){
_start:
{
lean_object* v___x_631_; 
v___x_631_ = l_Lean_Declaration_ctorElim___redArg(v_t_628_, v_axiomDecl_630_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_defnDecl_elim___redArg(lean_object* v_t_632_, lean_object* v_defnDecl_633_){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_Lean_Declaration_ctorElim___redArg(v_t_632_, v_defnDecl_633_);
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_defnDecl_elim(lean_object* v_motive_635_, lean_object* v_t_636_, lean_object* v_h_637_, lean_object* v_defnDecl_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_Declaration_ctorElim___redArg(v_t_636_, v_defnDecl_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_thmDecl_elim___redArg(lean_object* v_t_640_, lean_object* v_thmDecl_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_Lean_Declaration_ctorElim___redArg(v_t_640_, v_thmDecl_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_thmDecl_elim(lean_object* v_motive_643_, lean_object* v_t_644_, lean_object* v_h_645_, lean_object* v_thmDecl_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Lean_Declaration_ctorElim___redArg(v_t_644_, v_thmDecl_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_opaqueDecl_elim___redArg(lean_object* v_t_648_, lean_object* v_opaqueDecl_649_){
_start:
{
lean_object* v___x_650_; 
v___x_650_ = l_Lean_Declaration_ctorElim___redArg(v_t_648_, v_opaqueDecl_649_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_opaqueDecl_elim(lean_object* v_motive_651_, lean_object* v_t_652_, lean_object* v_h_653_, lean_object* v_opaqueDecl_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l_Lean_Declaration_ctorElim___redArg(v_t_652_, v_opaqueDecl_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_quotDecl_elim___redArg(lean_object* v_t_656_, lean_object* v_quotDecl_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_Declaration_ctorElim___redArg(v_t_656_, v_quotDecl_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_quotDecl_elim(lean_object* v_motive_659_, lean_object* v_t_660_, lean_object* v_h_661_, lean_object* v_quotDecl_662_){
_start:
{
lean_object* v___x_663_; 
v___x_663_ = l_Lean_Declaration_ctorElim___redArg(v_t_660_, v_quotDecl_662_);
return v___x_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_mutualDefnDecl_elim___redArg(lean_object* v_t_664_, lean_object* v_mutualDefnDecl_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Lean_Declaration_ctorElim___redArg(v_t_664_, v_mutualDefnDecl_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_mutualDefnDecl_elim(lean_object* v_motive_667_, lean_object* v_t_668_, lean_object* v_h_669_, lean_object* v_mutualDefnDecl_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Lean_Declaration_ctorElim___redArg(v_t_668_, v_mutualDefnDecl_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_inductDecl_elim___redArg(lean_object* v_t_672_, lean_object* v_inductDecl_673_){
_start:
{
lean_object* v___x_674_; 
v___x_674_ = l_Lean_Declaration_ctorElim___redArg(v_t_672_, v_inductDecl_673_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_inductDecl_elim(lean_object* v_motive_675_, lean_object* v_t_676_, lean_object* v_h_677_, lean_object* v_inductDecl_678_){
_start:
{
lean_object* v___x_679_; 
v___x_679_ = l_Lean_Declaration_ctorElim___redArg(v_t_676_, v_inductDecl_678_);
return v___x_679_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclaration_default___closed__0(void){
_start:
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = l_Lean_instInhabitedAxiomVal_default;
v___x_681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
return v___x_681_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclaration_default(void){
_start:
{
lean_object* v___x_682_; 
v___x_682_ = lean_obj_once(&l_Lean_instInhabitedDeclaration_default___closed__0, &l_Lean_instInhabitedDeclaration_default___closed__0_once, _init_l_Lean_instInhabitedDeclaration_default___closed__0);
return v___x_682_;
}
}
static lean_object* _init_l_Lean_instInhabitedDeclaration(void){
_start:
{
lean_object* v___x_683_; 
v___x_683_ = l_Lean_instInhabitedDeclaration_default;
return v___x_683_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0(lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
if (!lean_is_scalar(v_x_684_))
{
if (!lean_is_scalar(v_x_685_))
{
lean_object* v_head_689_; lean_object* v_tail_690_; lean_object* v_head_691_; lean_object* v_tail_692_; uint8_t v___x_693_; 
v_head_689_ = lean_ctor_get(v_x_684_, 0);
v_tail_690_ = lean_ctor_get(v_x_684_, 1);
v_head_691_ = lean_ctor_get(v_x_685_, 0);
v_tail_692_ = lean_ctor_get(v_x_685_, 1);
v___x_693_ = l_Lean_instBEqDefinitionVal_beq(v_head_689_, v_head_691_);
if (v___x_693_ == 0)
{
return v___x_693_;
}
else
{
v_x_684_ = v_tail_690_;
v_x_685_ = v_tail_692_;
goto _start;
}
}
else
{
uint8_t v___x_688_; 
v___x_688_ = 0;
return v___x_688_;
}
}
else
{
if (!lean_is_scalar(v_x_685_))
{
uint8_t v___x_687_; 
v___x_687_ = 0;
return v___x_687_;
}
else
{
uint8_t v___x_686_; 
v___x_686_ = 1;
return v___x_686_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0___boxed(lean_object* v_x_695_, lean_object* v_x_696_){
_start:
{
uint8_t v_res_697_; lean_object* v_r_698_; 
v_res_697_ = l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0(v_x_695_, v_x_696_);
lean_dec(v_x_696_);
lean_dec(v_x_695_);
v_r_698_ = lean_box(v_res_697_);
return v_r_698_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1(lean_object* v_x_699_, lean_object* v_x_700_){
_start:
{
if (!lean_is_scalar(v_x_699_))
{
if (!lean_is_scalar(v_x_700_))
{
lean_object* v_head_704_; lean_object* v_tail_705_; lean_object* v_head_706_; lean_object* v_tail_707_; uint8_t v___x_708_; 
v_head_704_ = lean_ctor_get(v_x_699_, 0);
v_tail_705_ = lean_ctor_get(v_x_699_, 1);
v_head_706_ = lean_ctor_get(v_x_700_, 0);
v_tail_707_ = lean_ctor_get(v_x_700_, 1);
v___x_708_ = l_Lean_instBEqInductiveType_beq(v_head_704_, v_head_706_);
if (v___x_708_ == 0)
{
return v___x_708_;
}
else
{
v_x_699_ = v_tail_705_;
v_x_700_ = v_tail_707_;
goto _start;
}
}
else
{
uint8_t v___x_703_; 
v___x_703_ = 0;
return v___x_703_;
}
}
else
{
if (!lean_is_scalar(v_x_700_))
{
uint8_t v___x_702_; 
v___x_702_ = 0;
return v___x_702_;
}
else
{
uint8_t v___x_701_; 
v___x_701_ = 1;
return v___x_701_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1___boxed(lean_object* v_x_710_, lean_object* v_x_711_){
_start:
{
uint8_t v_res_712_; lean_object* v_r_713_; 
v_res_712_ = l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1(v_x_710_, v_x_711_);
lean_dec(v_x_711_);
lean_dec(v_x_710_);
v_r_713_ = lean_box(v_res_712_);
return v_r_713_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqDeclaration_beq(lean_object* v_x_714_, lean_object* v_x_715_){
_start:
{
switch(lean_obj_tag(v_x_714_))
{
case 0:
{
if (lean_obj_tag(v_x_715_) == 0)
{
lean_object* v_val_716_; lean_object* v_val_717_; uint8_t v___x_718_; 
v_val_716_ = lean_ctor_get(v_x_714_, 0);
v_val_717_ = lean_ctor_get(v_x_715_, 0);
v___x_718_ = l_Lean_instBEqAxiomVal_beq(v_val_716_, v_val_717_);
return v___x_718_;
}
else
{
uint8_t v___x_719_; 
v___x_719_ = 0;
return v___x_719_;
}
}
case 1:
{
if (lean_obj_tag(v_x_715_) == 1)
{
lean_object* v_val_720_; lean_object* v_val_721_; uint8_t v___x_722_; 
v_val_720_ = lean_ctor_get(v_x_714_, 0);
v_val_721_ = lean_ctor_get(v_x_715_, 0);
v___x_722_ = l_Lean_instBEqDefinitionVal_beq(v_val_720_, v_val_721_);
return v___x_722_;
}
else
{
uint8_t v___x_723_; 
v___x_723_ = 0;
return v___x_723_;
}
}
case 2:
{
if (lean_obj_tag(v_x_715_) == 2)
{
lean_object* v_val_724_; lean_object* v_val_725_; uint8_t v___x_726_; 
v_val_724_ = lean_ctor_get(v_x_714_, 0);
v_val_725_ = lean_ctor_get(v_x_715_, 0);
v___x_726_ = l_Lean_instBEqTheoremVal_beq(v_val_724_, v_val_725_);
return v___x_726_;
}
else
{
uint8_t v___x_727_; 
v___x_727_ = 0;
return v___x_727_;
}
}
case 3:
{
if (lean_obj_tag(v_x_715_) == 3)
{
lean_object* v_val_728_; lean_object* v_val_729_; uint8_t v___x_730_; 
v_val_728_ = lean_ctor_get(v_x_714_, 0);
v_val_729_ = lean_ctor_get(v_x_715_, 0);
v___x_730_ = l_Lean_instBEqOpaqueVal_beq(v_val_728_, v_val_729_);
return v___x_730_;
}
else
{
uint8_t v___x_731_; 
v___x_731_ = 0;
return v___x_731_;
}
}
case 4:
{
if (lean_obj_tag(v_x_715_) == 4)
{
uint8_t v___x_732_; 
v___x_732_ = 1;
return v___x_732_;
}
else
{
uint8_t v___x_733_; 
v___x_733_ = 0;
return v___x_733_;
}
}
case 5:
{
if (lean_obj_tag(v_x_715_) == 5)
{
lean_object* v_defns_734_; lean_object* v_defns_735_; uint8_t v___x_736_; 
v_defns_734_ = lean_ctor_get(v_x_714_, 0);
v_defns_735_ = lean_ctor_get(v_x_715_, 0);
v___x_736_ = l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__0(v_defns_734_, v_defns_735_);
return v___x_736_;
}
else
{
uint8_t v___x_737_; 
v___x_737_ = 0;
return v___x_737_;
}
}
case 6:
{
if (lean_obj_tag(v_x_715_) == 6)
{
lean_object* v_lparams_738_; lean_object* v_nparams_739_; lean_object* v_types_740_; uint8_t v_isUnsafe_741_; lean_object* v_lparams_742_; lean_object* v_nparams_743_; lean_object* v_types_744_; uint8_t v_isUnsafe_745_; uint8_t v___x_746_; 
v_lparams_738_ = lean_ctor_get(v_x_714_, 0);
v_nparams_739_ = lean_ctor_get(v_x_714_, 1);
v_types_740_ = lean_ctor_get(v_x_714_, 2);
v_isUnsafe_741_ = lean_ctor_get_uint8(v_x_714_, sizeof(void*)*3);
v_lparams_742_ = lean_ctor_get(v_x_715_, 0);
v_nparams_743_ = lean_ctor_get(v_x_715_, 1);
v_types_744_ = lean_ctor_get(v_x_715_, 2);
v_isUnsafe_745_ = lean_ctor_get_uint8(v_x_715_, sizeof(void*)*3);
v___x_746_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_lparams_738_, v_lparams_742_);
if (v___x_746_ == 0)
{
return v___x_746_;
}
else
{
uint8_t v___x_747_; 
v___x_747_ = lean_nat_dec_eq(v_nparams_739_, v_nparams_743_);
if (v___x_747_ == 0)
{
return v___x_747_;
}
else
{
uint8_t v___x_748_; 
v___x_748_ = l_List_beq___at___00Lean_instBEqDeclaration_beq_spec__1(v_types_740_, v_types_744_);
if (v___x_748_ == 0)
{
return v___x_748_;
}
else
{
if (v_isUnsafe_745_ == 0)
{
if (v_isUnsafe_741_ == 0)
{
return v___x_748_;
}
else
{
return v_isUnsafe_745_;
}
}
else
{
return v_isUnsafe_741_;
}
}
}
}
}
else
{
uint8_t v___x_749_; 
v___x_749_ = 0;
return v___x_749_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqDeclaration_beq___boxed(lean_object* v_x_750_, lean_object* v_x_751_){
_start:
{
uint8_t v_res_752_; lean_object* v_r_753_; 
v_res_752_ = l_Lean_instBEqDeclaration_beq(v_x_750_, v_x_751_);
lean_dec(v_x_751_);
lean_dec(v_x_750_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT lean_object* lean_mk_inductive_decl(lean_object* v_lparams_756_, lean_object* v_nparams_757_, lean_object* v_types_758_, uint8_t v_isUnsafe_759_){
_start:
{
lean_object* v___x_760_; 
v___x_760_ = lean_alloc_ctor(6, 3, 1);
lean_ctor_set(v___x_760_, 0, v_lparams_756_);
lean_ctor_set(v___x_760_, 1, v_nparams_757_);
lean_ctor_set(v___x_760_, 2, v_types_758_);
lean_ctor_set_uint8(v___x_760_, sizeof(void*)*3, v_isUnsafe_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInductiveDeclEs___boxed(lean_object* v_lparams_761_, lean_object* v_nparams_762_, lean_object* v_types_763_, lean_object* v_isUnsafe_764_){
_start:
{
uint8_t v_isUnsafe_boxed_765_; lean_object* v_res_766_; 
v_isUnsafe_boxed_765_ = lean_unbox(v_isUnsafe_764_);
v_res_766_ = lean_mk_inductive_decl(v_lparams_761_, v_nparams_762_, v_types_763_, v_isUnsafe_boxed_765_);
return v_res_766_;
}
}
LEAN_EXPORT uint8_t lean_is_unsafe_inductive_decl(lean_object* v_x_767_){
_start:
{
if (lean_obj_tag(v_x_767_) == 6)
{
uint8_t v_isUnsafe_768_; 
v_isUnsafe_768_ = lean_ctor_get_uint8(v_x_767_, sizeof(void*)*3);
return v_isUnsafe_768_;
}
else
{
uint8_t v___x_769_; 
v___x_769_ = 0;
return v___x_769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_isUnsafeInductiveDeclEx___boxed(lean_object* v_x_770_){
_start:
{
uint8_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = lean_is_unsafe_inductive_decl(v_x_770_);
lean_dec(v_x_770_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Declaration_definitionVal_x21_spec__0(lean_object* v_msg_773_){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; 
v___x_774_ = l_Lean_instInhabitedDefinitionVal_default;
v___x_775_ = lean_panic_fn_borrowed(v___x_774_, v_msg_773_);
return v___x_775_;
}
}
static lean_object* _init_l_Lean_Declaration_definitionVal_x21___closed__3(void){
_start:
{
lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_779_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__2));
v___x_780_ = lean_unsigned_to_nat(9u);
v___x_781_ = lean_unsigned_to_nat(215u);
v___x_782_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__1));
v___x_783_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__0));
v___x_784_ = l_mkPanicMessageWithDecl(v___x_783_, v___x_782_, v___x_781_, v___x_780_, v___x_779_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_definitionVal_x21(lean_object* v_x_785_){
_start:
{
if (lean_obj_tag(v_x_785_) == 1)
{
lean_object* v_val_786_; 
v_val_786_ = lean_ctor_get(v_x_785_, 0);
lean_inc_ref(v_val_786_);
return v_val_786_;
}
else
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_obj_once(&l_Lean_Declaration_definitionVal_x21___closed__3, &l_Lean_Declaration_definitionVal_x21___closed__3_once, _init_l_Lean_Declaration_definitionVal_x21___closed__3);
v___x_788_ = l_panic___at___00Lean_Declaration_definitionVal_x21_spec__0(v___x_787_);
return v___x_788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_definitionVal_x21___boxed(lean_object* v_x_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Lean_Declaration_definitionVal_x21(v_x_789_);
lean_dec(v_x_789_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__0(lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
if (!lean_is_scalar(v_a_791_))
{
lean_object* v_head_794_; lean_object* v_toConstantVal_795_; lean_object* v_tail_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_805_; 
v_head_794_ = lean_ctor_get(v_a_791_, 0);
v_toConstantVal_795_ = lean_ctor_get(v_head_794_, 0);
lean_inc_ref(v_toConstantVal_795_);
v_tail_796_ = lean_ctor_get(v_a_791_, 1);
v_isSharedCheck_805_ = !lean_is_exclusive(v_a_791_);
if (v_isSharedCheck_805_ == 0)
{
lean_object* v_unused_806_; 
v_unused_806_ = lean_ctor_get(v_a_791_, 0);
lean_dec(v_unused_806_);
v___x_798_ = v_a_791_;
v_isShared_799_ = v_isSharedCheck_805_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_tail_796_);
lean_dec(v_a_791_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_805_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v_name_800_; lean_object* v___x_802_; 
v_name_800_ = lean_ctor_get(v_toConstantVal_795_, 0);
lean_inc(v_name_800_);
lean_dec_ref(v_toConstantVal_795_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 1, v_a_792_);
lean_ctor_set(v___x_798_, 0, v_name_800_);
v___x_802_ = v___x_798_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_804_; 
v_reuseFailAlloc_804_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_804_, 0, v_name_800_);
lean_ctor_set(v_reuseFailAlloc_804_, 1, v_a_792_);
v___x_802_ = v_reuseFailAlloc_804_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
v_a_791_ = v_tail_796_;
v_a_792_ = v___x_802_;
goto _start;
}
}
}
else
{
lean_object* v___x_793_; 
v___x_793_ = l_List_reverse___redArg(v_a_792_);
return v___x_793_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__1(lean_object* v_a_807_, lean_object* v_a_808_){
_start:
{
if (!lean_is_scalar(v_a_807_))
{
lean_object* v_head_810_; lean_object* v_tail_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_820_; 
v_head_810_ = lean_ctor_get(v_a_807_, 0);
v_tail_811_ = lean_ctor_get(v_a_807_, 1);
v_isSharedCheck_820_ = !lean_is_exclusive(v_a_807_);
if (v_isSharedCheck_820_ == 0)
{
v___x_813_ = v_a_807_;
v_isShared_814_ = v_isSharedCheck_820_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_tail_811_);
lean_inc(v_head_810_);
lean_dec(v_a_807_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_820_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v_name_815_; lean_object* v___x_817_; 
v_name_815_ = lean_ctor_get(v_head_810_, 0);
lean_inc(v_name_815_);
lean_dec(v_head_810_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 1, v_a_808_);
lean_ctor_set(v___x_813_, 0, v_name_815_);
v___x_817_ = v___x_813_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v_name_815_);
lean_ctor_set(v_reuseFailAlloc_819_, 1, v_a_808_);
v___x_817_ = v_reuseFailAlloc_819_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
v_a_807_ = v_tail_811_;
v_a_808_ = v___x_817_;
goto _start;
}
}
}
else
{
lean_object* v___x_809_; 
v___x_809_ = l_List_reverse___redArg(v_a_808_);
return v___x_809_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getTopLevelNames(lean_object* v_x_827_){
_start:
{
switch(lean_obj_tag(v_x_827_))
{
case 4:
{
lean_object* v___x_828_; 
v___x_828_ = ((lean_object*)(l_Lean_Declaration_getTopLevelNames___closed__2));
return v___x_828_;
}
case 5:
{
lean_object* v_defns_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v_defns_829_ = lean_ctor_get(v_x_827_, 0);
lean_inc(v_defns_829_);
lean_dec_ref_known(v_x_827_, 1);
v___x_830_ = lean_box(0);
v___x_831_ = l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__0(v_defns_829_, v___x_830_);
return v___x_831_;
}
case 6:
{
lean_object* v_types_832_; lean_object* v___x_833_; lean_object* v___x_834_; 
v_types_832_ = lean_ctor_get(v_x_827_, 2);
lean_inc(v_types_832_);
lean_dec_ref_known(v_x_827_, 3);
v___x_833_ = lean_box(0);
v___x_834_ = l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__1(v_types_832_, v___x_833_);
return v___x_834_;
}
default: 
{
lean_object* v_val_835_; lean_object* v_toConstantVal_836_; lean_object* v_name_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v_val_835_ = lean_ctor_get(v_x_827_, 0);
lean_inc_ref(v_val_835_);
lean_dec(v_x_827_);
v_toConstantVal_836_ = lean_ctor_get(v_val_835_, 0);
lean_inc_ref(v_toConstantVal_836_);
lean_dec_ref(v_val_835_);
v_name_837_ = lean_ctor_get(v_toConstantVal_836_, 0);
lean_inc(v_name_837_);
lean_dec_ref(v_toConstantVal_836_);
v___x_838_ = lean_box(0);
v___x_839_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_839_, 0, v_name_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
return v___x_839_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Declaration_getNames_spec__0(lean_object* v_a_840_, lean_object* v_a_841_){
_start:
{
if (!lean_is_scalar(v_a_840_))
{
lean_object* v_head_843_; lean_object* v_tail_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_853_; 
v_head_843_ = lean_ctor_get(v_a_840_, 0);
v_tail_844_ = lean_ctor_get(v_a_840_, 1);
v_isSharedCheck_853_ = !lean_is_exclusive(v_a_840_);
if (v_isSharedCheck_853_ == 0)
{
v___x_846_ = v_a_840_;
v_isShared_847_ = v_isSharedCheck_853_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_tail_844_);
lean_inc(v_head_843_);
lean_dec(v_a_840_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_853_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
lean_object* v_name_848_; lean_object* v___x_850_; 
v_name_848_ = lean_ctor_get(v_head_843_, 0);
lean_inc(v_name_848_);
lean_dec(v_head_843_);
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 1, v_a_841_);
lean_ctor_set(v___x_846_, 0, v_name_848_);
v___x_850_ = v___x_846_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_852_; 
v_reuseFailAlloc_852_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_852_, 0, v_name_848_);
lean_ctor_set(v_reuseFailAlloc_852_, 1, v_a_841_);
v___x_850_ = v_reuseFailAlloc_852_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
v_a_840_ = v_tail_844_;
v_a_841_ = v___x_850_;
goto _start;
}
}
}
else
{
lean_object* v___x_842_; 
v___x_842_ = l_List_reverse___redArg(v_a_841_);
return v___x_842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1(lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
if (!lean_is_scalar(v_a_857_))
{
lean_object* v_head_860_; lean_object* v_tail_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_877_; 
v_head_860_ = lean_ctor_get(v_a_857_, 0);
v_tail_861_ = lean_ctor_get(v_a_857_, 1);
v_isSharedCheck_877_ = !lean_is_exclusive(v_a_857_);
if (v_isSharedCheck_877_ == 0)
{
v___x_863_ = v_a_857_;
v_isShared_864_ = v_isSharedCheck_877_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_tail_861_);
lean_inc(v_head_860_);
lean_dec(v_a_857_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_877_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v_name_865_; lean_object* v_ctors_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
v_name_865_ = lean_ctor_get(v_head_860_, 0);
lean_inc(v_name_865_);
v_ctors_866_ = lean_ctor_get(v_head_860_, 2);
lean_inc(v_ctors_866_);
lean_dec(v_head_860_);
v___x_867_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__1));
v___x_868_ = l_Lean_Name_appendCore(v_name_865_, v___x_867_);
v___x_869_ = lean_box(0);
v___x_870_ = l_List_mapTR_loop___at___00Lean_Declaration_getNames_spec__0(v_ctors_866_, v___x_869_);
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 1, v___x_870_);
lean_ctor_set(v___x_863_, 0, v___x_868_);
v___x_872_ = v___x_863_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v___x_870_);
v___x_872_ = v_reuseFailAlloc_876_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_873_, 0, v_name_865_);
lean_ctor_set(v___x_873_, 1, v___x_872_);
v___x_874_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_858_, v___x_873_);
v_a_857_ = v_tail_861_;
v_a_858_ = v___x_874_;
goto _start;
}
}
}
else
{
lean_object* v___x_859_; 
v___x_859_ = lean_array_to_list(v_a_858_);
return v___x_859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_getNames(lean_object* v_x_904_){
_start:
{
switch(lean_obj_tag(v_x_904_))
{
case 4:
{
lean_object* v___x_905_; 
v___x_905_ = ((lean_object*)(l_Lean_Declaration_getNames___closed__9));
return v___x_905_;
}
case 5:
{
lean_object* v_defns_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v_defns_906_ = lean_ctor_get(v_x_904_, 0);
lean_inc(v_defns_906_);
lean_dec_ref_known(v_x_904_, 1);
v___x_907_ = lean_box(0);
v___x_908_ = l_List_mapTR_loop___at___00Lean_Declaration_getTopLevelNames_spec__0(v_defns_906_, v___x_907_);
return v___x_908_;
}
case 6:
{
lean_object* v_types_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v_types_909_ = lean_ctor_get(v_x_904_, 2);
lean_inc(v_types_909_);
lean_dec_ref_known(v_x_904_, 3);
v___x_910_ = ((lean_object*)(l_Lean_Declaration_getNames___closed__10));
v___x_911_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1(v_types_909_, v___x_910_);
return v___x_911_;
}
default: 
{
lean_object* v_val_912_; lean_object* v_toConstantVal_913_; lean_object* v_name_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v_val_912_ = lean_ctor_get(v_x_904_, 0);
lean_inc_ref(v_val_912_);
lean_dec(v_x_904_);
v_toConstantVal_913_ = lean_ctor_get(v_val_912_, 0);
lean_inc_ref(v_toConstantVal_913_);
lean_dec_ref(v_val_912_);
v_name_914_ = lean_ctor_get(v_toConstantVal_913_, 0);
lean_inc(v_name_914_);
lean_dec_ref(v_toConstantVal_913_);
v___x_915_ = lean_box(0);
v___x_916_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_916_, 0, v_name_914_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
return v___x_916_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__0(lean_object* v_f_917_, lean_object* v_value_918_, lean_object* v_a_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = lean_apply_2(v_f_917_, v_a_919_, v_value_918_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__3(lean_object* v_f_921_, lean_object* v_value_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = lean_apply_2(v_f_921_, v_a_923_, v_value_922_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__1(lean_object* v_f_925_, lean_object* v_toBind_926_, lean_object* v_a_927_, lean_object* v_v_928_){
_start:
{
lean_object* v_toConstantVal_929_; lean_object* v_value_930_; lean_object* v_type_931_; lean_object* v___f_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v_toConstantVal_929_ = lean_ctor_get(v_v_928_, 0);
lean_inc_ref(v_toConstantVal_929_);
v_value_930_ = lean_ctor_get(v_v_928_, 1);
lean_inc_ref(v_value_930_);
lean_dec_ref(v_v_928_);
v_type_931_ = lean_ctor_get(v_toConstantVal_929_, 2);
lean_inc_ref(v_type_931_);
lean_dec_ref(v_toConstantVal_929_);
lean_inc(v_f_925_);
v___f_932_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__3), 3, 2);
lean_closure_set(v___f_932_, 0, v_f_925_);
lean_closure_set(v___f_932_, 1, v_value_930_);
v___x_933_ = lean_apply_2(v_f_925_, v_a_927_, v_type_931_);
v___x_934_ = lean_apply_4(v_toBind_926_, lean_box(0), lean_box(0), v___x_933_, v___f_932_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__2(lean_object* v_f_935_, lean_object* v_a_936_, lean_object* v_ctor_937_){
_start:
{
lean_object* v_type_938_; lean_object* v___x_939_; 
v_type_938_ = lean_ctor_get(v_ctor_937_, 1);
lean_inc_ref(v_type_938_);
lean_dec_ref(v_ctor_937_);
v___x_939_ = lean_apply_2(v_f_935_, v_a_936_, v_type_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__4(lean_object* v_inst_940_, lean_object* v___f_941_, lean_object* v_ctors_942_, lean_object* v_a_943_){
_start:
{
lean_object* v___x_944_; 
v___x_944_ = l_List_foldlM___redArg(v_inst_940_, v___f_941_, v_a_943_, v_ctors_942_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg___lam__5(lean_object* v_inst_945_, lean_object* v___f_946_, lean_object* v_f_947_, lean_object* v_toBind_948_, lean_object* v_a_949_, lean_object* v_inductType_950_){
_start:
{
lean_object* v_type_951_; lean_object* v_ctors_952_; lean_object* v___f_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v_type_951_ = lean_ctor_get(v_inductType_950_, 1);
lean_inc_ref(v_type_951_);
v_ctors_952_ = lean_ctor_get(v_inductType_950_, 2);
lean_inc(v_ctors_952_);
lean_dec_ref(v_inductType_950_);
v___f_953_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__4), 4, 3);
lean_closure_set(v___f_953_, 0, v_inst_945_);
lean_closure_set(v___f_953_, 1, v___f_946_);
lean_closure_set(v___f_953_, 2, v_ctors_952_);
v___x_954_ = lean_apply_2(v_f_947_, v_a_949_, v_type_951_);
v___x_955_ = lean_apply_4(v_toBind_948_, lean_box(0), lean_box(0), v___x_954_, v___f_953_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM___redArg(lean_object* v_inst_956_, lean_object* v_d_957_, lean_object* v_f_958_, lean_object* v_a_959_){
_start:
{
switch(lean_obj_tag(v_d_957_))
{
case 0:
{
lean_object* v_val_960_; lean_object* v_toConstantVal_961_; lean_object* v_type_962_; lean_object* v___x_963_; 
lean_dec_ref(v_inst_956_);
v_val_960_ = lean_ctor_get(v_d_957_, 0);
lean_inc_ref(v_val_960_);
lean_dec_ref_known(v_d_957_, 1);
v_toConstantVal_961_ = lean_ctor_get(v_val_960_, 0);
lean_inc_ref(v_toConstantVal_961_);
lean_dec_ref(v_val_960_);
v_type_962_ = lean_ctor_get(v_toConstantVal_961_, 2);
lean_inc_ref(v_type_962_);
lean_dec_ref(v_toConstantVal_961_);
v___x_963_ = lean_apply_2(v_f_958_, v_a_959_, v_type_962_);
return v___x_963_;
}
case 4:
{
lean_object* v_toApplicative_964_; lean_object* v_toPure_965_; lean_object* v___x_966_; 
v_toApplicative_964_ = lean_ctor_get(v_inst_956_, 0);
lean_inc_ref(v_toApplicative_964_);
lean_dec(v_f_958_);
lean_dec_ref(v_inst_956_);
v_toPure_965_ = lean_ctor_get(v_toApplicative_964_, 1);
lean_inc(v_toPure_965_);
lean_dec_ref(v_toApplicative_964_);
v___x_966_ = lean_apply_2(v_toPure_965_, lean_box(0), v_a_959_);
return v___x_966_;
}
case 5:
{
lean_object* v_toBind_967_; lean_object* v_defns_968_; lean_object* v___f_969_; lean_object* v___x_970_; 
v_toBind_967_ = lean_ctor_get(v_inst_956_, 1);
v_defns_968_ = lean_ctor_get(v_d_957_, 0);
lean_inc(v_defns_968_);
lean_dec_ref_known(v_d_957_, 1);
lean_inc(v_toBind_967_);
v___f_969_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__1), 4, 2);
lean_closure_set(v___f_969_, 0, v_f_958_);
lean_closure_set(v___f_969_, 1, v_toBind_967_);
v___x_970_ = l_List_foldlM___redArg(v_inst_956_, v___f_969_, v_a_959_, v_defns_968_);
return v___x_970_;
}
case 6:
{
lean_object* v_toBind_971_; lean_object* v_types_972_; lean_object* v___f_973_; lean_object* v___f_974_; lean_object* v___x_975_; 
v_toBind_971_ = lean_ctor_get(v_inst_956_, 1);
v_types_972_ = lean_ctor_get(v_d_957_, 2);
lean_inc(v_types_972_);
lean_dec_ref_known(v_d_957_, 3);
lean_inc(v_f_958_);
v___f_973_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__2), 3, 1);
lean_closure_set(v___f_973_, 0, v_f_958_);
lean_inc(v_toBind_971_);
lean_inc_ref(v_inst_956_);
v___f_974_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__5), 6, 4);
lean_closure_set(v___f_974_, 0, v_inst_956_);
lean_closure_set(v___f_974_, 1, v___f_973_);
lean_closure_set(v___f_974_, 2, v_f_958_);
lean_closure_set(v___f_974_, 3, v_toBind_971_);
v___x_975_ = l_List_foldlM___redArg(v_inst_956_, v___f_974_, v_a_959_, v_types_972_);
return v___x_975_;
}
default: 
{
lean_object* v_val_976_; lean_object* v_toConstantVal_977_; lean_object* v_toBind_978_; lean_object* v_value_979_; lean_object* v_type_980_; lean_object* v___f_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v_val_976_ = lean_ctor_get(v_d_957_, 0);
lean_inc_ref(v_val_976_);
lean_dec(v_d_957_);
v_toConstantVal_977_ = lean_ctor_get(v_val_976_, 0);
lean_inc_ref(v_toConstantVal_977_);
v_toBind_978_ = lean_ctor_get(v_inst_956_, 1);
lean_inc(v_toBind_978_);
lean_dec_ref(v_inst_956_);
v_value_979_ = lean_ctor_get(v_val_976_, 1);
lean_inc_ref(v_value_979_);
lean_dec_ref(v_val_976_);
v_type_980_ = lean_ctor_get(v_toConstantVal_977_, 2);
lean_inc_ref(v_type_980_);
lean_dec_ref(v_toConstantVal_977_);
lean_inc(v_f_958_);
v___f_981_ = lean_alloc_closure((void*)(l_Lean_Declaration_foldExprM___redArg___lam__0), 3, 2);
lean_closure_set(v___f_981_, 0, v_f_958_);
lean_closure_set(v___f_981_, 1, v_value_979_);
v___x_982_ = lean_apply_2(v_f_958_, v_a_959_, v_type_980_);
v___x_983_ = lean_apply_4(v_toBind_978_, lean_box(0), lean_box(0), v___x_982_, v___f_981_);
return v___x_983_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_foldExprM(lean_object* v_00_u03b1_984_, lean_object* v_m_985_, lean_object* v_inst_986_, lean_object* v_d_987_, lean_object* v_f_988_, lean_object* v_a_989_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_Lean_Declaration_foldExprM___redArg(v_inst_986_, v_d_987_, v_f_988_, v_a_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM___redArg___lam__0(lean_object* v_f_991_, lean_object* v_x_992_, lean_object* v_a_993_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = lean_apply_1(v_f_991_, v_a_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM___redArg(lean_object* v_inst_995_, lean_object* v_d_996_, lean_object* v_f_997_){
_start:
{
lean_object* v___f_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___f_998_ = lean_alloc_closure((void*)(l_Lean_Declaration_forExprM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_998_, 0, v_f_997_);
v___x_999_ = lean_box(0);
v___x_1000_ = l_Lean_Declaration_foldExprM___redArg(v_inst_995_, v_d_996_, v___f_998_, v___x_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forExprM(lean_object* v_m_1001_, lean_object* v_inst_1002_, lean_object* v_d_1003_, lean_object* v_f_1004_){
_start:
{
lean_object* v___f_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___f_1005_ = lean_alloc_closure((void*)(l_Lean_Declaration_forExprM___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1005_, 0, v_f_1004_);
v___x_1006_ = lean_box(0);
v___x_1007_ = l_Lean_Declaration_foldExprM___redArg(v_inst_1002_, v_d_1003_, v___f_1005_, v___x_1006_);
return v___x_1007_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveVal_default___closed__0(void){
_start:
{
uint8_t v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1008_ = 0;
v___x_1009_ = lean_box(0);
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = l_Lean_instInhabitedConstantVal_default;
v___x_1012_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v___x_1012_, 0, v___x_1011_);
lean_ctor_set(v___x_1012_, 1, v___x_1010_);
lean_ctor_set(v___x_1012_, 2, v___x_1010_);
lean_ctor_set(v___x_1012_, 3, v___x_1009_);
lean_ctor_set(v___x_1012_, 4, v___x_1009_);
lean_ctor_set(v___x_1012_, 5, v___x_1010_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 1, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 2, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 3, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 4, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 5, v___x_1008_);
lean_ctor_set_uint8(v___x_1012_, sizeof(void*)*6 + 6, v___x_1008_);
return v___x_1012_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveVal_default(void){
_start:
{
lean_object* v___x_1013_; 
v___x_1013_ = lean_obj_once(&l_Lean_instInhabitedInductiveVal_default___closed__0, &l_Lean_instInhabitedInductiveVal_default___closed__0_once, _init_l_Lean_instInhabitedInductiveVal_default___closed__0);
return v___x_1013_;
}
}
static lean_object* _init_l_Lean_instInhabitedInductiveVal(void){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_instInhabitedInductiveVal_default;
return v___x_1014_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqInductiveVal_beq(lean_object* v_x_1015_, lean_object* v_x_1016_){
_start:
{
lean_object* v_toConstantVal_1017_; lean_object* v_numParams_1018_; lean_object* v_numIndices_1019_; lean_object* v_all_1020_; lean_object* v_ctors_1021_; lean_object* v_numNested_1022_; uint8_t v_isRec_1023_; uint8_t v_isUnsafe_1024_; uint8_t v_isImpredicative_1025_; uint8_t v_isK_1026_; uint8_t v_hasProjections_1027_; uint8_t v_hasEta_1028_; uint8_t v_hasLargeElim_1029_; lean_object* v_toConstantVal_1030_; lean_object* v_numParams_1031_; lean_object* v_numIndices_1032_; lean_object* v_all_1033_; lean_object* v_ctors_1034_; lean_object* v_numNested_1035_; uint8_t v_isRec_1036_; uint8_t v_isUnsafe_1037_; uint8_t v_isImpredicative_1038_; uint8_t v_isK_1039_; uint8_t v_hasProjections_1040_; uint8_t v_hasEta_1041_; uint8_t v_hasLargeElim_1042_; uint8_t v___y_1044_; uint8_t v___y_1046_; uint8_t v___y_1048_; uint8_t v___y_1050_; uint8_t v___y_1052_; uint8_t v___y_1054_; uint8_t v___x_1055_; 
v_toConstantVal_1017_ = lean_ctor_get(v_x_1015_, 0);
v_numParams_1018_ = lean_ctor_get(v_x_1015_, 1);
v_numIndices_1019_ = lean_ctor_get(v_x_1015_, 2);
v_all_1020_ = lean_ctor_get(v_x_1015_, 3);
v_ctors_1021_ = lean_ctor_get(v_x_1015_, 4);
v_numNested_1022_ = lean_ctor_get(v_x_1015_, 5);
v_isRec_1023_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6);
v_isUnsafe_1024_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 1);
v_isImpredicative_1025_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 2);
v_isK_1026_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 3);
v_hasProjections_1027_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 4);
v_hasEta_1028_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 5);
v_hasLargeElim_1029_ = lean_ctor_get_uint8(v_x_1015_, sizeof(void*)*6 + 6);
v_toConstantVal_1030_ = lean_ctor_get(v_x_1016_, 0);
v_numParams_1031_ = lean_ctor_get(v_x_1016_, 1);
v_numIndices_1032_ = lean_ctor_get(v_x_1016_, 2);
v_all_1033_ = lean_ctor_get(v_x_1016_, 3);
v_ctors_1034_ = lean_ctor_get(v_x_1016_, 4);
v_numNested_1035_ = lean_ctor_get(v_x_1016_, 5);
v_isRec_1036_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6);
v_isUnsafe_1037_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 1);
v_isImpredicative_1038_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 2);
v_isK_1039_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 3);
v_hasProjections_1040_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 4);
v_hasEta_1041_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 5);
v_hasLargeElim_1042_ = lean_ctor_get_uint8(v_x_1016_, sizeof(void*)*6 + 6);
v___x_1055_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_1017_, v_toConstantVal_1030_);
if (v___x_1055_ == 0)
{
return v___x_1055_;
}
else
{
uint8_t v___x_1056_; 
v___x_1056_ = lean_nat_dec_eq(v_numParams_1018_, v_numParams_1031_);
if (v___x_1056_ == 0)
{
return v___x_1056_;
}
else
{
uint8_t v___x_1057_; 
v___x_1057_ = lean_nat_dec_eq(v_numIndices_1019_, v_numIndices_1032_);
if (v___x_1057_ == 0)
{
return v___x_1057_;
}
else
{
uint8_t v___x_1058_; 
v___x_1058_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_1020_, v_all_1033_);
if (v___x_1058_ == 0)
{
return v___x_1058_;
}
else
{
uint8_t v___x_1059_; 
v___x_1059_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_ctors_1021_, v_ctors_1034_);
if (v___x_1059_ == 0)
{
return v___x_1059_;
}
else
{
uint8_t v___x_1060_; 
v___x_1060_ = lean_nat_dec_eq(v_numNested_1022_, v_numNested_1035_);
if (v___x_1060_ == 0)
{
return v___x_1060_;
}
else
{
if (v_isRec_1036_ == 0)
{
if (v_isRec_1023_ == 0)
{
v___y_1054_ = v___x_1060_;
goto v___jp_1053_;
}
else
{
return v_isRec_1036_;
}
}
else
{
if (v_isRec_1023_ == 0)
{
return v_isRec_1023_;
}
else
{
v___y_1054_ = v_isRec_1023_;
goto v___jp_1053_;
}
}
}
}
}
}
}
}
v___jp_1043_:
{
if (v_hasLargeElim_1042_ == 0)
{
if (v_hasLargeElim_1029_ == 0)
{
return v___y_1044_;
}
else
{
return v_hasLargeElim_1042_;
}
}
else
{
return v_hasLargeElim_1029_;
}
}
v___jp_1045_:
{
if (v_hasEta_1041_ == 0)
{
if (v_hasEta_1028_ == 0)
{
v___y_1044_ = v___y_1046_;
goto v___jp_1043_;
}
else
{
return v_hasEta_1041_;
}
}
else
{
if (v_hasEta_1028_ == 0)
{
return v_hasEta_1028_;
}
else
{
v___y_1044_ = v_hasEta_1028_;
goto v___jp_1043_;
}
}
}
v___jp_1047_:
{
if (v_hasProjections_1040_ == 0)
{
if (v_hasProjections_1027_ == 0)
{
v___y_1046_ = v___y_1048_;
goto v___jp_1045_;
}
else
{
return v_hasProjections_1040_;
}
}
else
{
if (v_hasProjections_1027_ == 0)
{
return v_hasProjections_1027_;
}
else
{
v___y_1046_ = v_hasProjections_1027_;
goto v___jp_1045_;
}
}
}
v___jp_1049_:
{
if (v_isK_1039_ == 0)
{
if (v_isK_1026_ == 0)
{
v___y_1048_ = v___y_1050_;
goto v___jp_1047_;
}
else
{
return v_isK_1039_;
}
}
else
{
if (v_isK_1026_ == 0)
{
return v_isK_1026_;
}
else
{
v___y_1048_ = v_isK_1026_;
goto v___jp_1047_;
}
}
}
v___jp_1051_:
{
if (v_isImpredicative_1038_ == 0)
{
if (v_isImpredicative_1025_ == 0)
{
v___y_1050_ = v___y_1052_;
goto v___jp_1049_;
}
else
{
return v_isImpredicative_1038_;
}
}
else
{
if (v_isImpredicative_1025_ == 0)
{
return v_isImpredicative_1025_;
}
else
{
v___y_1050_ = v_isImpredicative_1025_;
goto v___jp_1049_;
}
}
}
v___jp_1053_:
{
if (v_isUnsafe_1037_ == 0)
{
if (v_isUnsafe_1024_ == 0)
{
v___y_1052_ = v___y_1054_;
goto v___jp_1051_;
}
else
{
return v_isUnsafe_1037_;
}
}
else
{
if (v_isUnsafe_1024_ == 0)
{
return v_isUnsafe_1024_;
}
else
{
v___y_1052_ = v_isUnsafe_1024_;
goto v___jp_1051_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqInductiveVal_beq___boxed(lean_object* v_x_1061_, lean_object* v_x_1062_){
_start:
{
uint8_t v_res_1063_; lean_object* v_r_1064_; 
v_res_1063_ = l_Lean_instBEqInductiveVal_beq(v_x_1061_, v_x_1062_);
lean_dec_ref(v_x_1062_);
lean_dec_ref(v_x_1061_);
v_r_1064_ = lean_box(v_res_1063_);
return v_r_1064_;
}
}
LEAN_EXPORT lean_object* lean_mk_inductive_val(lean_object* v_name_1067_, lean_object* v_levelParams_1068_, lean_object* v_type_1069_, lean_object* v_numParams_1070_, lean_object* v_numIndices_1071_, lean_object* v_all_1072_, lean_object* v_ctors_1073_, lean_object* v_numNested_1074_, uint8_t v_isRec_1075_, uint8_t v_isUnsafe_1076_, uint8_t v_isImpredicative_1077_, uint8_t v_isK_1078_, uint8_t v_hasProjections_1079_, uint8_t v_hasEta_1080_, uint8_t v_hasLargeElim_1081_){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1082_, 0, v_name_1067_);
lean_ctor_set(v___x_1082_, 1, v_levelParams_1068_);
lean_ctor_set(v___x_1082_, 2, v_type_1069_);
v___x_1083_ = lean_alloc_ctor(0, 6, 7);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
lean_ctor_set(v___x_1083_, 1, v_numParams_1070_);
lean_ctor_set(v___x_1083_, 2, v_numIndices_1071_);
lean_ctor_set(v___x_1083_, 3, v_all_1072_);
lean_ctor_set(v___x_1083_, 4, v_ctors_1073_);
lean_ctor_set(v___x_1083_, 5, v_numNested_1074_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6, v_isRec_1075_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 1, v_isUnsafe_1076_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 2, v_isImpredicative_1077_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 3, v_isK_1078_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 4, v_hasProjections_1079_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 5, v_hasEta_1080_);
lean_ctor_set_uint8(v___x_1083_, sizeof(void*)*6 + 6, v_hasLargeElim_1081_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkInductiveValEx___boxed(lean_object* v_name_1084_, lean_object* v_levelParams_1085_, lean_object* v_type_1086_, lean_object* v_numParams_1087_, lean_object* v_numIndices_1088_, lean_object* v_all_1089_, lean_object* v_ctors_1090_, lean_object* v_numNested_1091_, lean_object* v_isRec_1092_, lean_object* v_isUnsafe_1093_, lean_object* v_isImpredicative_1094_, lean_object* v_isK_1095_, lean_object* v_hasProjections_1096_, lean_object* v_hasEta_1097_, lean_object* v_hasLargeElim_1098_){
_start:
{
uint8_t v_isRec_boxed_1099_; uint8_t v_isUnsafe_boxed_1100_; uint8_t v_isImpredicative_boxed_1101_; uint8_t v_isK_boxed_1102_; uint8_t v_hasProjections_boxed_1103_; uint8_t v_hasEta_boxed_1104_; uint8_t v_hasLargeElim_boxed_1105_; lean_object* v_res_1106_; 
v_isRec_boxed_1099_ = lean_unbox(v_isRec_1092_);
v_isUnsafe_boxed_1100_ = lean_unbox(v_isUnsafe_1093_);
v_isImpredicative_boxed_1101_ = lean_unbox(v_isImpredicative_1094_);
v_isK_boxed_1102_ = lean_unbox(v_isK_1095_);
v_hasProjections_boxed_1103_ = lean_unbox(v_hasProjections_1096_);
v_hasEta_boxed_1104_ = lean_unbox(v_hasEta_1097_);
v_hasLargeElim_boxed_1105_ = lean_unbox(v_hasLargeElim_1098_);
v_res_1106_ = lean_mk_inductive_val(v_name_1084_, v_levelParams_1085_, v_type_1086_, v_numParams_1087_, v_numIndices_1088_, v_all_1089_, v_ctors_1090_, v_numNested_1091_, v_isRec_boxed_1099_, v_isUnsafe_boxed_1100_, v_isImpredicative_boxed_1101_, v_isK_boxed_1102_, v_hasProjections_boxed_1103_, v_hasEta_boxed_1104_, v_hasLargeElim_boxed_1105_);
return v_res_1106_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_is_rec(lean_object* v_v_1107_){
_start:
{
uint8_t v_isRec_1108_; 
v_isRec_1108_ = lean_ctor_get_uint8(v_v_1107_, sizeof(void*)*6);
return v_isRec_1108_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isRecEx___boxed(lean_object* v_v_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = lean_inductive_val_is_rec(v_v_1109_);
lean_dec_ref(v_v_1109_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_is_unsafe(lean_object* v_v_1112_){
_start:
{
uint8_t v_isUnsafe_1113_; 
v_isUnsafe_1113_ = lean_ctor_get_uint8(v_v_1112_, sizeof(void*)*6 + 1);
return v_isUnsafe_1113_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isUnsafeEx___boxed(lean_object* v_v_1114_){
_start:
{
uint8_t v_res_1115_; lean_object* v_r_1116_; 
v_res_1115_ = lean_inductive_val_is_unsafe(v_v_1114_);
lean_dec_ref(v_v_1114_);
v_r_1116_ = lean_box(v_res_1115_);
return v_r_1116_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_is_impredicative(lean_object* v_v_1117_){
_start:
{
uint8_t v_isImpredicative_1118_; 
v_isImpredicative_1118_ = lean_ctor_get_uint8(v_v_1117_, sizeof(void*)*6 + 2);
return v_isImpredicative_1118_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isImpredicativeEx___boxed(lean_object* v_v_1119_){
_start:
{
uint8_t v_res_1120_; lean_object* v_r_1121_; 
v_res_1120_ = lean_inductive_val_is_impredicative(v_v_1119_);
lean_dec_ref(v_v_1119_);
v_r_1121_ = lean_box(v_res_1120_);
return v_r_1121_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_is_k(lean_object* v_v_1122_){
_start:
{
uint8_t v_isK_1123_; 
v_isK_1123_ = lean_ctor_get_uint8(v_v_1122_, sizeof(void*)*6 + 3);
return v_isK_1123_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isKEx___boxed(lean_object* v_v_1124_){
_start:
{
uint8_t v_res_1125_; lean_object* v_r_1126_; 
v_res_1125_ = lean_inductive_val_is_k(v_v_1124_);
lean_dec_ref(v_v_1124_);
v_r_1126_ = lean_box(v_res_1125_);
return v_r_1126_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_has_projections(lean_object* v_v_1127_){
_start:
{
uint8_t v_hasProjections_1128_; 
v_hasProjections_1128_ = lean_ctor_get_uint8(v_v_1127_, sizeof(void*)*6 + 4);
return v_hasProjections_1128_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasProjectionsEx___boxed(lean_object* v_v_1129_){
_start:
{
uint8_t v_res_1130_; lean_object* v_r_1131_; 
v_res_1130_ = lean_inductive_val_has_projections(v_v_1129_);
lean_dec_ref(v_v_1129_);
v_r_1131_ = lean_box(v_res_1130_);
return v_r_1131_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_has_eta(lean_object* v_v_1132_){
_start:
{
uint8_t v_hasEta_1133_; 
v_hasEta_1133_ = lean_ctor_get_uint8(v_v_1132_, sizeof(void*)*6 + 5);
return v_hasEta_1133_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasEtaEx___boxed(lean_object* v_v_1134_){
_start:
{
uint8_t v_res_1135_; lean_object* v_r_1136_; 
v_res_1135_ = lean_inductive_val_has_eta(v_v_1134_);
lean_dec_ref(v_v_1134_);
v_r_1136_ = lean_box(v_res_1135_);
return v_r_1136_;
}
}
LEAN_EXPORT uint8_t lean_inductive_val_has_large_elim(lean_object* v_v_1137_){
_start:
{
uint8_t v_hasLargeElim_1138_; 
v_hasLargeElim_1138_ = lean_ctor_get_uint8(v_v_1137_, sizeof(void*)*6 + 6);
return v_hasLargeElim_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_hasLargeElimEx___boxed(lean_object* v_v_1139_){
_start:
{
uint8_t v_res_1140_; lean_object* v_r_1141_; 
v_res_1140_ = lean_inductive_val_has_large_elim(v_v_1139_);
lean_dec_ref(v_v_1139_);
v_r_1141_ = lean_box(v_res_1140_);
return v_r_1141_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numCtors(lean_object* v_v_1142_){
_start:
{
lean_object* v_ctors_1143_; lean_object* v___x_1144_; 
v_ctors_1143_ = lean_ctor_get(v_v_1142_, 4);
v___x_1144_ = l_List_lengthTR___redArg(v_ctors_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numCtors___boxed(lean_object* v_v_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Lean_InductiveVal_numCtors(v_v_1145_);
lean_dec_ref(v_v_1145_);
return v_res_1146_;
}
}
LEAN_EXPORT uint8_t l_Lean_InductiveVal_isNested(lean_object* v_v_1147_){
_start:
{
lean_object* v_numNested_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v_numNested_1148_ = lean_ctor_get(v_v_1147_, 5);
v___x_1149_ = lean_unsigned_to_nat(0u);
v___x_1150_ = lean_nat_dec_lt(v___x_1149_, v_numNested_1148_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_isNested___boxed(lean_object* v_v_1151_){
_start:
{
uint8_t v_res_1152_; lean_object* v_r_1153_; 
v_res_1152_ = l_Lean_InductiveVal_isNested(v_v_1151_);
lean_dec_ref(v_v_1151_);
v_r_1153_ = lean_box(v_res_1152_);
return v_r_1153_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object* v_v_1154_){
_start:
{
lean_object* v_all_1155_; lean_object* v_numNested_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v_all_1155_ = lean_ctor_get(v_v_1154_, 3);
v_numNested_1156_ = lean_ctor_get(v_v_1154_, 5);
v___x_1157_ = l_List_lengthTR___redArg(v_all_1155_);
v___x_1158_ = lean_nat_add(v___x_1157_, v_numNested_1156_);
lean_dec(v___x_1157_);
return v___x_1158_;
}
}
LEAN_EXPORT lean_object* l_Lean_InductiveVal_numTypeFormers___boxed(lean_object* v_v_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_Lean_InductiveVal_numTypeFormers(v_v_1159_);
lean_dec_ref(v_v_1159_);
return v_res_1160_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructorVal_default___closed__0(void){
_start:
{
uint8_t v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; 
v___x_1161_ = 0;
v___x_1162_ = lean_unsigned_to_nat(0u);
v___x_1163_ = lean_box(0);
v___x_1164_ = l_Lean_instInhabitedConstantVal_default;
v___x_1165_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1165_, 0, v___x_1164_);
lean_ctor_set(v___x_1165_, 1, v___x_1163_);
lean_ctor_set(v___x_1165_, 2, v___x_1162_);
lean_ctor_set(v___x_1165_, 3, v___x_1162_);
lean_ctor_set(v___x_1165_, 4, v___x_1162_);
lean_ctor_set_uint8(v___x_1165_, sizeof(void*)*5, v___x_1161_);
return v___x_1165_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructorVal_default(void){
_start:
{
lean_object* v___x_1166_; 
v___x_1166_ = lean_obj_once(&l_Lean_instInhabitedConstructorVal_default___closed__0, &l_Lean_instInhabitedConstructorVal_default___closed__0_once, _init_l_Lean_instInhabitedConstructorVal_default___closed__0);
return v___x_1166_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstructorVal(void){
_start:
{
lean_object* v___x_1167_; 
v___x_1167_ = l_Lean_instInhabitedConstructorVal_default;
return v___x_1167_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqConstructorVal_beq(lean_object* v_x_1168_, lean_object* v_x_1169_){
_start:
{
lean_object* v_toConstantVal_1170_; lean_object* v_induct_1171_; lean_object* v_cidx_1172_; lean_object* v_numParams_1173_; lean_object* v_numFields_1174_; uint8_t v_isUnsafe_1175_; lean_object* v_toConstantVal_1176_; lean_object* v_induct_1177_; lean_object* v_cidx_1178_; lean_object* v_numParams_1179_; lean_object* v_numFields_1180_; uint8_t v_isUnsafe_1181_; uint8_t v___x_1182_; 
v_toConstantVal_1170_ = lean_ctor_get(v_x_1168_, 0);
v_induct_1171_ = lean_ctor_get(v_x_1168_, 1);
v_cidx_1172_ = lean_ctor_get(v_x_1168_, 2);
v_numParams_1173_ = lean_ctor_get(v_x_1168_, 3);
v_numFields_1174_ = lean_ctor_get(v_x_1168_, 4);
v_isUnsafe_1175_ = lean_ctor_get_uint8(v_x_1168_, sizeof(void*)*5);
v_toConstantVal_1176_ = lean_ctor_get(v_x_1169_, 0);
v_induct_1177_ = lean_ctor_get(v_x_1169_, 1);
v_cidx_1178_ = lean_ctor_get(v_x_1169_, 2);
v_numParams_1179_ = lean_ctor_get(v_x_1169_, 3);
v_numFields_1180_ = lean_ctor_get(v_x_1169_, 4);
v_isUnsafe_1181_ = lean_ctor_get_uint8(v_x_1169_, sizeof(void*)*5);
v___x_1182_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_1170_, v_toConstantVal_1176_);
if (v___x_1182_ == 0)
{
return v___x_1182_;
}
else
{
uint8_t v___x_1183_; 
v___x_1183_ = lean_name_eq(v_induct_1171_, v_induct_1177_);
if (v___x_1183_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v___x_1184_; 
v___x_1184_ = lean_nat_dec_eq(v_cidx_1172_, v_cidx_1178_);
if (v___x_1184_ == 0)
{
return v___x_1184_;
}
else
{
uint8_t v___x_1185_; 
v___x_1185_ = lean_nat_dec_eq(v_numParams_1173_, v_numParams_1179_);
if (v___x_1185_ == 0)
{
return v___x_1185_;
}
else
{
uint8_t v___x_1186_; 
v___x_1186_ = lean_nat_dec_eq(v_numFields_1174_, v_numFields_1180_);
if (v___x_1186_ == 0)
{
return v___x_1186_;
}
else
{
if (v_isUnsafe_1181_ == 0)
{
if (v_isUnsafe_1175_ == 0)
{
return v___x_1186_;
}
else
{
return v_isUnsafe_1181_;
}
}
else
{
return v_isUnsafe_1175_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqConstructorVal_beq___boxed(lean_object* v_x_1187_, lean_object* v_x_1188_){
_start:
{
uint8_t v_res_1189_; lean_object* v_r_1190_; 
v_res_1189_ = l_Lean_instBEqConstructorVal_beq(v_x_1187_, v_x_1188_);
lean_dec_ref(v_x_1188_);
lean_dec_ref(v_x_1187_);
v_r_1190_ = lean_box(v_res_1189_);
return v_r_1190_;
}
}
LEAN_EXPORT lean_object* lean_mk_constructor_val(lean_object* v_name_1193_, lean_object* v_levelParams_1194_, lean_object* v_type_1195_, lean_object* v_induct_1196_, lean_object* v_cidx_1197_, lean_object* v_numParams_1198_, lean_object* v_numFields_1199_, uint8_t v_isUnsafe_1200_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1201_, 0, v_name_1193_);
lean_ctor_set(v___x_1201_, 1, v_levelParams_1194_);
lean_ctor_set(v___x_1201_, 2, v_type_1195_);
v___x_1202_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v___x_1202_, 0, v___x_1201_);
lean_ctor_set(v___x_1202_, 1, v_induct_1196_);
lean_ctor_set(v___x_1202_, 2, v_cidx_1197_);
lean_ctor_set(v___x_1202_, 3, v_numParams_1198_);
lean_ctor_set(v___x_1202_, 4, v_numFields_1199_);
lean_ctor_set_uint8(v___x_1202_, sizeof(void*)*5, v_isUnsafe_1200_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstructorValEx___boxed(lean_object* v_name_1203_, lean_object* v_levelParams_1204_, lean_object* v_type_1205_, lean_object* v_induct_1206_, lean_object* v_cidx_1207_, lean_object* v_numParams_1208_, lean_object* v_numFields_1209_, lean_object* v_isUnsafe_1210_){
_start:
{
uint8_t v_isUnsafe_boxed_1211_; lean_object* v_res_1212_; 
v_isUnsafe_boxed_1211_ = lean_unbox(v_isUnsafe_1210_);
v_res_1212_ = lean_mk_constructor_val(v_name_1203_, v_levelParams_1204_, v_type_1205_, v_induct_1206_, v_cidx_1207_, v_numParams_1208_, v_numFields_1209_, v_isUnsafe_boxed_1211_);
return v_res_1212_;
}
}
LEAN_EXPORT uint8_t lean_constructor_val_is_unsafe(lean_object* v_v_1213_){
_start:
{
uint8_t v_isUnsafe_1214_; 
v_isUnsafe_1214_ = lean_ctor_get_uint8(v_v_1213_, sizeof(void*)*5);
return v_isUnsafe_1214_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstructorVal_isUnsafeEx___boxed(lean_object* v_v_1215_){
_start:
{
uint8_t v_res_1216_; lean_object* v_r_1217_; 
v_res_1216_ = lean_constructor_val_is_unsafe(v_v_1215_);
lean_dec_ref(v_v_1215_);
v_r_1217_ = lean_box(v_res_1216_);
return v_r_1217_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorRule_default___closed__0(void){
_start:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1218_ = lean_obj_once(&l_Lean_instInhabitedConstructor_default___closed__0, &l_Lean_instInhabitedConstructor_default___closed__0_once, _init_l_Lean_instInhabitedConstructor_default___closed__0);
v___x_1219_ = lean_unsigned_to_nat(0u);
v___x_1220_ = lean_box(0);
v___x_1221_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1220_);
lean_ctor_set(v___x_1221_, 1, v___x_1219_);
lean_ctor_set(v___x_1221_, 2, v___x_1218_);
return v___x_1221_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorRule_default(void){
_start:
{
lean_object* v___x_1222_; 
v___x_1222_ = lean_obj_once(&l_Lean_instInhabitedRecursorRule_default___closed__0, &l_Lean_instInhabitedRecursorRule_default___closed__0_once, _init_l_Lean_instInhabitedRecursorRule_default___closed__0);
return v___x_1222_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorRule(void){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l_Lean_instInhabitedRecursorRule_default;
return v___x_1223_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqRecursorRule_beq(lean_object* v_x_1224_, lean_object* v_x_1225_){
_start:
{
lean_object* v_ctor_1226_; lean_object* v_nfields_1227_; lean_object* v_rhs_1228_; lean_object* v_ctor_1229_; lean_object* v_nfields_1230_; lean_object* v_rhs_1231_; uint8_t v___x_1232_; 
v_ctor_1226_ = lean_ctor_get(v_x_1224_, 0);
v_nfields_1227_ = lean_ctor_get(v_x_1224_, 1);
v_rhs_1228_ = lean_ctor_get(v_x_1224_, 2);
v_ctor_1229_ = lean_ctor_get(v_x_1225_, 0);
v_nfields_1230_ = lean_ctor_get(v_x_1225_, 1);
v_rhs_1231_ = lean_ctor_get(v_x_1225_, 2);
v___x_1232_ = lean_name_eq(v_ctor_1226_, v_ctor_1229_);
if (v___x_1232_ == 0)
{
return v___x_1232_;
}
else
{
uint8_t v___x_1233_; 
v___x_1233_ = lean_nat_dec_eq(v_nfields_1227_, v_nfields_1230_);
if (v___x_1233_ == 0)
{
return v___x_1233_;
}
else
{
uint8_t v___x_1234_; 
v___x_1234_ = lean_expr_eqv(v_rhs_1228_, v_rhs_1231_);
return v___x_1234_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqRecursorRule_beq___boxed(lean_object* v_x_1235_, lean_object* v_x_1236_){
_start:
{
uint8_t v_res_1237_; lean_object* v_r_1238_; 
v_res_1237_ = l_Lean_instBEqRecursorRule_beq(v_x_1235_, v_x_1236_);
lean_dec_ref(v_x_1236_);
lean_dec_ref(v_x_1235_);
v_r_1238_ = lean_box(v_res_1237_);
return v_r_1238_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorVal_default___closed__0(void){
_start:
{
uint8_t v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1241_ = 0;
v___x_1242_ = lean_unsigned_to_nat(0u);
v___x_1243_ = lean_box(0);
v___x_1244_ = l_Lean_instInhabitedConstantVal_default;
v___x_1245_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
lean_ctor_set(v___x_1245_, 1, v___x_1243_);
lean_ctor_set(v___x_1245_, 2, v___x_1242_);
lean_ctor_set(v___x_1245_, 3, v___x_1242_);
lean_ctor_set(v___x_1245_, 4, v___x_1242_);
lean_ctor_set(v___x_1245_, 5, v___x_1242_);
lean_ctor_set(v___x_1245_, 6, v___x_1243_);
lean_ctor_set_uint8(v___x_1245_, sizeof(void*)*7, v___x_1241_);
lean_ctor_set_uint8(v___x_1245_, sizeof(void*)*7 + 1, v___x_1241_);
return v___x_1245_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorVal_default(void){
_start:
{
lean_object* v___x_1246_; 
v___x_1246_ = lean_obj_once(&l_Lean_instInhabitedRecursorVal_default___closed__0, &l_Lean_instInhabitedRecursorVal_default___closed__0_once, _init_l_Lean_instInhabitedRecursorVal_default___closed__0);
return v___x_1246_;
}
}
static lean_object* _init_l_Lean_instInhabitedRecursorVal(void){
_start:
{
lean_object* v___x_1247_; 
v___x_1247_ = l_Lean_instInhabitedRecursorVal_default;
return v___x_1247_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0(lean_object* v_x_1248_, lean_object* v_x_1249_){
_start:
{
if (!lean_is_scalar(v_x_1248_))
{
if (!lean_is_scalar(v_x_1249_))
{
lean_object* v_head_1253_; lean_object* v_tail_1254_; lean_object* v_head_1255_; lean_object* v_tail_1256_; uint8_t v___x_1257_; 
v_head_1253_ = lean_ctor_get(v_x_1248_, 0);
v_tail_1254_ = lean_ctor_get(v_x_1248_, 1);
v_head_1255_ = lean_ctor_get(v_x_1249_, 0);
v_tail_1256_ = lean_ctor_get(v_x_1249_, 1);
v___x_1257_ = l_Lean_instBEqRecursorRule_beq(v_head_1253_, v_head_1255_);
if (v___x_1257_ == 0)
{
return v___x_1257_;
}
else
{
v_x_1248_ = v_tail_1254_;
v_x_1249_ = v_tail_1256_;
goto _start;
}
}
else
{
uint8_t v___x_1252_; 
v___x_1252_ = 0;
return v___x_1252_;
}
}
else
{
if (!lean_is_scalar(v_x_1249_))
{
uint8_t v___x_1251_; 
v___x_1251_ = 0;
return v___x_1251_;
}
else
{
uint8_t v___x_1250_; 
v___x_1250_ = 1;
return v___x_1250_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0___boxed(lean_object* v_x_1259_, lean_object* v_x_1260_){
_start:
{
uint8_t v_res_1261_; lean_object* v_r_1262_; 
v_res_1261_ = l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0(v_x_1259_, v_x_1260_);
lean_dec(v_x_1260_);
lean_dec(v_x_1259_);
v_r_1262_ = lean_box(v_res_1261_);
return v_r_1262_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqRecursorVal_beq(lean_object* v_x_1263_, lean_object* v_x_1264_){
_start:
{
lean_object* v_toConstantVal_1265_; lean_object* v_all_1266_; lean_object* v_numParams_1267_; lean_object* v_numIndices_1268_; lean_object* v_numMotives_1269_; lean_object* v_numMinors_1270_; lean_object* v_rules_1271_; uint8_t v_k_1272_; uint8_t v_isUnsafe_1273_; lean_object* v_toConstantVal_1274_; lean_object* v_all_1275_; lean_object* v_numParams_1276_; lean_object* v_numIndices_1277_; lean_object* v_numMotives_1278_; lean_object* v_numMinors_1279_; lean_object* v_rules_1280_; uint8_t v_k_1281_; uint8_t v_isUnsafe_1282_; uint8_t v___y_1284_; uint8_t v___x_1285_; 
v_toConstantVal_1265_ = lean_ctor_get(v_x_1263_, 0);
v_all_1266_ = lean_ctor_get(v_x_1263_, 1);
v_numParams_1267_ = lean_ctor_get(v_x_1263_, 2);
v_numIndices_1268_ = lean_ctor_get(v_x_1263_, 3);
v_numMotives_1269_ = lean_ctor_get(v_x_1263_, 4);
v_numMinors_1270_ = lean_ctor_get(v_x_1263_, 5);
v_rules_1271_ = lean_ctor_get(v_x_1263_, 6);
v_k_1272_ = lean_ctor_get_uint8(v_x_1263_, sizeof(void*)*7);
v_isUnsafe_1273_ = lean_ctor_get_uint8(v_x_1263_, sizeof(void*)*7 + 1);
v_toConstantVal_1274_ = lean_ctor_get(v_x_1264_, 0);
v_all_1275_ = lean_ctor_get(v_x_1264_, 1);
v_numParams_1276_ = lean_ctor_get(v_x_1264_, 2);
v_numIndices_1277_ = lean_ctor_get(v_x_1264_, 3);
v_numMotives_1278_ = lean_ctor_get(v_x_1264_, 4);
v_numMinors_1279_ = lean_ctor_get(v_x_1264_, 5);
v_rules_1280_ = lean_ctor_get(v_x_1264_, 6);
v_k_1281_ = lean_ctor_get_uint8(v_x_1264_, sizeof(void*)*7);
v_isUnsafe_1282_ = lean_ctor_get_uint8(v_x_1264_, sizeof(void*)*7 + 1);
v___x_1285_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_1265_, v_toConstantVal_1274_);
if (v___x_1285_ == 0)
{
return v___x_1285_;
}
else
{
uint8_t v___x_1286_; 
v___x_1286_ = l_List_beq___at___00Lean_instBEqConstantVal_beq_spec__0(v_all_1266_, v_all_1275_);
if (v___x_1286_ == 0)
{
return v___x_1286_;
}
else
{
uint8_t v___x_1287_; 
v___x_1287_ = lean_nat_dec_eq(v_numParams_1267_, v_numParams_1276_);
if (v___x_1287_ == 0)
{
return v___x_1287_;
}
else
{
uint8_t v___x_1288_; 
v___x_1288_ = lean_nat_dec_eq(v_numIndices_1268_, v_numIndices_1277_);
if (v___x_1288_ == 0)
{
return v___x_1288_;
}
else
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_nat_dec_eq(v_numMotives_1269_, v_numMotives_1278_);
if (v___x_1289_ == 0)
{
return v___x_1289_;
}
else
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_nat_dec_eq(v_numMinors_1270_, v_numMinors_1279_);
if (v___x_1290_ == 0)
{
return v___x_1290_;
}
else
{
uint8_t v___x_1291_; 
v___x_1291_ = l_List_beq___at___00Lean_instBEqRecursorVal_beq_spec__0(v_rules_1271_, v_rules_1280_);
if (v___x_1291_ == 0)
{
return v___x_1291_;
}
else
{
if (v_k_1281_ == 0)
{
if (v_k_1272_ == 0)
{
v___y_1284_ = v___x_1291_;
goto v___jp_1283_;
}
else
{
return v_k_1281_;
}
}
else
{
if (v_k_1272_ == 0)
{
return v_k_1272_;
}
else
{
v___y_1284_ = v_k_1272_;
goto v___jp_1283_;
}
}
}
}
}
}
}
}
}
v___jp_1283_:
{
if (v_isUnsafe_1282_ == 0)
{
if (v_isUnsafe_1273_ == 0)
{
return v___y_1284_;
}
else
{
return v_isUnsafe_1282_;
}
}
else
{
return v_isUnsafe_1273_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqRecursorVal_beq___boxed(lean_object* v_x_1292_, lean_object* v_x_1293_){
_start:
{
uint8_t v_res_1294_; lean_object* v_r_1295_; 
v_res_1294_ = l_Lean_instBEqRecursorVal_beq(v_x_1292_, v_x_1293_);
lean_dec_ref(v_x_1293_);
lean_dec_ref(v_x_1292_);
v_r_1295_ = lean_box(v_res_1294_);
return v_r_1295_;
}
}
LEAN_EXPORT lean_object* lean_mk_recursor_val(lean_object* v_name_1298_, lean_object* v_levelParams_1299_, lean_object* v_type_1300_, lean_object* v_all_1301_, lean_object* v_numParams_1302_, lean_object* v_numIndices_1303_, lean_object* v_numMotives_1304_, lean_object* v_numMinors_1305_, lean_object* v_rules_1306_, uint8_t v_k_1307_, uint8_t v_isUnsafe_1308_){
_start:
{
lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1309_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1309_, 0, v_name_1298_);
lean_ctor_set(v___x_1309_, 1, v_levelParams_1299_);
lean_ctor_set(v___x_1309_, 2, v_type_1300_);
v___x_1310_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_1310_, 0, v___x_1309_);
lean_ctor_set(v___x_1310_, 1, v_all_1301_);
lean_ctor_set(v___x_1310_, 2, v_numParams_1302_);
lean_ctor_set(v___x_1310_, 3, v_numIndices_1303_);
lean_ctor_set(v___x_1310_, 4, v_numMotives_1304_);
lean_ctor_set(v___x_1310_, 5, v_numMinors_1305_);
lean_ctor_set(v___x_1310_, 6, v_rules_1306_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*7, v_k_1307_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*7 + 1, v_isUnsafe_1308_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRecursorValEx___boxed(lean_object* v_name_1311_, lean_object* v_levelParams_1312_, lean_object* v_type_1313_, lean_object* v_all_1314_, lean_object* v_numParams_1315_, lean_object* v_numIndices_1316_, lean_object* v_numMotives_1317_, lean_object* v_numMinors_1318_, lean_object* v_rules_1319_, lean_object* v_k_1320_, lean_object* v_isUnsafe_1321_){
_start:
{
uint8_t v_k_boxed_1322_; uint8_t v_isUnsafe_boxed_1323_; lean_object* v_res_1324_; 
v_k_boxed_1322_ = lean_unbox(v_k_1320_);
v_isUnsafe_boxed_1323_ = lean_unbox(v_isUnsafe_1321_);
v_res_1324_ = lean_mk_recursor_val(v_name_1311_, v_levelParams_1312_, v_type_1313_, v_all_1314_, v_numParams_1315_, v_numIndices_1316_, v_numMotives_1317_, v_numMinors_1318_, v_rules_1319_, v_k_boxed_1322_, v_isUnsafe_boxed_1323_);
return v_res_1324_;
}
}
LEAN_EXPORT uint8_t lean_recursor_k(lean_object* v_v_1325_){
_start:
{
uint8_t v_k_1326_; 
v_k_1326_ = lean_ctor_get_uint8(v_v_1325_, sizeof(void*)*7);
return v_k_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_kEx___boxed(lean_object* v_v_1327_){
_start:
{
uint8_t v_res_1328_; lean_object* v_r_1329_; 
v_res_1328_ = lean_recursor_k(v_v_1327_);
lean_dec_ref(v_v_1327_);
v_r_1329_ = lean_box(v_res_1328_);
return v_r_1329_;
}
}
LEAN_EXPORT uint8_t lean_recursor_is_unsafe(lean_object* v_v_1330_){
_start:
{
uint8_t v_isUnsafe_1331_; 
v_isUnsafe_1331_ = lean_ctor_get_uint8(v_v_1330_, sizeof(void*)*7 + 1);
return v_isUnsafe_1331_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_isUnsafeEx___boxed(lean_object* v_v_1332_){
_start:
{
uint8_t v_res_1333_; lean_object* v_r_1334_; 
v_res_1333_ = lean_recursor_is_unsafe(v_v_1332_);
lean_dec_ref(v_v_1332_);
v_r_1334_ = lean_box(v_res_1333_);
return v_r_1334_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorIdx(lean_object* v_v_1335_){
_start:
{
lean_object* v_numParams_1336_; lean_object* v_numIndices_1337_; lean_object* v_numMotives_1338_; lean_object* v_numMinors_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v_numParams_1336_ = lean_ctor_get(v_v_1335_, 2);
v_numIndices_1337_ = lean_ctor_get(v_v_1335_, 3);
v_numMotives_1338_ = lean_ctor_get(v_v_1335_, 4);
v_numMinors_1339_ = lean_ctor_get(v_v_1335_, 5);
v___x_1340_ = lean_nat_add(v_numParams_1336_, v_numMotives_1338_);
v___x_1341_ = lean_nat_add(v___x_1340_, v_numMinors_1339_);
lean_dec(v___x_1340_);
v___x_1342_ = lean_nat_add(v___x_1341_, v_numIndices_1337_);
lean_dec(v___x_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorIdx___boxed(lean_object* v_v_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Lean_RecursorVal_getMajorIdx(v_v_1343_);
lean_dec_ref(v_v_1343_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstIndexIdx(lean_object* v_v_1345_){
_start:
{
lean_object* v_numParams_1346_; lean_object* v_numMotives_1347_; lean_object* v_numMinors_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v_numParams_1346_ = lean_ctor_get(v_v_1345_, 2);
v_numMotives_1347_ = lean_ctor_get(v_v_1345_, 4);
v_numMinors_1348_ = lean_ctor_get(v_v_1345_, 5);
v___x_1349_ = lean_nat_add(v_numParams_1346_, v_numMotives_1347_);
v___x_1350_ = lean_nat_add(v___x_1349_, v_numMinors_1348_);
lean_dec(v___x_1349_);
return v___x_1350_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstIndexIdx___boxed(lean_object* v_v_1351_){
_start:
{
lean_object* v_res_1352_; 
v_res_1352_ = l_Lean_RecursorVal_getFirstIndexIdx(v_v_1351_);
lean_dec_ref(v_v_1351_);
return v_res_1352_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstMinorIdx(lean_object* v_v_1353_){
_start:
{
lean_object* v_numParams_1354_; lean_object* v_numMotives_1355_; lean_object* v___x_1356_; 
v_numParams_1354_ = lean_ctor_get(v_v_1353_, 2);
v_numMotives_1355_ = lean_ctor_get(v_v_1353_, 4);
v___x_1356_ = lean_nat_add(v_numParams_1354_, v_numMotives_1355_);
return v___x_1356_;
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getFirstMinorIdx___boxed(lean_object* v_v_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_Lean_RecursorVal_getFirstMinorIdx(v_v_1357_);
lean_dec_ref(v_v_1357_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Declaration_0__Lean_RecursorVal_getMajorInduct_go(lean_object* v_x_1359_, lean_object* v_x_1360_){
_start:
{
lean_object* v_zero_1361_; uint8_t v_isZero_1362_; 
v_zero_1361_ = lean_unsigned_to_nat(0u);
v_isZero_1362_ = lean_nat_dec_eq(v_x_1359_, v_zero_1361_);
if (v_isZero_1362_ == 1)
{
lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
lean_dec(v_x_1359_);
v___x_1363_ = l_Lean_Expr_bindingDomain_x21(v_x_1360_);
lean_dec_ref(v_x_1360_);
v___x_1364_ = l_Lean_Expr_getAppFn(v___x_1363_);
lean_dec_ref(v___x_1363_);
v___x_1365_ = l_Lean_Expr_constName_x21(v___x_1364_);
lean_dec_ref(v___x_1364_);
return v___x_1365_;
}
else
{
lean_object* v_one_1366_; lean_object* v_n_1367_; lean_object* v___x_1368_; 
v_one_1366_ = lean_unsigned_to_nat(1u);
v_n_1367_ = lean_nat_sub(v_x_1359_, v_one_1366_);
lean_dec(v_x_1359_);
v___x_1368_ = l_Lean_Expr_bindingBody_x21(v_x_1360_);
lean_dec_ref(v_x_1360_);
v_x_1359_ = v_n_1367_;
v_x_1360_ = v___x_1368_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_RecursorVal_getMajorInduct(lean_object* v_v_1370_){
_start:
{
lean_object* v_toConstantVal_1371_; lean_object* v_type_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
v_toConstantVal_1371_ = lean_ctor_get(v_v_1370_, 0);
v_type_1372_ = lean_ctor_get(v_toConstantVal_1371_, 2);
lean_inc_ref(v_type_1372_);
v___x_1373_ = l_Lean_RecursorVal_getMajorIdx(v_v_1370_);
lean_dec_ref(v_v_1370_);
v___x_1374_ = l___private_Lean_Declaration_0__Lean_RecursorVal_getMajorInduct_go(v___x_1373_, v_type_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorIdx___impl(uint8_t v_x_1375_){
_start:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; 
v___x_1376_ = lean_box(v_x_1375_);
v___x_1377_ = lean_obj_tag_nat(v___x_1376_);
lean_dec(v___x_1376_);
return v___x_1377_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorIdx___impl___boxed(lean_object* v_x_1378_){
_start:
{
uint8_t v_x_4__boxed_1379_; lean_object* v_res_1380_; 
v_x_4__boxed_1379_ = lean_unbox(v_x_1378_);
v_res_1380_ = l_Lean_QuotKind_ctorIdx___impl(v_x_4__boxed_1379_);
return v_res_1380_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___redArg(lean_object* v_k_1381_){
_start:
{
lean_inc(v_k_1381_);
return v_k_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___redArg___boxed(lean_object* v_k_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_QuotKind_ctorElim___redArg(v_k_1382_);
lean_dec(v_k_1382_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim(lean_object* v_motive_1384_, lean_object* v_ctorIdx_1385_, uint8_t v_t_1386_, lean_object* v_h_1387_, lean_object* v_k_1388_){
_start:
{
lean_inc(v_k_1388_);
return v_k_1388_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctorElim___boxed(lean_object* v_motive_1389_, lean_object* v_ctorIdx_1390_, lean_object* v_t_1391_, lean_object* v_h_1392_, lean_object* v_k_1393_){
_start:
{
uint8_t v_t_boxed_1394_; lean_object* v_res_1395_; 
v_t_boxed_1394_ = lean_unbox(v_t_1391_);
v_res_1395_ = l_Lean_QuotKind_ctorElim(v_motive_1389_, v_ctorIdx_1390_, v_t_boxed_1394_, v_h_1392_, v_k_1393_);
lean_dec(v_k_1393_);
lean_dec(v_ctorIdx_1390_);
return v_res_1395_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___redArg(lean_object* v_type_1396_){
_start:
{
lean_inc(v_type_1396_);
return v_type_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___redArg___boxed(lean_object* v_type_1397_){
_start:
{
lean_object* v_res_1398_; 
v_res_1398_ = l_Lean_QuotKind_type_elim___redArg(v_type_1397_);
lean_dec(v_type_1397_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim(lean_object* v_motive_1399_, uint8_t v_t_1400_, lean_object* v_h_1401_, lean_object* v_type_1402_){
_start:
{
lean_inc(v_type_1402_);
return v_type_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_type_elim___boxed(lean_object* v_motive_1403_, lean_object* v_t_1404_, lean_object* v_h_1405_, lean_object* v_type_1406_){
_start:
{
uint8_t v_t_boxed_1407_; lean_object* v_res_1408_; 
v_t_boxed_1407_ = lean_unbox(v_t_1404_);
v_res_1408_ = l_Lean_QuotKind_type_elim(v_motive_1403_, v_t_boxed_1407_, v_h_1405_, v_type_1406_);
lean_dec(v_type_1406_);
return v_res_1408_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___redArg(lean_object* v_ctor_1409_){
_start:
{
lean_inc(v_ctor_1409_);
return v_ctor_1409_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___redArg___boxed(lean_object* v_ctor_1410_){
_start:
{
lean_object* v_res_1411_; 
v_res_1411_ = l_Lean_QuotKind_ctor_elim___redArg(v_ctor_1410_);
lean_dec(v_ctor_1410_);
return v_res_1411_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim(lean_object* v_motive_1412_, uint8_t v_t_1413_, lean_object* v_h_1414_, lean_object* v_ctor_1415_){
_start:
{
lean_inc(v_ctor_1415_);
return v_ctor_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ctor_elim___boxed(lean_object* v_motive_1416_, lean_object* v_t_1417_, lean_object* v_h_1418_, lean_object* v_ctor_1419_){
_start:
{
uint8_t v_t_boxed_1420_; lean_object* v_res_1421_; 
v_t_boxed_1420_ = lean_unbox(v_t_1417_);
v_res_1421_ = l_Lean_QuotKind_ctor_elim(v_motive_1416_, v_t_boxed_1420_, v_h_1418_, v_ctor_1419_);
lean_dec(v_ctor_1419_);
return v_res_1421_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___redArg(lean_object* v_lift_1422_){
_start:
{
lean_inc(v_lift_1422_);
return v_lift_1422_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___redArg___boxed(lean_object* v_lift_1423_){
_start:
{
lean_object* v_res_1424_; 
v_res_1424_ = l_Lean_QuotKind_lift_elim___redArg(v_lift_1423_);
lean_dec(v_lift_1423_);
return v_res_1424_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim(lean_object* v_motive_1425_, uint8_t v_t_1426_, lean_object* v_h_1427_, lean_object* v_lift_1428_){
_start:
{
lean_inc(v_lift_1428_);
return v_lift_1428_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_lift_elim___boxed(lean_object* v_motive_1429_, lean_object* v_t_1430_, lean_object* v_h_1431_, lean_object* v_lift_1432_){
_start:
{
uint8_t v_t_boxed_1433_; lean_object* v_res_1434_; 
v_t_boxed_1433_ = lean_unbox(v_t_1430_);
v_res_1434_ = l_Lean_QuotKind_lift_elim(v_motive_1429_, v_t_boxed_1433_, v_h_1431_, v_lift_1432_);
lean_dec(v_lift_1432_);
return v_res_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___redArg(lean_object* v_ind_1435_){
_start:
{
lean_inc(v_ind_1435_);
return v_ind_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___redArg___boxed(lean_object* v_ind_1436_){
_start:
{
lean_object* v_res_1437_; 
v_res_1437_ = l_Lean_QuotKind_ind_elim___redArg(v_ind_1436_);
lean_dec(v_ind_1436_);
return v_res_1437_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim(lean_object* v_motive_1438_, uint8_t v_t_1439_, lean_object* v_h_1440_, lean_object* v_ind_1441_){
_start:
{
lean_inc(v_ind_1441_);
return v_ind_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_QuotKind_ind_elim___boxed(lean_object* v_motive_1442_, lean_object* v_t_1443_, lean_object* v_h_1444_, lean_object* v_ind_1445_){
_start:
{
uint8_t v_t_boxed_1446_; lean_object* v_res_1447_; 
v_t_boxed_1446_ = lean_unbox(v_t_1443_);
v_res_1447_ = l_Lean_QuotKind_ind_elim(v_motive_1442_, v_t_boxed_1446_, v_h_1444_, v_ind_1445_);
lean_dec(v_ind_1445_);
return v_res_1447_;
}
}
static uint8_t _init_l_Lean_instInhabitedQuotKind_default(void){
_start:
{
uint8_t v___x_1448_; 
v___x_1448_ = 0;
return v___x_1448_;
}
}
static uint8_t _init_l_Lean_instInhabitedQuotKind(void){
_start:
{
uint8_t v___x_1449_; 
v___x_1449_ = 0;
return v___x_1449_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqQuotKind_beq(uint8_t v_x_1450_, uint8_t v_y_1451_){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v___x_1456_; 
v___x_1452_ = lean_box(v_x_1450_);
v___x_1453_ = lean_obj_tag_nat(v___x_1452_);
lean_dec(v___x_1452_);
v___x_1454_ = lean_box(v_y_1451_);
v___x_1455_ = lean_obj_tag_nat(v___x_1454_);
lean_dec(v___x_1454_);
v___x_1456_ = lean_nat_dec_eq(v___x_1453_, v___x_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqQuotKind_beq___boxed(lean_object* v_x_1457_, lean_object* v_y_1458_){
_start:
{
uint8_t v_x_24__boxed_1459_; uint8_t v_y_25__boxed_1460_; uint8_t v_res_1461_; lean_object* v_r_1462_; 
v_x_24__boxed_1459_ = lean_unbox(v_x_1457_);
v_y_25__boxed_1460_ = lean_unbox(v_y_1458_);
v_res_1461_ = l_Lean_instBEqQuotKind_beq(v_x_24__boxed_1459_, v_y_25__boxed_1460_);
v_r_1462_ = lean_box(v_res_1461_);
return v_r_1462_;
}
}
static lean_object* _init_l_Lean_instInhabitedQuotVal_default___closed__0(void){
_start:
{
uint8_t v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1465_ = 0;
v___x_1466_ = l_Lean_instInhabitedConstantVal_default;
v___x_1467_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set_uint8(v___x_1467_, sizeof(void*)*1, v___x_1465_);
return v___x_1467_;
}
}
static lean_object* _init_l_Lean_instInhabitedQuotVal_default(void){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = lean_obj_once(&l_Lean_instInhabitedQuotVal_default___closed__0, &l_Lean_instInhabitedQuotVal_default___closed__0_once, _init_l_Lean_instInhabitedQuotVal_default___closed__0);
return v___x_1468_;
}
}
static lean_object* _init_l_Lean_instInhabitedQuotVal(void){
_start:
{
lean_object* v___x_1469_; 
v___x_1469_ = l_Lean_instInhabitedQuotVal_default;
return v___x_1469_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqQuotVal_beq(lean_object* v_x_1470_, lean_object* v_x_1471_){
_start:
{
lean_object* v_toConstantVal_1472_; uint8_t v_kind_1473_; lean_object* v_toConstantVal_1474_; uint8_t v_kind_1475_; uint8_t v___x_1476_; 
v_toConstantVal_1472_ = lean_ctor_get(v_x_1470_, 0);
v_kind_1473_ = lean_ctor_get_uint8(v_x_1470_, sizeof(void*)*1);
v_toConstantVal_1474_ = lean_ctor_get(v_x_1471_, 0);
v_kind_1475_ = lean_ctor_get_uint8(v_x_1471_, sizeof(void*)*1);
v___x_1476_ = l_Lean_instBEqConstantVal_beq(v_toConstantVal_1472_, v_toConstantVal_1474_);
if (v___x_1476_ == 0)
{
return v___x_1476_;
}
else
{
uint8_t v___x_1477_; 
v___x_1477_ = l_Lean_instBEqQuotKind_beq(v_kind_1473_, v_kind_1475_);
return v___x_1477_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqQuotVal_beq___boxed(lean_object* v_x_1478_, lean_object* v_x_1479_){
_start:
{
uint8_t v_res_1480_; lean_object* v_r_1481_; 
v_res_1480_ = l_Lean_instBEqQuotVal_beq(v_x_1478_, v_x_1479_);
lean_dec_ref(v_x_1479_);
lean_dec_ref(v_x_1478_);
v_r_1481_ = lean_box(v_res_1480_);
return v_r_1481_;
}
}
LEAN_EXPORT lean_object* lean_mk_quot_val(lean_object* v_name_1484_, lean_object* v_levelParams_1485_, lean_object* v_type_1486_, uint8_t v_kind_1487_){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1488_, 0, v_name_1484_);
lean_ctor_set(v___x_1488_, 1, v_levelParams_1485_);
lean_ctor_set(v___x_1488_, 2, v_type_1486_);
v___x_1489_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set_uint8(v___x_1489_, sizeof(void*)*1, v_kind_1487_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkQuotValEx___boxed(lean_object* v_name_1490_, lean_object* v_levelParams_1491_, lean_object* v_type_1492_, lean_object* v_kind_1493_){
_start:
{
uint8_t v_kind_boxed_1494_; lean_object* v_res_1495_; 
v_kind_boxed_1494_ = lean_unbox(v_kind_1493_);
v_res_1495_ = lean_mk_quot_val(v_name_1490_, v_levelParams_1491_, v_type_1492_, v_kind_boxed_1494_);
return v_res_1495_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorIdx___impl(lean_object* v_x_1496_){
_start:
{
lean_object* v___x_1497_; 
v___x_1497_ = lean_obj_tag_nat(v_x_1496_);
return v___x_1497_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorIdx___impl___boxed(lean_object* v_x_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_Lean_ConstantInfo_ctorIdx___impl(v_x_1498_);
lean_dec_ref(v_x_1498_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim___redArg(lean_object* v_t_1500_, lean_object* v_k_1501_){
_start:
{
lean_object* v_val_1502_; lean_object* v___x_1503_; 
v_val_1502_ = lean_ctor_get(v_t_1500_, 0);
lean_inc_ref(v_val_1502_);
lean_dec_ref(v_t_1500_);
v___x_1503_ = lean_apply_1(v_k_1501_, v_val_1502_);
return v___x_1503_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim(lean_object* v_motive_1504_, lean_object* v_ctorIdx_1505_, lean_object* v_t_1506_, lean_object* v_h_1507_, lean_object* v_k_1508_){
_start:
{
lean_object* v___x_1509_; 
v___x_1509_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1506_, v_k_1508_);
return v___x_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorElim___boxed(lean_object* v_motive_1510_, lean_object* v_ctorIdx_1511_, lean_object* v_t_1512_, lean_object* v_h_1513_, lean_object* v_k_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_ConstantInfo_ctorElim(v_motive_1510_, v_ctorIdx_1511_, v_t_1512_, v_h_1513_, v_k_1514_);
lean_dec(v_ctorIdx_1511_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_axiomInfo_elim___redArg(lean_object* v_t_1516_, lean_object* v_axiomInfo_1517_){
_start:
{
lean_object* v___x_1518_; 
v___x_1518_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1516_, v_axiomInfo_1517_);
return v___x_1518_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_axiomInfo_elim(lean_object* v_motive_1519_, lean_object* v_t_1520_, lean_object* v_h_1521_, lean_object* v_axiomInfo_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1520_, v_axiomInfo_1522_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_defnInfo_elim___redArg(lean_object* v_t_1524_, lean_object* v_defnInfo_1525_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1524_, v_defnInfo_1525_);
return v___x_1526_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_defnInfo_elim(lean_object* v_motive_1527_, lean_object* v_t_1528_, lean_object* v_h_1529_, lean_object* v_defnInfo_1530_){
_start:
{
lean_object* v___x_1531_; 
v___x_1531_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1528_, v_defnInfo_1530_);
return v___x_1531_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_thmInfo_elim___redArg(lean_object* v_t_1532_, lean_object* v_thmInfo_1533_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1532_, v_thmInfo_1533_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_thmInfo_elim(lean_object* v_motive_1535_, lean_object* v_t_1536_, lean_object* v_h_1537_, lean_object* v_thmInfo_1538_){
_start:
{
lean_object* v___x_1539_; 
v___x_1539_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1536_, v_thmInfo_1538_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_opaqueInfo_elim___redArg(lean_object* v_t_1540_, lean_object* v_opaqueInfo_1541_){
_start:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1540_, v_opaqueInfo_1541_);
return v___x_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_opaqueInfo_elim(lean_object* v_motive_1543_, lean_object* v_t_1544_, lean_object* v_h_1545_, lean_object* v_opaqueInfo_1546_){
_start:
{
lean_object* v___x_1547_; 
v___x_1547_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1544_, v_opaqueInfo_1546_);
return v___x_1547_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_quotInfo_elim___redArg(lean_object* v_t_1548_, lean_object* v_quotInfo_1549_){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1548_, v_quotInfo_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_quotInfo_elim(lean_object* v_motive_1551_, lean_object* v_t_1552_, lean_object* v_h_1553_, lean_object* v_quotInfo_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1552_, v_quotInfo_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductInfo_elim___redArg(lean_object* v_t_1556_, lean_object* v_inductInfo_1557_){
_start:
{
lean_object* v___x_1558_; 
v___x_1558_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1556_, v_inductInfo_1557_);
return v___x_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductInfo_elim(lean_object* v_motive_1559_, lean_object* v_t_1560_, lean_object* v_h_1561_, lean_object* v_inductInfo_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1560_, v_inductInfo_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorInfo_elim___redArg(lean_object* v_t_1564_, lean_object* v_ctorInfo_1565_){
_start:
{
lean_object* v___x_1566_; 
v___x_1566_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1564_, v_ctorInfo_1565_);
return v___x_1566_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_ctorInfo_elim(lean_object* v_motive_1567_, lean_object* v_t_1568_, lean_object* v_h_1569_, lean_object* v_ctorInfo_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1568_, v_ctorInfo_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_recInfo_elim___redArg(lean_object* v_t_1572_, lean_object* v_recInfo_1573_){
_start:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1572_, v_recInfo_1573_);
return v___x_1574_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_recInfo_elim(lean_object* v_motive_1575_, lean_object* v_t_1576_, lean_object* v_h_1577_, lean_object* v_recInfo_1578_){
_start:
{
lean_object* v___x_1579_; 
v___x_1579_ = l_Lean_ConstantInfo_ctorElim___redArg(v_t_1576_, v_recInfo_1578_);
return v___x_1579_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantInfo_default___closed__0(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = l_Lean_instInhabitedAxiomVal_default;
v___x_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1580_);
return v___x_1581_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantInfo_default(void){
_start:
{
lean_object* v___x_1582_; 
v___x_1582_ = lean_obj_once(&l_Lean_instInhabitedConstantInfo_default___closed__0, &l_Lean_instInhabitedConstantInfo_default___closed__0_once, _init_l_Lean_instInhabitedConstantInfo_default___closed__0);
return v___x_1582_;
}
}
static lean_object* _init_l_Lean_instInhabitedConstantInfo(void){
_start:
{
lean_object* v___x_1583_; 
v___x_1583_ = l_Lean_instInhabitedConstantInfo_default;
return v___x_1583_;
}
}
LEAN_EXPORT uint8_t l_Lean_instBEqConstantInfo_beq(lean_object* v_x_1584_, lean_object* v_x_1585_){
_start:
{
switch(lean_ptr_tag(v_x_1584_))
{
case 0:
{
if (lean_ptr_tag(v_x_1585_) == 0)
{
lean_object* v_val_1586_; lean_object* v_val_1587_; uint8_t v___x_1588_; 
v_val_1586_ = lean_ctor_get(v_x_1584_, 0);
v_val_1587_ = lean_ctor_get(v_x_1585_, 0);
v___x_1588_ = l_Lean_instBEqAxiomVal_beq(v_val_1586_, v_val_1587_);
return v___x_1588_;
}
else
{
uint8_t v___x_1589_; 
v___x_1589_ = 0;
return v___x_1589_;
}
}
case 1:
{
if (lean_ptr_tag(v_x_1585_) == 1)
{
lean_object* v_val_1590_; lean_object* v_val_1591_; uint8_t v___x_1592_; 
v_val_1590_ = lean_ctor_get(v_x_1584_, 0);
v_val_1591_ = lean_ctor_get(v_x_1585_, 0);
v___x_1592_ = l_Lean_instBEqDefinitionVal_beq(v_val_1590_, v_val_1591_);
return v___x_1592_;
}
else
{
uint8_t v___x_1593_; 
v___x_1593_ = 0;
return v___x_1593_;
}
}
case 2:
{
if (lean_ptr_tag(v_x_1585_) == 2)
{
lean_object* v_val_1594_; lean_object* v_val_1595_; uint8_t v___x_1596_; 
v_val_1594_ = lean_ctor_get(v_x_1584_, 0);
v_val_1595_ = lean_ctor_get(v_x_1585_, 0);
v___x_1596_ = l_Lean_instBEqTheoremVal_beq(v_val_1594_, v_val_1595_);
return v___x_1596_;
}
else
{
uint8_t v___x_1597_; 
v___x_1597_ = 0;
return v___x_1597_;
}
}
case 3:
{
if (lean_ptr_tag(v_x_1585_) == 3)
{
lean_object* v_val_1598_; lean_object* v_val_1599_; uint8_t v___x_1600_; 
v_val_1598_ = lean_ctor_get(v_x_1584_, 0);
v_val_1599_ = lean_ctor_get(v_x_1585_, 0);
v___x_1600_ = l_Lean_instBEqOpaqueVal_beq(v_val_1598_, v_val_1599_);
return v___x_1600_;
}
else
{
uint8_t v___x_1601_; 
v___x_1601_ = 0;
return v___x_1601_;
}
}
case 4:
{
if (lean_ptr_tag(v_x_1585_) == 4)
{
lean_object* v_val_1602_; lean_object* v_val_1603_; uint8_t v___x_1604_; 
v_val_1602_ = lean_ctor_get(v_x_1584_, 0);
v_val_1603_ = lean_ctor_get(v_x_1585_, 0);
v___x_1604_ = l_Lean_instBEqQuotVal_beq(v_val_1602_, v_val_1603_);
return v___x_1604_;
}
else
{
uint8_t v___x_1605_; 
v___x_1605_ = 0;
return v___x_1605_;
}
}
case 5:
{
if (lean_ptr_tag(v_x_1585_) == 5)
{
lean_object* v_val_1606_; lean_object* v_val_1607_; uint8_t v___x_1608_; 
v_val_1606_ = lean_ctor_get(v_x_1584_, 0);
v_val_1607_ = lean_ctor_get(v_x_1585_, 0);
v___x_1608_ = l_Lean_instBEqInductiveVal_beq(v_val_1606_, v_val_1607_);
return v___x_1608_;
}
else
{
uint8_t v___x_1609_; 
v___x_1609_ = 0;
return v___x_1609_;
}
}
case 6:
{
if (lean_ptr_tag(v_x_1585_) == 6)
{
lean_object* v_val_1610_; lean_object* v_val_1611_; uint8_t v___x_1612_; 
v_val_1610_ = lean_ctor_get(v_x_1584_, 0);
v_val_1611_ = lean_ctor_get(v_x_1585_, 0);
v___x_1612_ = l_Lean_instBEqConstructorVal_beq(v_val_1610_, v_val_1611_);
return v___x_1612_;
}
else
{
uint8_t v___x_1613_; 
v___x_1613_ = 0;
return v___x_1613_;
}
}
case 7:
{
if (lean_ptr_tag(v_x_1585_) == 7)
{
lean_object* v_val_1614_; lean_object* v_val_1615_; uint8_t v___x_1616_; 
v_val_1614_ = lean_ctor_get(v_x_1584_, 0);
v_val_1615_ = lean_ctor_get(v_x_1585_, 0);
v___x_1616_ = l_Lean_instBEqRecursorVal_beq(v_val_1614_, v_val_1615_);
return v___x_1616_;
}
else
{
uint8_t v___x_1617_; 
v___x_1617_ = 0;
return v___x_1617_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instBEqConstantInfo_beq___boxed(lean_object* v_x_1618_, lean_object* v_x_1619_){
_start:
{
uint8_t v_res_1620_; lean_object* v_r_1621_; 
v_res_1620_ = l_Lean_instBEqConstantInfo_beq(v_x_1618_, v_x_1619_);
lean_dec_ref(v_x_1619_);
lean_dec_ref(v_x_1618_);
v_r_1621_ = lean_box(v_res_1620_);
return v_r_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_toConstantVal(lean_object* v_x_1624_){
_start:
{
lean_object* v_val_1625_; lean_object* v_toConstantVal_1626_; 
v_val_1625_ = lean_ctor_get(v_x_1624_, 0);
v_toConstantVal_1626_ = lean_ctor_get(v_val_1625_, 0);
lean_inc_ref(v_toConstantVal_1626_);
return v_toConstantVal_1626_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_toConstantVal___boxed(lean_object* v_x_1627_){
_start:
{
lean_object* v_res_1628_; 
v_res_1628_ = l_Lean_ConstantInfo_toConstantVal(v_x_1627_);
lean_dec_ref(v_x_1627_);
return v_res_1628_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object* v_x_1629_){
_start:
{
switch(lean_ptr_tag(v_x_1629_))
{
case 0:
{
lean_object* v_val_1630_; uint8_t v_isUnsafe_1631_; 
v_val_1630_ = lean_ctor_get(v_x_1629_, 0);
v_isUnsafe_1631_ = lean_ctor_get_uint8(v_val_1630_, sizeof(void*)*1);
return v_isUnsafe_1631_;
}
case 1:
{
lean_object* v_val_1632_; uint8_t v_safety_1633_; uint8_t v___x_1634_; uint8_t v___x_1635_; 
v_val_1632_ = lean_ctor_get(v_x_1629_, 0);
v_safety_1633_ = lean_ctor_get_uint8(v_val_1632_, sizeof(void*)*4);
v___x_1634_ = 0;
v___x_1635_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_1633_, v___x_1634_);
return v___x_1635_;
}
case 3:
{
lean_object* v_val_1636_; uint8_t v_isUnsafe_1637_; 
v_val_1636_ = lean_ctor_get(v_x_1629_, 0);
v_isUnsafe_1637_ = lean_ctor_get_uint8(v_val_1636_, sizeof(void*)*3);
return v_isUnsafe_1637_;
}
case 5:
{
lean_object* v_val_1638_; uint8_t v_isUnsafe_1639_; 
v_val_1638_ = lean_ctor_get(v_x_1629_, 0);
v_isUnsafe_1639_ = lean_ctor_get_uint8(v_val_1638_, sizeof(void*)*6 + 1);
return v_isUnsafe_1639_;
}
case 6:
{
lean_object* v_val_1640_; uint8_t v_isUnsafe_1641_; 
v_val_1640_ = lean_ctor_get(v_x_1629_, 0);
v_isUnsafe_1641_ = lean_ctor_get_uint8(v_val_1640_, sizeof(void*)*5);
return v_isUnsafe_1641_;
}
case 7:
{
lean_object* v_val_1642_; uint8_t v_isUnsafe_1643_; 
v_val_1642_ = lean_ctor_get(v_x_1629_, 0);
v_isUnsafe_1643_ = lean_ctor_get_uint8(v_val_1642_, sizeof(void*)*7 + 1);
return v_isUnsafe_1643_;
}
default: 
{
uint8_t v___x_1644_; 
v___x_1644_ = 0;
return v___x_1644_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isUnsafe___boxed(lean_object* v_x_1645_){
_start:
{
uint8_t v_res_1646_; lean_object* v_r_1647_; 
v_res_1646_ = l_Lean_ConstantInfo_isUnsafe(v_x_1645_);
lean_dec_ref(v_x_1645_);
v_r_1647_ = lean_box(v_res_1646_);
return v_r_1647_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isPartial(lean_object* v_x_1648_){
_start:
{
if (lean_ptr_tag(v_x_1648_) == 1)
{
lean_object* v_val_1649_; uint8_t v_safety_1650_; uint8_t v___x_1651_; uint8_t v___x_1652_; 
v_val_1649_ = lean_ctor_get(v_x_1648_, 0);
v_safety_1650_ = lean_ctor_get_uint8(v_val_1649_, sizeof(void*)*4);
v___x_1651_ = 2;
v___x_1652_ = l_Lean_instBEqDefinitionSafety_beq(v_safety_1650_, v___x_1651_);
return v___x_1652_;
}
else
{
uint8_t v___x_1653_; 
v___x_1653_ = 0;
return v___x_1653_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isPartial___boxed(lean_object* v_x_1654_){
_start:
{
uint8_t v_res_1655_; lean_object* v_r_1656_; 
v_res_1655_ = l_Lean_ConstantInfo_isPartial(v_x_1654_);
lean_dec_ref(v_x_1654_);
v_r_1656_ = lean_box(v_res_1655_);
return v_r_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_name(lean_object* v_d_1657_){
_start:
{
lean_object* v___x_1658_; lean_object* v_name_1659_; 
v___x_1658_ = l_Lean_ConstantInfo_toConstantVal(v_d_1657_);
v_name_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_name_1659_);
lean_dec_ref(v___x_1658_);
return v_name_1659_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_name___boxed(lean_object* v_d_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l_Lean_ConstantInfo_name(v_d_1660_);
lean_dec_ref(v_d_1660_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_levelParams(lean_object* v_d_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v_levelParams_1664_; 
v___x_1663_ = l_Lean_ConstantInfo_toConstantVal(v_d_1662_);
v_levelParams_1664_ = lean_ctor_get(v___x_1663_, 1);
lean_inc(v_levelParams_1664_);
lean_dec_ref(v___x_1663_);
return v_levelParams_1664_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_levelParams___boxed(lean_object* v_d_1665_){
_start:
{
lean_object* v_res_1666_; 
v_res_1666_ = l_Lean_ConstantInfo_levelParams(v_d_1665_);
lean_dec_ref(v_d_1665_);
return v_res_1666_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_numLevelParams(lean_object* v_d_1667_){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1668_ = l_Lean_ConstantInfo_levelParams(v_d_1667_);
v___x_1669_ = l_List_lengthTR___redArg(v___x_1668_);
lean_dec(v___x_1668_);
return v___x_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_numLevelParams___boxed(lean_object* v_d_1670_){
_start:
{
lean_object* v_res_1671_; 
v_res_1671_ = l_Lean_ConstantInfo_numLevelParams(v_d_1670_);
lean_dec_ref(v_d_1670_);
return v_res_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_type(lean_object* v_d_1672_){
_start:
{
lean_object* v___x_1673_; lean_object* v_type_1674_; 
v___x_1673_ = l_Lean_ConstantInfo_toConstantVal(v_d_1672_);
v_type_1674_ = lean_ctor_get(v___x_1673_, 2);
lean_inc_ref(v_type_1674_);
lean_dec_ref(v___x_1673_);
return v_type_1674_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_type___boxed(lean_object* v_d_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Lean_ConstantInfo_type(v_d_1675_);
lean_dec_ref(v_d_1675_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x3f(lean_object* v_info_1677_, uint8_t v_allowOpaque_1678_){
_start:
{
switch(lean_ptr_tag(v_info_1677_))
{
case 1:
{
lean_object* v_val_1679_; lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1687_; 
v_val_1679_ = lean_ctor_get(v_info_1677_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_info_1677_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1681_ = v_info_1677_;
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
else
{
lean_inc(v_val_1679_);
lean_dec(v_info_1677_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v_value_1683_; lean_object* v___x_1685_; 
v_value_1683_ = lean_ctor_get(v_val_1679_, 1);
lean_inc_ref(v_value_1683_);
lean_dec_ref(v_val_1679_);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v_value_1683_);
v___x_1685_ = v___x_1681_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v_value_1683_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
case 2:
{
lean_object* v_val_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1697_; 
v_val_1688_ = lean_ctor_get(v_info_1677_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v_info_1677_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1690_ = v_info_1677_;
v_isShared_1691_ = v_isSharedCheck_1697_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_val_1688_);
lean_dec(v_info_1677_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1697_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
if (v_allowOpaque_1678_ == 0)
{
lean_object* v___x_1692_; 
lean_del_object(v___x_1690_);
lean_dec_ref(v_val_1688_);
v___x_1692_ = lean_box(0);
return v___x_1692_;
}
else
{
lean_object* v_value_1693_; lean_object* v___x_1695_; 
v_value_1693_ = lean_ctor_get(v_val_1688_, 1);
lean_inc_ref(v_value_1693_);
lean_dec_ref(v_val_1688_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set_tag(v___x_1690_, 1);
lean_ctor_set(v___x_1690_, 0, v_value_1693_);
v___x_1695_ = v___x_1690_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_value_1693_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
case 3:
{
lean_object* v_val_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1707_; 
v_val_1698_ = lean_ctor_get(v_info_1677_, 0);
v_isSharedCheck_1707_ = !lean_is_exclusive(v_info_1677_);
if (v_isSharedCheck_1707_ == 0)
{
v___x_1700_ = v_info_1677_;
v_isShared_1701_ = v_isSharedCheck_1707_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_val_1698_);
lean_dec(v_info_1677_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1707_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
if (v_allowOpaque_1678_ == 0)
{
lean_object* v___x_1702_; 
lean_del_object(v___x_1700_);
lean_dec_ref(v_val_1698_);
v___x_1702_ = lean_box(0);
return v___x_1702_;
}
else
{
lean_object* v_value_1703_; lean_object* v___x_1705_; 
v_value_1703_ = lean_ctor_get(v_val_1698_, 1);
lean_inc_ref(v_value_1703_);
lean_dec_ref(v_val_1698_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set_tag(v___x_1700_, 1);
lean_ctor_set(v___x_1700_, 0, v_value_1703_);
v___x_1705_ = v___x_1700_;
goto v_reusejp_1704_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v_value_1703_);
v___x_1705_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1704_;
}
v_reusejp_1704_:
{
return v___x_1705_;
}
}
}
}
default: 
{
lean_object* v___x_1708_; 
lean_dec_ref(v_info_1677_);
v___x_1708_ = lean_box(0);
return v___x_1708_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x3f___boxed(lean_object* v_info_1709_, lean_object* v_allowOpaque_1710_){
_start:
{
uint8_t v_allowOpaque_boxed_1711_; lean_object* v_res_1712_; 
v_allowOpaque_boxed_1711_ = lean_unbox(v_allowOpaque_1710_);
v_res_1712_ = l_Lean_ConstantInfo_value_x3f(v_info_1709_, v_allowOpaque_boxed_1711_);
return v_res_1712_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_hasValue(lean_object* v_info_1713_, uint8_t v_allowOpaque_1714_){
_start:
{
switch(lean_ptr_tag(v_info_1713_))
{
case 1:
{
uint8_t v___x_1715_; 
v___x_1715_ = 1;
return v___x_1715_;
}
case 2:
{
return v_allowOpaque_1714_;
}
case 3:
{
return v_allowOpaque_1714_;
}
default: 
{
uint8_t v___x_1716_; 
v___x_1716_ = 0;
return v___x_1716_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hasValue___boxed(lean_object* v_info_1717_, lean_object* v_allowOpaque_1718_){
_start:
{
uint8_t v_allowOpaque_boxed_1719_; uint8_t v_res_1720_; lean_object* v_r_1721_; 
v_allowOpaque_boxed_1719_ = lean_unbox(v_allowOpaque_1718_);
v_res_1720_ = l_Lean_ConstantInfo_hasValue(v_info_1717_, v_allowOpaque_boxed_1719_);
lean_dec_ref(v_info_1717_);
v_r_1721_ = lean_box(v_res_1720_);
return v_r_1721_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ConstantInfo_value_x21_spec__0(lean_object* v_msg_1722_){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1723_ = l_Lean_instInhabitedExpr;
v___x_1724_ = lean_panic_fn_borrowed(v___x_1723_, v_msg_1722_);
return v___x_1724_;
}
}
static lean_object* _init_l_Lean_ConstantInfo_value_x21___closed__2(void){
_start:
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
v___x_1727_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__1));
v___x_1728_ = lean_unsigned_to_nat(62u);
v___x_1729_ = lean_unsigned_to_nat(525u);
v___x_1730_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__0));
v___x_1731_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__0));
v___x_1732_ = l_mkPanicMessageWithDecl(v___x_1731_, v___x_1730_, v___x_1729_, v___x_1728_, v___x_1727_);
return v___x_1732_;
}
}
static lean_object* _init_l_Lean_ConstantInfo_value_x21___closed__3(void){
_start:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; 
v___x_1733_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__1));
v___x_1734_ = lean_unsigned_to_nat(62u);
v___x_1735_ = lean_unsigned_to_nat(526u);
v___x_1736_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__0));
v___x_1737_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__0));
v___x_1738_ = l_mkPanicMessageWithDecl(v___x_1737_, v___x_1736_, v___x_1735_, v___x_1734_, v___x_1733_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x21(lean_object* v_info_1741_, uint8_t v_allowOpaque_1742_){
_start:
{
switch(lean_ptr_tag(v_info_1741_))
{
case 1:
{
lean_object* v_val_1743_; lean_object* v_value_1744_; 
v_val_1743_ = lean_ctor_get(v_info_1741_, 0);
v_value_1744_ = lean_ctor_get(v_val_1743_, 1);
lean_inc_ref(v_value_1744_);
return v_value_1744_;
}
case 2:
{
if (v_allowOpaque_1742_ == 0)
{
lean_object* v___x_1745_; lean_object* v___x_1746_; 
v___x_1745_ = lean_obj_once(&l_Lean_ConstantInfo_value_x21___closed__2, &l_Lean_ConstantInfo_value_x21___closed__2_once, _init_l_Lean_ConstantInfo_value_x21___closed__2);
v___x_1746_ = l_panic___at___00Lean_ConstantInfo_value_x21_spec__0(v___x_1745_);
return v___x_1746_;
}
else
{
lean_object* v_val_1747_; lean_object* v_value_1748_; 
v_val_1747_ = lean_ctor_get(v_info_1741_, 0);
v_value_1748_ = lean_ctor_get(v_val_1747_, 1);
lean_inc_ref(v_value_1748_);
return v_value_1748_;
}
}
case 3:
{
if (v_allowOpaque_1742_ == 0)
{
lean_object* v___x_1749_; lean_object* v___x_1750_; 
v___x_1749_ = lean_obj_once(&l_Lean_ConstantInfo_value_x21___closed__3, &l_Lean_ConstantInfo_value_x21___closed__3_once, _init_l_Lean_ConstantInfo_value_x21___closed__3);
v___x_1750_ = l_panic___at___00Lean_ConstantInfo_value_x21_spec__0(v___x_1749_);
return v___x_1750_;
}
else
{
lean_object* v_val_1751_; lean_object* v_value_1752_; 
v_val_1751_ = lean_ctor_get(v_info_1741_, 0);
v_value_1752_ = lean_ctor_get(v_val_1751_, 1);
lean_inc_ref(v_value_1752_);
return v_value_1752_;
}
}
default: 
{
lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
v___x_1753_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__0));
v___x_1754_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__0));
v___x_1755_ = lean_unsigned_to_nat(527u);
v___x_1756_ = lean_unsigned_to_nat(31u);
v___x_1757_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__4));
v___x_1758_ = l_Lean_ConstantInfo_name(v_info_1741_);
v___x_1759_ = 1;
v___x_1760_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1758_, v___x_1759_);
v___x_1761_ = lean_string_append(v___x_1757_, v___x_1760_);
lean_dec_ref(v___x_1760_);
v___x_1762_ = ((lean_object*)(l_Lean_ConstantInfo_value_x21___closed__5));
v___x_1763_ = lean_string_append(v___x_1761_, v___x_1762_);
v___x_1764_ = l_mkPanicMessageWithDecl(v___x_1753_, v___x_1754_, v___x_1755_, v___x_1756_, v___x_1763_);
lean_dec_ref(v___x_1763_);
v___x_1765_ = l_panic___at___00Lean_ConstantInfo_value_x21_spec__0(v___x_1764_);
return v___x_1765_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_value_x21___boxed(lean_object* v_info_1766_, lean_object* v_allowOpaque_1767_){
_start:
{
uint8_t v_allowOpaque_boxed_1768_; lean_object* v_res_1769_; 
v_allowOpaque_boxed_1768_ = lean_unbox(v_allowOpaque_1767_);
v_res_1769_ = l_Lean_ConstantInfo_value_x21(v_info_1766_, v_allowOpaque_boxed_1768_);
lean_dec_ref(v_info_1766_);
return v_res_1769_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hints(lean_object* v_x_1770_){
_start:
{
if (lean_ptr_tag(v_x_1770_) == 1)
{
lean_object* v_val_1771_; lean_object* v_hints_1772_; 
v_val_1771_ = lean_ctor_get(v_x_1770_, 0);
v_hints_1772_ = lean_ctor_get(v_val_1771_, 2);
lean_inc(v_hints_1772_);
return v_hints_1772_;
}
else
{
lean_object* v___x_1773_; 
v___x_1773_ = lean_box(0);
return v___x_1773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_hints___boxed(lean_object* v_x_1774_){
_start:
{
lean_object* v_res_1775_; 
v_res_1775_ = l_Lean_ConstantInfo_hints(v_x_1774_);
lean_dec_ref(v_x_1774_);
return v_res_1775_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isCtor(lean_object* v_x_1776_){
_start:
{
if (lean_ptr_tag(v_x_1776_) == 6)
{
uint8_t v___x_1777_; 
v___x_1777_ = 1;
return v___x_1777_;
}
else
{
uint8_t v___x_1778_; 
v___x_1778_ = 0;
return v___x_1778_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isCtor___boxed(lean_object* v_x_1779_){
_start:
{
uint8_t v_res_1780_; lean_object* v_r_1781_; 
v_res_1780_ = l_Lean_ConstantInfo_isCtor(v_x_1779_);
lean_dec_ref(v_x_1779_);
v_r_1781_ = lean_box(v_res_1780_);
return v_r_1781_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isAxiom(lean_object* v_x_1782_){
_start:
{
if (lean_ptr_tag(v_x_1782_) == 0)
{
uint8_t v___x_1783_; 
v___x_1783_ = 1;
return v___x_1783_;
}
else
{
uint8_t v___x_1784_; 
v___x_1784_ = 0;
return v___x_1784_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isAxiom___boxed(lean_object* v_x_1785_){
_start:
{
uint8_t v_res_1786_; lean_object* v_r_1787_; 
v_res_1786_ = l_Lean_ConstantInfo_isAxiom(v_x_1785_);
lean_dec_ref(v_x_1785_);
v_r_1787_ = lean_box(v_res_1786_);
return v_r_1787_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isInductive(lean_object* v_x_1788_){
_start:
{
if (lean_ptr_tag(v_x_1788_) == 5)
{
uint8_t v___x_1789_; 
v___x_1789_ = 1;
return v___x_1789_;
}
else
{
uint8_t v___x_1790_; 
v___x_1790_ = 0;
return v___x_1790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isInductive___boxed(lean_object* v_x_1791_){
_start:
{
uint8_t v_res_1792_; lean_object* v_r_1793_; 
v_res_1792_ = l_Lean_ConstantInfo_isInductive(v_x_1791_);
lean_dec_ref(v_x_1791_);
v_r_1793_ = lean_box(v_res_1792_);
return v_r_1793_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isDefinition(lean_object* v_x_1794_){
_start:
{
if (lean_ptr_tag(v_x_1794_) == 1)
{
uint8_t v___x_1795_; 
v___x_1795_ = 1;
return v___x_1795_;
}
else
{
uint8_t v___x_1796_; 
v___x_1796_ = 0;
return v___x_1796_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isDefinition___boxed(lean_object* v_x_1797_){
_start:
{
uint8_t v_res_1798_; lean_object* v_r_1799_; 
v_res_1798_ = l_Lean_ConstantInfo_isDefinition(v_x_1797_);
lean_dec_ref(v_x_1797_);
v_r_1799_ = lean_box(v_res_1798_);
return v_r_1799_;
}
}
LEAN_EXPORT uint8_t l_Lean_ConstantInfo_isTheorem(lean_object* v_x_1800_){
_start:
{
if (lean_ptr_tag(v_x_1800_) == 2)
{
uint8_t v___x_1801_; 
v___x_1801_ = 1;
return v___x_1801_;
}
else
{
uint8_t v___x_1802_; 
v___x_1802_ = 0;
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_isTheorem___boxed(lean_object* v_x_1803_){
_start:
{
uint8_t v_res_1804_; lean_object* v_r_1805_; 
v_res_1804_ = l_Lean_ConstantInfo_isTheorem(v_x_1803_);
lean_dec_ref(v_x_1803_);
v_r_1805_ = lean_box(v_res_1804_);
return v_r_1805_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ConstantInfo_inductiveVal_x21_spec__0(lean_object* v_msg_1806_){
_start:
{
lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1807_ = l_Lean_instInhabitedInductiveVal_default;
v___x_1808_ = lean_panic_fn_borrowed(v___x_1807_, v_msg_1806_);
return v___x_1808_;
}
}
static lean_object* _init_l_Lean_ConstantInfo_inductiveVal_x21___closed__2(void){
_start:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; 
v___x_1811_ = ((lean_object*)(l_Lean_ConstantInfo_inductiveVal_x21___closed__1));
v___x_1812_ = lean_unsigned_to_nat(9u);
v___x_1813_ = lean_unsigned_to_nat(555u);
v___x_1814_ = ((lean_object*)(l_Lean_ConstantInfo_inductiveVal_x21___closed__0));
v___x_1815_ = ((lean_object*)(l_Lean_Declaration_definitionVal_x21___closed__0));
v___x_1816_ = l_mkPanicMessageWithDecl(v___x_1815_, v___x_1814_, v___x_1813_, v___x_1812_, v___x_1811_);
return v___x_1816_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductiveVal_x21(lean_object* v_x_1817_){
_start:
{
if (lean_ptr_tag(v_x_1817_) == 5)
{
lean_object* v_val_1818_; 
v_val_1818_ = lean_ctor_get(v_x_1817_, 0);
lean_inc_ref(v_val_1818_);
return v_val_1818_;
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1819_ = lean_obj_once(&l_Lean_ConstantInfo_inductiveVal_x21___closed__2, &l_Lean_ConstantInfo_inductiveVal_x21___closed__2_once, _init_l_Lean_ConstantInfo_inductiveVal_x21___closed__2);
v___x_1820_ = l_panic___at___00Lean_ConstantInfo_inductiveVal_x21_spec__0(v___x_1819_);
return v___x_1820_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_inductiveVal_x21___boxed(lean_object* v_x_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l_Lean_ConstantInfo_inductiveVal_x21(v_x_1821_);
lean_dec_ref(v_x_1821_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_all(lean_object* v_x_1823_){
_start:
{
switch(lean_ptr_tag(v_x_1823_))
{
case 5:
{
lean_object* v_val_1824_; lean_object* v_all_1825_; 
v_val_1824_ = lean_ctor_get(v_x_1823_, 0);
v_all_1825_ = lean_ctor_get(v_val_1824_, 3);
lean_inc(v_all_1825_);
return v_all_1825_;
}
case 1:
{
lean_object* v_val_1826_; lean_object* v_all_1827_; 
v_val_1826_ = lean_ctor_get(v_x_1823_, 0);
v_all_1827_ = lean_ctor_get(v_val_1826_, 3);
lean_inc(v_all_1827_);
return v_all_1827_;
}
case 2:
{
lean_object* v_val_1828_; lean_object* v_all_1829_; 
v_val_1828_ = lean_ctor_get(v_x_1823_, 0);
v_all_1829_ = lean_ctor_get(v_val_1828_, 2);
lean_inc(v_all_1829_);
return v_all_1829_;
}
case 3:
{
lean_object* v_val_1830_; lean_object* v_all_1831_; 
v_val_1830_ = lean_ctor_get(v_x_1823_, 0);
v_all_1831_ = lean_ctor_get(v_val_1830_, 2);
lean_inc(v_all_1831_);
return v_all_1831_;
}
default: 
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; 
v___x_1832_ = l_Lean_ConstantInfo_name(v_x_1823_);
v___x_1833_ = lean_box(0);
v___x_1834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1832_);
lean_ctor_set(v___x_1834_, 1, v___x_1833_);
return v___x_1834_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ConstantInfo_all___boxed(lean_object* v_x_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_Lean_ConstantInfo_all(v_x_1835_);
lean_dec_ref(v_x_1835_);
return v_res_1836_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkRecName(lean_object* v_declName_1837_){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; 
v___x_1838_ = ((lean_object*)(l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Declaration_getNames_spec__1___closed__0));
v___x_1839_ = l_Lean_Name_str___override(v_declName_1837_, v___x_1838_);
return v___x_1839_;
}
}
lean_object* runtime_initialize_Lean_Expr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Declaration(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedReducibilityHints_default = _init_l_Lean_instInhabitedReducibilityHints_default();
lean_mark_persistent(l_Lean_instInhabitedReducibilityHints_default);
l_Lean_instInhabitedReducibilityHints = _init_l_Lean_instInhabitedReducibilityHints();
lean_mark_persistent(l_Lean_instInhabitedReducibilityHints);
l_Lean_instInhabitedConstantVal_default = _init_l_Lean_instInhabitedConstantVal_default();
lean_mark_persistent(l_Lean_instInhabitedConstantVal_default);
l_Lean_instInhabitedConstantVal = _init_l_Lean_instInhabitedConstantVal();
lean_mark_persistent(l_Lean_instInhabitedConstantVal);
l_Lean_instInhabitedAxiomVal_default = _init_l_Lean_instInhabitedAxiomVal_default();
lean_mark_persistent(l_Lean_instInhabitedAxiomVal_default);
l_Lean_instInhabitedAxiomVal = _init_l_Lean_instInhabitedAxiomVal();
lean_mark_persistent(l_Lean_instInhabitedAxiomVal);
l_Lean_instInhabitedDefinitionSafety_default = _init_l_Lean_instInhabitedDefinitionSafety_default();
l_Lean_instInhabitedDefinitionSafety = _init_l_Lean_instInhabitedDefinitionSafety();
l_Lean_instInhabitedDefinitionVal_default = _init_l_Lean_instInhabitedDefinitionVal_default();
lean_mark_persistent(l_Lean_instInhabitedDefinitionVal_default);
l_Lean_instInhabitedDefinitionVal = _init_l_Lean_instInhabitedDefinitionVal();
lean_mark_persistent(l_Lean_instInhabitedDefinitionVal);
l_Lean_instInhabitedTheoremVal_default = _init_l_Lean_instInhabitedTheoremVal_default();
lean_mark_persistent(l_Lean_instInhabitedTheoremVal_default);
l_Lean_instInhabitedTheoremVal = _init_l_Lean_instInhabitedTheoremVal();
lean_mark_persistent(l_Lean_instInhabitedTheoremVal);
l_Lean_instInhabitedOpaqueVal_default = _init_l_Lean_instInhabitedOpaqueVal_default();
lean_mark_persistent(l_Lean_instInhabitedOpaqueVal_default);
l_Lean_instInhabitedOpaqueVal = _init_l_Lean_instInhabitedOpaqueVal();
lean_mark_persistent(l_Lean_instInhabitedOpaqueVal);
l_Lean_instInhabitedConstructor_default = _init_l_Lean_instInhabitedConstructor_default();
lean_mark_persistent(l_Lean_instInhabitedConstructor_default);
l_Lean_instInhabitedConstructor = _init_l_Lean_instInhabitedConstructor();
lean_mark_persistent(l_Lean_instInhabitedConstructor);
l_Lean_instInhabitedInductiveType_default = _init_l_Lean_instInhabitedInductiveType_default();
lean_mark_persistent(l_Lean_instInhabitedInductiveType_default);
l_Lean_instInhabitedInductiveType = _init_l_Lean_instInhabitedInductiveType();
lean_mark_persistent(l_Lean_instInhabitedInductiveType);
l_Lean_instInhabitedDeclaration_default = _init_l_Lean_instInhabitedDeclaration_default();
lean_mark_persistent(l_Lean_instInhabitedDeclaration_default);
l_Lean_instInhabitedDeclaration = _init_l_Lean_instInhabitedDeclaration();
lean_mark_persistent(l_Lean_instInhabitedDeclaration);
l_Lean_instInhabitedInductiveVal_default = _init_l_Lean_instInhabitedInductiveVal_default();
lean_mark_persistent(l_Lean_instInhabitedInductiveVal_default);
l_Lean_instInhabitedInductiveVal = _init_l_Lean_instInhabitedInductiveVal();
lean_mark_persistent(l_Lean_instInhabitedInductiveVal);
l_Lean_instInhabitedConstructorVal_default = _init_l_Lean_instInhabitedConstructorVal_default();
lean_mark_persistent(l_Lean_instInhabitedConstructorVal_default);
l_Lean_instInhabitedConstructorVal = _init_l_Lean_instInhabitedConstructorVal();
lean_mark_persistent(l_Lean_instInhabitedConstructorVal);
l_Lean_instInhabitedRecursorRule_default = _init_l_Lean_instInhabitedRecursorRule_default();
lean_mark_persistent(l_Lean_instInhabitedRecursorRule_default);
l_Lean_instInhabitedRecursorRule = _init_l_Lean_instInhabitedRecursorRule();
lean_mark_persistent(l_Lean_instInhabitedRecursorRule);
l_Lean_instInhabitedRecursorVal_default = _init_l_Lean_instInhabitedRecursorVal_default();
lean_mark_persistent(l_Lean_instInhabitedRecursorVal_default);
l_Lean_instInhabitedRecursorVal = _init_l_Lean_instInhabitedRecursorVal();
lean_mark_persistent(l_Lean_instInhabitedRecursorVal);
l_Lean_instInhabitedQuotKind_default = _init_l_Lean_instInhabitedQuotKind_default();
l_Lean_instInhabitedQuotKind = _init_l_Lean_instInhabitedQuotKind();
l_Lean_instInhabitedQuotVal_default = _init_l_Lean_instInhabitedQuotVal_default();
lean_mark_persistent(l_Lean_instInhabitedQuotVal_default);
l_Lean_instInhabitedQuotVal = _init_l_Lean_instInhabitedQuotVal();
lean_mark_persistent(l_Lean_instInhabitedQuotVal);
l_Lean_instInhabitedConstantInfo_default = _init_l_Lean_instInhabitedConstantInfo_default();
lean_mark_persistent(l_Lean_instInhabitedConstantInfo_default);
l_Lean_instInhabitedConstantInfo = _init_l_Lean_instInhabitedConstantInfo();
lean_mark_persistent(l_Lean_instInhabitedConstantInfo);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Declaration(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Expr(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_UInt(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Declaration(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Expr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_UInt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Declaration(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Declaration(builtin);
}
#ifdef __cplusplus
}
#endif
