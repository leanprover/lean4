// Lean compiler output
// Module: Lean.Compiler.LCNF.FloatLetIn
// Imports: public import Lean.Compiler.LCNF.FVarUtil public import Lean.Compiler.LCNF.PassManager import Lean.Compiler.LCNF.PhaseExt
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
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_CodeDecl_fvarId(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Nat_nextPowerOfTwo(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_attachCodeDecls___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Lean_Name_reprPrec(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Compiler_LCNF_instInhabitedPass;
lean_object* l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_arm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_arm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_default_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_default_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_dont_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_dont_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_unknown_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_unknown_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Lean.Compiler.LCNF.FloatLetIn.Decision.default"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__0_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Compiler.LCNF.FloatLetIn.Decision.dont"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__2_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Lean.Compiler.LCNF.FloatLetIn.Decision.unknown"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__4_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Compiler.LCNF.FloatLetIn.Decision.arm"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__6_value)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__7_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__8_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9;
static lean_once_cell_t l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg(lean_object*, size_t, size_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg(lean_object*, size_t, size_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2(lean_object*, size_t, size_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__1 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__2 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__3 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__4 = (const lean_object*)&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Compiler.LCNF.FVarUtil"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Compiler.LCNF.Expr.forFVarM"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "EST"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__2_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Out"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__3_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__2_value),LEAN_SCALAR_PTR_LITERAL(9, 80, 83, 99, 239, 159, 42, 46)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__3_value),LEAN_SCALAR_PTR_LITERAL(27, 22, 165, 44, 41, 63, 187, 255)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4_value;
static const lean_string_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ST"};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__5_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__5_value),LEAN_SCALAR_PTR_LITERAL(251, 141, 99, 66, 199, 185, 233, 139)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__3_value),LEAN_SCALAR_PTR_LITERAL(225, 82, 234, 1, 110, 68, 195, 153)}};
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10(uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0_spec__1(lean_object*);
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Data.DHashMap.Internal.AssocList.Basic"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__0 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__0_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Std.DHashMap.Internal.AssocList.get!"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__1 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__1_value;
static const lean_string_object l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "key is not present in hash table"};
static const lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__2 = (const lean_object*)&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__2_value;
static lean_once_cell_t l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_dontFloat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_dontFloat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_float(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_float___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__3 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__3_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "floatLetIn"};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 137, 209, 28, 15, 13, 59, 120)}};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__3 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Size of code that was pushed into arm: "};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7;
static const lean_string_object l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__8 = (const lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__8_value;
static lean_once_cell_t l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_floatLetIn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_floatLetIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_floatLetIn___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(224, 143, 131, 10, 85, 239, 135, 125)}};
static const lean_object* l_Lean_Compiler_LCNF_floatLetIn___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_floatLetIn___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___lam__0(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_floatLetIn___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_floatLetIn___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_floatLetIn___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__0_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__1_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__3_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 245, 227, 28, 172, 102, 215, 20)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "LCNF"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__4_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 25, 15, 1, 146, 18, 87, 58)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "FloatLetIn"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__6_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(237, 171, 136, 27, 16, 174, 255, 104)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__8_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(216, 231, 106, 157, 93, 181, 41, 85)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__9_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(81, 255, 211, 49, 61, 191, 211, 203)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__10_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 94, 132, 169, 165, 114, 238, 204)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__11_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 74, 180, 129, 203, 146, 149, 248)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__12_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__13_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(231, 219, 231, 242, 61, 46, 166, 166)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__14_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__15_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(130, 21, 84, 238, 192, 65, 21, 116)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__16_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__2_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(227, 127, 195, 142, 61, 51, 178, 181)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__17_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 60, 156, 134, 247, 42, 74, 192)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__18_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__5_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(240, 108, 228, 187, 216, 134, 45, 241)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__19_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__7_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(8, 162, 173, 169, 227, 67, 216, 239)}};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
lean_object* v_name_7_; lean_object* v___x_8_; 
v_name_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_name_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_name_7_);
return v___x_8_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_arm_elim___redArg(lean_object* v_t_21_, lean_object* v_arm_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_21_, v_arm_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_arm_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_arm_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_25_, v_arm_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_default_elim___redArg(lean_object* v_t_29_, lean_object* v_default_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_29_, v_default_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_default_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_default_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_33_, v_default_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_dont_elim___redArg(lean_object* v_t_37_, lean_object* v_dont_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_37_, v_dont_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_dont_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_dont_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_41_, v_dont_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_unknown_elim___redArg(lean_object* v_t_45_, lean_object* v_unknown_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_45_, v_unknown_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_unknown_elim(lean_object* v_motive_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_unknown_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ctorElim___redArg(v_t_49_, v_unknown_51_);
return v___x_52_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(lean_object* v_t_53_){
_start:
{
if (!lean_is_scalar(v_t_53_))
{
lean_object* v_name_54_; uint64_t v___x_55_; 
v_name_54_ = lean_ctor_get(v_t_53_, 0);
v___x_55_ = 0ULL;
if (lean_obj_tag(v_name_54_) == 0)
{
uint64_t v___x_56_; 
v___x_56_ = 8934034000889494153ULL;
return v___x_56_;
}
else
{
uint64_t v_hash_57_; uint64_t v___x_58_; 
v_hash_57_ = lean_ctor_get_uint64(v_name_54_, sizeof(void*)*2);
v___x_58_ = lean_uint64_mix_hash(v___x_55_, v_hash_57_);
return v___x_58_;
}
}
else
switch(lean_unbox(v_t_53_))
{
case 1:
{
uint64_t v___x_59_; 
v___x_59_ = 1ULL;
return v___x_59_;
}
case 2:
{
uint64_t v___x_60_; 
v___x_60_ = 2ULL;
return v___x_60_;
}
case 3:
{
uint64_t v___x_61_; 
v___x_61_ = 3ULL;
return v___x_61_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash___boxed(lean_object* v_t_62_){
_start:
{
uint64_t v_res_63_; lean_object* v_r_64_; 
v_res_63_ = l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(v_t_62_);
lean_dec(v_t_62_);
v_r_64_ = lean_box_uint64(v_res_63_);
return v_r_64_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
if (!lean_is_scalar(v_x_67_))
{
if (lean_obj_tag(v_x_68_) == 0)
{
lean_object* v_name_69_; lean_object* v_name_70_; uint8_t v___x_71_; 
v_name_69_ = lean_ctor_get(v_x_67_, 0);
v_name_70_ = lean_ctor_get(v_x_68_, 0);
v___x_71_ = lean_name_eq(v_name_69_, v_name_70_);
return v___x_71_;
}
else
{
uint8_t v___x_72_; 
v___x_72_ = 0;
return v___x_72_;
}
}
else
switch(lean_unbox(v_x_67_))
{
case 1:
{
if (lean_obj_tag(v_x_68_) == 1)
{
uint8_t v___x_73_; 
v___x_73_ = 1;
return v___x_73_;
}
else
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
}
case 2:
{
if (lean_obj_tag(v_x_68_) == 2)
{
uint8_t v___x_75_; 
v___x_75_ = 1;
return v___x_75_;
}
else
{
uint8_t v___x_76_; 
v___x_76_ = 0;
return v___x_76_;
}
}
case 3:
{
if (lean_obj_tag(v_x_68_) == 3)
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
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq___boxed(lean_object* v_x_79_, lean_object* v_x_80_){
_start:
{
uint8_t v_res_81_; lean_object* v_r_82_; 
v_res_81_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_x_79_, v_x_80_);
lean_dec(v_x_80_);
lean_dec(v_x_79_);
v_r_82_ = lean_box(v_res_81_);
return v_r_82_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = lean_unsigned_to_nat(2u);
v___x_105_ = lean_nat_to_int(v___x_104_);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_106_ = lean_unsigned_to_nat(1u);
v___x_107_ = lean_nat_to_int(v___x_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr(lean_object* v_x_108_, lean_object* v_prec_109_){
_start:
{
lean_object* v___y_111_; lean_object* v___y_118_; lean_object* v___y_125_; 
if (!lean_is_scalar(v_x_108_))
{
lean_object* v_name_131_; lean_object* v___y_133_; lean_object* v___x_142_; uint8_t v___x_143_; 
v_name_131_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_name_131_);
lean_dec_ref_known(v_x_108_, 1);
v___x_142_ = lean_unsigned_to_nat(1024u);
v___x_143_ = lean_nat_dec_le(v___x_142_, v_prec_109_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
v___x_144_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9);
v___y_133_ = v___x_144_;
goto v___jp_132_;
}
else
{
lean_object* v___x_145_; 
v___x_145_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10);
v___y_133_ = v___x_145_;
goto v___jp_132_;
}
v___jp_132_:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; uint8_t v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_134_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__8));
v___x_135_ = lean_unsigned_to_nat(1024u);
v___x_136_ = l_Lean_Name_reprPrec(v_name_131_, v___x_135_);
v___x_137_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_134_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
lean_inc(v___y_133_);
v___x_138_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_138_, 0, v___y_133_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
v___x_139_ = 0;
v___x_140_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_140_, 0, v___x_138_);
lean_ctor_set_uint8(v___x_140_, sizeof(void*)*1, v___x_139_);
v___x_141_ = l_Repr_addAppParen(v___x_140_, v_prec_109_);
return v___x_141_;
}
}
else
switch(lean_unbox(v_x_108_))
{
case 1:
{
lean_object* v___x_146_; uint8_t v___x_147_; 
v___x_146_ = lean_unsigned_to_nat(1024u);
v___x_147_ = lean_nat_dec_le(v___x_146_, v_prec_109_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; 
v___x_148_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9);
v___y_111_ = v___x_148_;
goto v___jp_110_;
}
else
{
lean_object* v___x_149_; 
v___x_149_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10);
v___y_111_ = v___x_149_;
goto v___jp_110_;
}
}
case 2:
{
lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_150_ = lean_unsigned_to_nat(1024u);
v___x_151_ = lean_nat_dec_le(v___x_150_, v_prec_109_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
v___x_152_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9);
v___y_118_ = v___x_152_;
goto v___jp_117_;
}
else
{
lean_object* v___x_153_; 
v___x_153_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10);
v___y_118_ = v___x_153_;
goto v___jp_117_;
}
}
case 3:
{
lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_154_ = lean_unsigned_to_nat(1024u);
v___x_155_ = lean_nat_dec_le(v___x_154_, v_prec_109_);
if (v___x_155_ == 0)
{
lean_object* v___x_156_; 
v___x_156_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__9);
v___y_125_ = v___x_156_;
goto v___jp_124_;
}
else
{
lean_object* v___x_157_; 
v___x_157_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10, &l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__10);
v___y_125_ = v___x_157_;
goto v___jp_124_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_110_:
{
lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_112_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__1));
lean_inc(v___y_111_);
v___x_113_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_113_, 0, v___y_111_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
v___x_114_ = 0;
v___x_115_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_115_, 0, v___x_113_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*1, v___x_114_);
v___x_116_ = l_Repr_addAppParen(v___x_115_, v_prec_109_);
return v___x_116_;
}
v___jp_117_:
{
lean_object* v___x_119_; lean_object* v___x_120_; uint8_t v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_119_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__3));
lean_inc(v___y_118_);
v___x_120_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_120_, 0, v___y_118_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
v___x_121_ = 0;
v___x_122_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_122_, 0, v___x_120_);
lean_ctor_set_uint8(v___x_122_, sizeof(void*)*1, v___x_121_);
v___x_123_ = l_Repr_addAppParen(v___x_122_, v_prec_109_);
return v___x_123_;
}
v___jp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; uint8_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_126_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___closed__5));
lean_inc(v___y_125_);
v___x_127_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_127_, 0, v___y_125_);
lean_ctor_set(v___x_127_, 1, v___x_126_);
v___x_128_ = 0;
v___x_129_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_129_, 0, v___x_127_);
lean_ctor_set_uint8(v___x_129_, sizeof(void*)*1, v___x_128_);
v___x_130_ = l_Repr_addAppParen(v___x_129_, v_prec_109_);
return v___x_130_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr___boxed(lean_object* v_x_158_, lean_object* v_prec_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr(v_x_158_, v_prec_159_);
lean_dec(v_prec_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(lean_object* v_x_163_){
_start:
{
if (lean_ptr_tag(v_x_163_) == 0)
{
lean_object* v_ctorName_164_; lean_object* v___x_165_; 
v_ctorName_164_ = lean_ctor_get(v_x_163_, 0);
lean_inc(v_ctorName_164_);
v___x_165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_165_, 0, v_ctorName_164_);
return v___x_165_;
}
else
{
lean_object* v___x_166_; 
v___x_166_ = lean_box(1);
return v___x_166_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt___boxed(lean_object* v_x_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(v_x_167_);
lean_dec_ref(v_x_167_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(lean_object* v_decl_169_, lean_object* v_x_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
lean_inc(v_a_171_);
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v_decl_169_);
lean_ctor_set(v___x_177_, 1, v_a_171_);
lean_inc(v_a_175_);
lean_inc_ref(v_a_174_);
lean_inc(v_a_173_);
lean_inc_ref(v_a_172_);
v___x_178_ = lean_apply_6(v_x_170_, v___x_177_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_178_);
lean_dec_ref(v___x_178_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg___boxed(lean_object* v_decl_179_, lean_object* v_x_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
lean_object* v_res_187_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(v_decl_179_, v_x_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
v_res_187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_187_, 0, _res.v0);
}
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
return v_res_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate(lean_object* v_00_u03b1_188_, lean_object* v_decl_189_, lean_object* v_x_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
return l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(v_decl_189_, v_x_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___boxed(lean_object* v_00_u03b1_199_, lean_object* v_decl_200_, lean_object* v_x_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate(v_00_u03b1_199_, v_decl_200_, v_x_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(lean_object* v_x_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = lean_box(0);
lean_inc(v_a_213_);
lean_inc_ref(v_a_212_);
lean_inc(v_a_211_);
lean_inc_ref(v_a_210_);
v___x_216_ = lean_apply_6(v_x_209_, v___x_215_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_216_);
lean_dec_ref(v___x_216_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg___boxed(lean_object* v_x_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(v_x_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_withNewScope(lean_object* v_00_u03b1_224_, lean_object* v_x_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
return l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(v_x_225_, v_a_227_, v_a_228_, v_a_229_, v_a_230_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___boxed(lean_object* v_00_u03b1_234_, lean_object* v_x_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_){
_start:
{
lean_object* v_res_242_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewScope(v_00_u03b1_234_, v_x_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_);
v_res_242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_242_, 0, _res.v0);
}
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
return v_res_242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg(lean_object* v_decl_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_type_249_; lean_object* v_value_250_; lean_object* v___y_251_; uint8_t v___y_252_; 
v_type_249_ = lean_ctor_get(v_decl_243_, 2);
lean_inc_ref(v_type_249_);
v_value_250_ = lean_ctor_get(v_decl_243_, 3);
lean_inc(v_value_250_);
lean_dec_ref(v_decl_243_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(v_type_249_, v_a_247_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
if (!lean_is_scalar(v___y_251_))
{
uint8_t v___x_268_; uint8_t v_tag_269_; lean_object* v___x_270_; 
lean_dec_ref_known(v___y_251_, 1);
lean_dec(v_value_250_);
v___x_268_ = 1;
v_tag_269_ = 0;
v___x_270_ = lean_box(v___x_268_);
struct lean_results_1 _res = {v___x_270_, v_tag_269_};
return _res;
}
else
{
uint8_t v___x_253_; 
v___x_253_ = 0;
if (lean_obj_tag(v_value_250_) == 2)
{
lean_object* v_struct_254_; lean_object* v___y_255_; uint8_t v___y_256_; 
v_struct_254_ = lean_ctor_get(v_value_250_, 2);
lean_inc(v_struct_254_);
lean_dec_ref_known(v_value_250_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getType(v_struct_254_, v_a_244_, v_a_245_, v_a_246_, v_a_247_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
if (v___y_256_ == 0)
{
lean_object* v___y_257_; uint8_t v___y_258_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(v___y_255_, v_a_247_);
v___y_257_ = _res.v0;
v___y_258_ = _res.v1;
}
if (v___y_258_ == 0)
{
if (!lean_is_scalar(v___y_257_))
{
uint8_t v___x_261_; uint8_t v_tag_262_; lean_object* v___x_263_; 
lean_dec_ref_known(v___y_257_, 1);
v___x_261_ = 1;
v_tag_262_ = 0;
v___x_263_ = lean_box(v___x_261_);
struct lean_results_1 _res = {v___x_263_, v_tag_262_};
return _res;
}
else
{
uint8_t v_tag_259_; lean_object* v___x_260_; 
v_tag_259_ = 0;
v___x_260_ = lean_box(v___x_253_);
struct lean_results_1 _res = {v___x_260_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_264_; 
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_257_, v_tag_264_};
return _res;
}
}
else
{
uint8_t v_tag_265_; 
v_tag_265_ = 1;
struct lean_results_1 _res = {v___y_255_, v_tag_265_};
return _res;
}
}
else
{
uint8_t v_tag_266_; lean_object* v___x_267_; 
lean_dec(v_value_250_);
v_tag_266_ = 0;
v___x_267_ = lean_box(v___x_253_);
struct lean_results_1 _res = {v___x_267_, v_tag_266_};
return _res;
}
}
}
else
{
uint8_t v_tag_271_; 
lean_dec(v_value_250_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_271_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg___boxed(lean_object* v_decl_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg(v_decl_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
return v_res_278_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f(lean_object* v_decl_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
return l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg(v_decl_279_, v_a_281_, v_a_282_, v_a_283_, v_a_284_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___boxed(lean_object* v_decl_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f(v_decl_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
return v_res_295_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(lean_object* v_a_296_, lean_object* v_x_297_){
_start:
{
if (!lean_is_scalar(v_x_297_))
{
lean_object* v_key_299_; lean_object* v_tail_300_; uint8_t v___x_301_; 
v_key_299_ = lean_ctor_get(v_x_297_, 0);
v_tail_300_ = lean_ctor_get(v_x_297_, 2);
v___x_301_ = l_Lean_instBEqFVarId_beq(v_key_299_, v_a_296_);
if (v___x_301_ == 0)
{
v_x_297_ = v_tail_300_;
goto _start;
}
else
{
return v___x_301_;
}
}
else
{
uint8_t v___x_298_; 
v___x_298_ = 0;
return v___x_298_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg___boxed(lean_object* v_a_303_, lean_object* v_x_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(v_a_303_, v_x_304_);
lean_dec(v_x_304_);
lean_dec(v_a_303_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(lean_object* v_m_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_buckets_309_; lean_object* v___x_310_; uint64_t v___x_311_; uint64_t v___x_312_; uint64_t v___x_313_; uint64_t v_fold_314_; uint64_t v___x_315_; uint64_t v___x_316_; uint64_t v___x_317_; size_t v___x_318_; size_t v___x_319_; size_t v___x_320_; size_t v___x_321_; size_t v___x_322_; lean_object* v___x_323_; uint8_t v___x_324_; 
v_buckets_309_ = lean_ctor_get(v_m_307_, 1);
v___x_310_ = lean_array_get_size(v_buckets_309_);
v___x_311_ = l_Lean_instHashableFVarId_hash(v_a_308_);
v___x_312_ = 32ULL;
v___x_313_ = lean_uint64_shift_right(v___x_311_, v___x_312_);
v_fold_314_ = lean_uint64_xor(v___x_311_, v___x_313_);
v___x_315_ = 16ULL;
v___x_316_ = lean_uint64_shift_right(v_fold_314_, v___x_315_);
v___x_317_ = lean_uint64_xor(v_fold_314_, v___x_316_);
v___x_318_ = lean_uint64_to_usize(v___x_317_);
v___x_319_ = lean_usize_of_nat(v___x_310_);
v___x_320_ = ((size_t)1ULL);
v___x_321_ = lean_usize_sub(v___x_319_, v___x_320_);
v___x_322_ = lean_usize_land(v___x_318_, v___x_321_);
v___x_323_ = lean_array_uget_borrowed(v_buckets_309_, v___x_322_);
v___x_324_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(v_a_308_, v___x_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg___boxed(lean_object* v_m_325_, lean_object* v_a_326_){
_start:
{
uint8_t v_res_327_; lean_object* v_r_328_; 
v_res_327_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(v_m_325_, v_a_326_);
lean_dec(v_a_326_);
lean_dec_ref(v_m_325_);
v_r_328_ = lean_box(v_res_327_);
return v_r_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_329_, lean_object* v_x_330_){
_start:
{
if (!lean_is_scalar(v_x_330_))
{
lean_object* v_key_331_; lean_object* v_value_332_; lean_object* v_tail_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_356_; 
v_key_331_ = lean_ctor_get(v_x_330_, 0);
v_value_332_ = lean_ctor_get(v_x_330_, 1);
v_tail_333_ = lean_ctor_get(v_x_330_, 2);
v_isSharedCheck_356_ = !lean_is_exclusive(v_x_330_);
if (v_isSharedCheck_356_ == 0)
{
v___x_335_ = v_x_330_;
v_isShared_336_ = v_isSharedCheck_356_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_tail_333_);
lean_inc(v_value_332_);
lean_inc(v_key_331_);
lean_dec(v_x_330_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_356_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v___x_340_; uint64_t v_fold_341_; uint64_t v___x_342_; uint64_t v___x_343_; uint64_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; size_t v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_337_ = lean_array_get_size(v_x_329_);
v___x_338_ = l_Lean_instHashableFVarId_hash(v_key_331_);
v___x_339_ = 32ULL;
v___x_340_ = lean_uint64_shift_right(v___x_338_, v___x_339_);
v_fold_341_ = lean_uint64_xor(v___x_338_, v___x_340_);
v___x_342_ = 16ULL;
v___x_343_ = lean_uint64_shift_right(v_fold_341_, v___x_342_);
v___x_344_ = lean_uint64_xor(v_fold_341_, v___x_343_);
v___x_345_ = lean_uint64_to_usize(v___x_344_);
v___x_346_ = lean_usize_of_nat(v___x_337_);
v___x_347_ = ((size_t)1ULL);
v___x_348_ = lean_usize_sub(v___x_346_, v___x_347_);
v___x_349_ = lean_usize_land(v___x_345_, v___x_348_);
v___x_350_ = lean_array_uget_borrowed(v_x_329_, v___x_349_);
lean_inc(v___x_350_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 2, v___x_350_);
v___x_352_ = v___x_335_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_355_; 
v_reuseFailAlloc_355_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_355_, 0, v_key_331_);
lean_ctor_set(v_reuseFailAlloc_355_, 1, v_value_332_);
lean_ctor_set(v_reuseFailAlloc_355_, 2, v___x_350_);
v___x_352_ = v_reuseFailAlloc_355_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_353_; 
v___x_353_ = lean_array_uset(v_x_329_, v___x_349_, v___x_352_);
v_x_329_ = v___x_353_;
v_x_330_ = v_tail_333_;
goto _start;
}
}
}
else
{
return v_x_329_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3___redArg(lean_object* v_i_357_, lean_object* v_source_358_, lean_object* v_target_359_){
_start:
{
lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_360_ = lean_array_get_size(v_source_358_);
v___x_361_ = lean_nat_dec_lt(v_i_357_, v___x_360_);
if (v___x_361_ == 0)
{
lean_dec_ref(v_source_358_);
lean_dec(v_i_357_);
return v_target_359_;
}
else
{
lean_object* v_xs_362_; lean_object* v_es_363_; lean_object* v___x_364_; lean_object* v_source_365_; lean_object* v_target_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v_xs_362_ = lean_ensure_exclusive_array(v_source_358_);
v_es_363_ = lean_array_fget_borrowed(v_xs_362_, v_i_357_);
v___x_364_ = lean_box(0);
v_source_365_ = lean_array_fset_exclusive_no_dec(v_xs_362_, v_i_357_, v___x_364_);
v_target_366_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4___redArg(v_target_359_, v_es_363_);
v___x_367_ = lean_unsigned_to_nat(1u);
v___x_368_ = lean_nat_add(v_i_357_, v___x_367_);
lean_dec(v_i_357_);
v_i_357_ = v___x_368_;
v_source_358_ = v_source_365_;
v_target_359_ = v_target_366_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2___redArg(lean_object* v_data_370_){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v_nbuckets_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_371_ = lean_array_get_size(v_data_370_);
v___x_372_ = lean_unsigned_to_nat(2u);
v_nbuckets_373_ = lean_nat_mul(v___x_371_, v___x_372_);
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = lean_box(0);
v___x_376_ = lean_mk_array(v_nbuckets_373_, v___x_375_);
v___x_377_ = lean_array_propagate_mark(v_data_370_, v___x_376_);
v___x_378_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3___redArg(v___x_374_, v_data_370_, v___x_377_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1___redArg(lean_object* v_m_379_, lean_object* v_a_380_, lean_object* v_b_381_){
_start:
{
lean_object* v_size_382_; lean_object* v_buckets_383_; lean_object* v___x_384_; uint64_t v___x_385_; uint64_t v___x_386_; uint64_t v___x_387_; uint64_t v_fold_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; size_t v___x_392_; size_t v___x_393_; size_t v___x_394_; size_t v___x_395_; size_t v___x_396_; lean_object* v_bkt_397_; uint8_t v___x_398_; 
v_size_382_ = lean_ctor_get(v_m_379_, 0);
v_buckets_383_ = lean_ctor_get(v_m_379_, 1);
v___x_384_ = lean_array_get_size(v_buckets_383_);
v___x_385_ = l_Lean_instHashableFVarId_hash(v_a_380_);
v___x_386_ = 32ULL;
v___x_387_ = lean_uint64_shift_right(v___x_385_, v___x_386_);
v_fold_388_ = lean_uint64_xor(v___x_385_, v___x_387_);
v___x_389_ = 16ULL;
v___x_390_ = lean_uint64_shift_right(v_fold_388_, v___x_389_);
v___x_391_ = lean_uint64_xor(v_fold_388_, v___x_390_);
v___x_392_ = lean_uint64_to_usize(v___x_391_);
v___x_393_ = lean_usize_of_nat(v___x_384_);
v___x_394_ = ((size_t)1ULL);
v___x_395_ = lean_usize_sub(v___x_393_, v___x_394_);
v___x_396_ = lean_usize_land(v___x_392_, v___x_395_);
v_bkt_397_ = lean_array_uget_borrowed(v_buckets_383_, v___x_396_);
v___x_398_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(v_a_380_, v_bkt_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_419_; 
lean_inc_ref(v_buckets_383_);
lean_inc(v_size_382_);
v_isSharedCheck_419_ = !lean_is_exclusive(v_m_379_);
if (v_isSharedCheck_419_ == 0)
{
lean_object* v_unused_420_; lean_object* v_unused_421_; 
v_unused_420_ = lean_ctor_get(v_m_379_, 1);
lean_dec(v_unused_420_);
v_unused_421_ = lean_ctor_get(v_m_379_, 0);
lean_dec(v_unused_421_);
v___x_400_ = v_m_379_;
v_isShared_401_ = v_isSharedCheck_419_;
goto v_resetjp_399_;
}
else
{
lean_dec(v_m_379_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_419_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v___x_402_; lean_object* v_size_x27_403_; lean_object* v___x_404_; lean_object* v_buckets_x27_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v___x_411_; 
v___x_402_ = lean_unsigned_to_nat(1u);
v_size_x27_403_ = lean_nat_add(v_size_382_, v___x_402_);
lean_dec(v_size_382_);
lean_inc(v_bkt_397_);
v___x_404_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_404_, 0, v_a_380_);
lean_ctor_set(v___x_404_, 1, v_b_381_);
lean_ctor_set(v___x_404_, 2, v_bkt_397_);
v_buckets_x27_405_ = lean_array_uset(v_buckets_383_, v___x_396_, v___x_404_);
v___x_406_ = lean_unsigned_to_nat(4u);
v___x_407_ = lean_nat_mul(v_size_x27_403_, v___x_406_);
v___x_408_ = lean_unsigned_to_nat(3u);
v___x_409_ = lean_nat_div(v___x_407_, v___x_408_);
lean_dec(v___x_407_);
v___x_410_ = lean_array_get_size(v_buckets_x27_405_);
v___x_411_ = lean_nat_dec_le(v___x_409_, v___x_410_);
lean_dec(v___x_409_);
if (v___x_411_ == 0)
{
lean_object* v_val_412_; lean_object* v___x_414_; 
v_val_412_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2___redArg(v_buckets_x27_405_);
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v_val_412_);
lean_ctor_set(v___x_400_, 0, v_size_x27_403_);
v___x_414_ = v___x_400_;
goto v_reusejp_413_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v_size_x27_403_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v_val_412_);
v___x_414_ = v_reuseFailAlloc_415_;
goto v_reusejp_413_;
}
v_reusejp_413_:
{
return v___x_414_;
}
}
else
{
lean_object* v___x_417_; 
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v_buckets_x27_405_);
lean_ctor_set(v___x_400_, 0, v_size_x27_403_);
v___x_417_ = v___x_400_;
goto v_reusejp_416_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v_size_x27_403_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_buckets_x27_405_);
v___x_417_ = v_reuseFailAlloc_418_;
goto v_reusejp_416_;
}
v_reusejp_416_:
{
return v___x_417_;
}
}
}
}
else
{
lean_dec(v_b_381_);
lean_dec(v_a_380_);
return v_m_379_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(lean_object* v_var_422_, uint8_t v_borrowed_423_, lean_object* v_a_424_){
_start:
{
if (lean_obj_tag(v_var_422_) == 1)
{
lean_object* v_fvarId_426_; lean_object* v___x_427_; uint8_t v___x_428_; 
v_fvarId_426_ = lean_ctor_get(v_var_422_, 0);
lean_inc(v_fvarId_426_);
lean_dec_ref_known(v_var_422_, 1);
v___x_427_ = lean_st_ref_get(v_a_424_);
v___x_428_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(v___x_427_, v_fvarId_426_);
lean_dec(v___x_427_);
if (v_borrowed_423_ == 0)
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v_tag_433_; lean_object* v___x_434_; 
v___x_429_ = lean_st_ref_take(v_a_424_);
v___x_430_ = lean_box(0);
v___x_431_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1___redArg(v___x_429_, v_fvarId_426_, v___x_430_);
v___x_432_ = lean_st_ref_put(v_a_424_, v___x_431_);
v_tag_433_ = 0;
v___x_434_ = lean_box(v___x_428_);
struct lean_results_1 _res = {v___x_434_, v_tag_433_};
return _res;
}
else
{
uint8_t v_tag_435_; lean_object* v___x_436_; 
lean_dec(v_fvarId_426_);
v_tag_435_ = 0;
v___x_436_ = lean_box(v___x_428_);
struct lean_results_1 _res = {v___x_436_, v_tag_435_};
return _res;
}
}
else
{
uint8_t v___x_437_; uint8_t v_tag_438_; lean_object* v___x_439_; 
lean_dec(v_var_422_);
v___x_437_ = 0;
v_tag_438_ = 0;
v___x_439_ = lean_box(v___x_437_);
struct lean_results_1 _res = {v___x_439_, v_tag_438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg___boxed(lean_object* v_var_440_, lean_object* v_borrowed_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
uint8_t v_borrowed_boxed_444_; lean_object* v_res_445_; 
v_borrowed_boxed_444_ = lean_unbox(v_borrowed_441_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v_var_440_, v_borrowed_boxed_444_, v_a_442_);
v_res_445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_445_, 0, _res.v0);
}
lean_dec(v_a_442_);
return v_res_445_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg(lean_object* v_var_446_, uint8_t v_borrowed_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v_var_446_, v_borrowed_447_, v_a_448_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___boxed(lean_object* v_var_456_, lean_object* v_borrowed_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
uint8_t v_borrowed_boxed_464_; lean_object* v_res_465_; 
v_borrowed_boxed_464_ = lean_unbox(v_borrowed_457_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg(v_var_456_, v_borrowed_boxed_464_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
return v_res_465_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0(lean_object* v_00_u03b2_466_, lean_object* v_m_467_, lean_object* v_a_468_){
_start:
{
uint8_t v___x_469_; 
v___x_469_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(v_m_467_, v_a_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___boxed(lean_object* v_00_u03b2_470_, lean_object* v_m_471_, lean_object* v_a_472_){
_start:
{
uint8_t v_res_473_; lean_object* v_r_474_; 
v_res_473_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0(v_00_u03b2_470_, v_m_471_, v_a_472_);
lean_dec(v_a_472_);
lean_dec_ref(v_m_471_);
v_r_474_ = lean_box(v_res_473_);
return v_r_474_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1(lean_object* v_00_u03b2_475_, lean_object* v_m_476_, lean_object* v_a_477_, lean_object* v_b_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1___redArg(v_m_476_, v_a_477_, v_b_478_);
return v___x_479_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0(lean_object* v_00_u03b2_480_, lean_object* v_a_481_, lean_object* v_x_482_){
_start:
{
uint8_t v___x_483_; 
v___x_483_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(v_a_481_, v_x_482_);
return v___x_483_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___boxed(lean_object* v_00_u03b2_484_, lean_object* v_a_485_, lean_object* v_x_486_){
_start:
{
uint8_t v_res_487_; lean_object* v_r_488_; 
v_res_487_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0(v_00_u03b2_484_, v_a_485_, v_x_486_);
lean_dec(v_x_486_);
lean_dec(v_a_485_);
v_r_488_ = lean_box(v_res_487_);
return v_r_488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2(lean_object* v_00_u03b2_489_, lean_object* v_data_490_){
_start:
{
lean_object* v___x_491_; 
v___x_491_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2___redArg(v_data_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_492_, lean_object* v_i_493_, lean_object* v_source_494_, lean_object* v_target_495_){
_start:
{
lean_object* v___x_496_; 
v___x_496_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3___redArg(v_i_493_, v_source_494_, v_target_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_497_, lean_object* v_x_498_, lean_object* v_x_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2_spec__3_spec__4___redArg(v_x_498_, v_x_499_);
return v___x_500_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg(lean_object* v_as_501_, size_t v_i_502_, size_t v_stop_503_, uint8_t v_b_504_, lean_object* v___y_505_){
_start:
{
uint8_t v_a_508_; uint8_t v___x_513_; 
v___x_513_ = lean_usize_dec_eq(v_i_502_, v_stop_503_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___y_515_; uint8_t v___y_516_; 
v___x_514_ = lean_array_uget_borrowed(v_as_501_, v_i_502_);
lean_inc(v___x_514_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v___x_514_, v___x_513_, v___y_505_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
uint8_t v___x_517_; 
v___x_517_ = lean_unbox(v___y_515_);
if (v___x_517_ == 0)
{
lean_dec(v___y_515_);
v_a_508_ = v_b_504_;
goto v___jp_507_;
}
else
{
uint8_t v___x_518_; 
v___x_518_ = lean_unbox(v___y_515_);
lean_dec(v___y_515_);
v_a_508_ = v___x_518_;
goto v___jp_507_;
}
}
else
{
struct lean_results_1 _res = {v___y_515_, v___y_516_};
return _res;
}
}
else
{
uint8_t v_tag_519_; lean_object* v___x_520_; 
v_tag_519_ = 0;
v___x_520_ = lean_box(v_b_504_);
struct lean_results_1 _res = {v___x_520_, v_tag_519_};
return _res;
}
v___jp_507_:
{
size_t v___x_509_; size_t v___x_510_; 
v___x_509_ = ((size_t)1ULL);
v___x_510_ = lean_usize_add(v_i_502_, v___x_509_);
v_i_502_ = v___x_510_;
v_b_504_ = v_a_508_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg___boxed(lean_object* v_as_521_, lean_object* v_i_522_, lean_object* v_stop_523_, lean_object* v_b_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
size_t v_i_boxed_527_; size_t v_stop_boxed_528_; uint8_t v_b_boxed_529_; lean_object* v_res_530_; 
v_i_boxed_527_ = lean_unbox_usize(v_i_522_);
lean_dec(v_i_522_);
v_stop_boxed_528_ = lean_unbox_usize(v_stop_523_);
lean_dec(v_stop_523_);
v_b_boxed_529_ = lean_unbox(v_b_524_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg(v_as_521_, v_i_boxed_527_, v_stop_boxed_528_, v_b_boxed_529_, v___y_525_);
v_res_530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_530_, 0, _res.v0);
}
lean_dec(v___y_525_);
lean_dec_ref(v_as_521_);
return v_res_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg(lean_object* v_upperBound_531_, lean_object* v_args_532_, lean_object* v_val_533_, lean_object* v_a_534_, uint8_t v_b_535_, lean_object* v___y_536_){
_start:
{
uint8_t v_a_539_; uint8_t v___x_544_; 
v___x_544_ = lean_nat_dec_lt(v_a_534_, v_upperBound_531_);
if (v___x_544_ == 0)
{
uint8_t v_tag_545_; lean_object* v___x_546_; 
lean_dec(v_a_534_);
v_tag_545_ = 0;
v___x_546_ = lean_box(v_b_535_);
struct lean_results_1 _res = {v___x_546_, v_tag_545_};
return _res;
}
else
{
lean_object* v_params_547_; lean_object* v___x_548_; uint8_t v___y_550_; lean_object* v___x_554_; uint8_t v___x_555_; 
v_params_547_ = lean_ctor_get(v_val_533_, 3);
v___x_548_ = lean_array_fget_borrowed(v_args_532_, v_a_534_);
v___x_554_ = lean_array_get_size(v_params_547_);
v___x_555_ = lean_nat_dec_lt(v_a_534_, v___x_554_);
if (v___x_555_ == 0)
{
v___y_550_ = v___x_555_;
goto v___jp_549_;
}
else
{
lean_object* v___x_556_; uint8_t v_borrow_557_; 
v___x_556_ = lean_array_fget_borrowed(v_params_547_, v_a_534_);
v_borrow_557_ = lean_ctor_get_uint8(v___x_556_, sizeof(void*)*3);
v___y_550_ = v_borrow_557_;
goto v___jp_549_;
}
v___jp_549_:
{
lean_object* v___y_551_; uint8_t v___y_552_; 
lean_inc(v___x_548_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v___x_548_, v___y_550_, v___y_536_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
if (v___y_552_ == 0)
{
uint8_t v___x_553_; 
v___x_553_ = lean_unbox(v___y_551_);
lean_dec(v___y_551_);
if (v___x_553_ == 0)
{
v_a_539_ = v_b_535_;
goto v___jp_538_;
}
else
{
v_a_539_ = v___x_544_;
goto v___jp_538_;
}
}
else
{
lean_dec(v_a_534_);
struct lean_results_1 _res = {v___y_551_, v___y_552_};
return _res;
}
}
}
v___jp_538_:
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_add(v_a_534_, v___x_540_);
lean_dec(v_a_534_);
v_a_534_ = v___x_541_;
v_b_535_ = v_a_539_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg___boxed(lean_object* v_upperBound_558_, lean_object* v_args_559_, lean_object* v_val_560_, lean_object* v_a_561_, lean_object* v_b_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
uint8_t v_b_boxed_565_; lean_object* v_res_566_; 
v_b_boxed_565_ = lean_unbox(v_b_562_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg(v_upperBound_558_, v_args_559_, v_val_560_, v_a_561_, v_b_boxed_565_, v___y_563_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v___y_563_);
lean_dec_ref(v_val_560_);
lean_dec_ref(v_args_559_);
lean_dec(v_upperBound_558_);
return v_res_566_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg(lean_object* v_as_567_, size_t v_i_568_, size_t v_stop_569_, uint8_t v_b_570_, lean_object* v___y_571_){
_start:
{
uint8_t v_a_574_; uint8_t v___x_579_; 
v___x_579_ = lean_usize_dec_eq(v_i_568_, v_stop_569_);
if (v___x_579_ == 0)
{
lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v___x_580_ = lean_array_uget_borrowed(v_as_567_, v_i_568_);
lean_inc(v___x_580_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v___x_580_, v___x_579_, v___y_571_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
uint8_t v___x_583_; 
v___x_583_ = lean_unbox(v___y_581_);
if (v___x_583_ == 0)
{
lean_dec(v___y_581_);
v_a_574_ = v_b_570_;
goto v___jp_573_;
}
else
{
uint8_t v___x_584_; 
v___x_584_ = lean_unbox(v___y_581_);
lean_dec(v___y_581_);
v_a_574_ = v___x_584_;
goto v___jp_573_;
}
}
else
{
struct lean_results_1 _res = {v___y_581_, v___y_582_};
return _res;
}
}
else
{
uint8_t v_tag_585_; lean_object* v___x_586_; 
v_tag_585_ = 0;
v___x_586_ = lean_box(v_b_570_);
struct lean_results_1 _res = {v___x_586_, v_tag_585_};
return _res;
}
v___jp_573_:
{
size_t v___x_575_; size_t v___x_576_; 
v___x_575_ = ((size_t)1ULL);
v___x_576_ = lean_usize_add(v_i_568_, v___x_575_);
v_i_568_ = v___x_576_;
v_b_570_ = v_a_574_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg___boxed(lean_object* v_as_587_, lean_object* v_i_588_, lean_object* v_stop_589_, lean_object* v_b_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
size_t v_i_boxed_593_; size_t v_stop_boxed_594_; uint8_t v_b_boxed_595_; lean_object* v_res_596_; 
v_i_boxed_593_ = lean_unbox_usize(v_i_588_);
lean_dec(v_i_588_);
v_stop_boxed_594_ = lean_unbox_usize(v_stop_589_);
lean_dec(v_stop_589_);
v_b_boxed_595_ = lean_unbox(v_b_590_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg(v_as_587_, v_i_boxed_593_, v_stop_boxed_594_, v_b_boxed_595_, v___y_591_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec(v___y_591_);
lean_dec_ref(v_as_587_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg(lean_object* v_value_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_){
_start:
{
switch(lean_obj_tag(v_value_597_))
{
case 2:
{
lean_object* v_struct_604_; lean_object* v___x_605_; uint8_t v___x_606_; 
v_struct_604_ = lean_ctor_get(v_value_597_, 2);
lean_inc(v_struct_604_);
lean_dec_ref_known(v_value_597_, 3);
v___x_605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_605_, 0, v_struct_604_);
v___x_606_ = 1;
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v___x_605_, v___x_606_, v_a_598_);
}
case 3:
{
lean_object* v_declName_609_; lean_object* v_args_610_; lean_object* v___y_611_; uint8_t v___y_612_; 
v_declName_609_ = lean_ctor_get(v_value_597_, 0);
lean_inc(v_declName_609_);
v_args_610_ = lean_ctor_get(v_value_597_, 2);
lean_inc_ref(v_args_610_);
lean_dec_ref_known(v_value_597_, 3);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getImpureSignature_x3f___redArg(v_declName_609_, v_a_602_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
if (!lean_is_scalar(v___y_611_))
{
lean_object* v_val_623_; lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v_val_623_ = lean_ctor_get(v___y_611_, 0);
lean_inc(v_val_623_);
lean_dec_ref_known(v___y_611_, 1);
v___x_624_ = lean_array_get_size(v_args_610_);
v___x_625_ = lean_unsigned_to_nat(0u);
v___x_626_ = 0;
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg(v___x_624_, v_args_610_, v_val_623_, v___x_625_, v___x_626_, v_a_598_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec(v_val_623_);
lean_dec_ref(v_args_610_);
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
else
{
uint8_t v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_613_ = 0;
v___x_614_ = lean_unsigned_to_nat(0u);
v___x_615_ = lean_array_get_size(v_args_610_);
v___x_616_ = lean_nat_dec_lt(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
uint8_t v_tag_617_; lean_object* v___x_618_; 
lean_dec_ref(v_args_610_);
v_tag_617_ = 0;
v___x_618_ = lean_box(v___x_613_);
struct lean_results_1 _res = {v___x_618_, v_tag_617_};
return _res;
}
else
{
size_t v___x_619_; size_t v___x_620_; lean_object* v___y_621_; uint8_t v___y_622_; 
v___x_619_ = ((size_t)0ULL);
v___x_620_ = lean_usize_of_nat(v___x_615_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg(v_args_610_, v___x_619_, v___x_620_, v___x_613_, v_a_598_);
v___y_621_ = _res.v0;
v___y_622_ = _res.v1;
}
lean_dec_ref(v_args_610_);
struct lean_results_1 _res = {v___y_621_, v___y_622_};
return _res;
}
}
}
else
{
uint8_t v_tag_629_; 
lean_dec_ref(v_args_610_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_611_, v_tag_629_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_630_; lean_object* v_args_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v___y_634_; uint8_t v___y_635_; lean_object* v___x_636_; lean_object* v___x_637_; uint8_t v___x_638_; 
v_fvarId_630_ = lean_ctor_get(v_value_597_, 0);
lean_inc(v_fvarId_630_);
v_args_631_ = lean_ctor_get(v_value_597_, 1);
lean_inc_ref(v_args_631_);
lean_dec_ref_known(v_value_597_, 2);
v___x_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_632_, 0, v_fvarId_630_);
v___x_633_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg___redArg(v___x_632_, v___x_633_, v_a_598_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
v___x_636_ = lean_unsigned_to_nat(0u);
v___x_637_ = lean_array_get_size(v_args_631_);
v___x_638_ = lean_nat_dec_lt(v___x_636_, v___x_637_);
if (v___x_638_ == 0)
{
lean_dec_ref(v_args_631_);
struct lean_results_1 _res = {v___y_634_, v___y_635_};
return _res;
}
else
{
size_t v___x_639_; size_t v___x_640_; uint8_t v___x_641_; lean_object* v___y_642_; uint8_t v___y_643_; 
v___x_639_ = ((size_t)0ULL);
v___x_640_ = lean_usize_of_nat(v___x_637_);
v___x_641_ = lean_unbox(v___y_634_);
lean_dec(v___y_634_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg(v_args_631_, v___x_639_, v___x_640_, v___x_641_, v_a_598_);
v___y_642_ = _res.v0;
v___y_643_ = _res.v1;
}
lean_dec_ref(v_args_631_);
struct lean_results_1 _res = {v___y_642_, v___y_643_};
return _res;
}
}
default: 
{
uint8_t v___x_644_; uint8_t v_tag_645_; lean_object* v___x_646_; 
lean_dec(v_value_597_);
v___x_644_ = 0;
v_tag_645_ = 0;
v___x_646_ = lean_box(v___x_644_);
struct lean_results_1 _res = {v___x_646_, v_tag_645_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg___boxed(lean_object* v_value_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_){
_start:
{
lean_object* v_res_654_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg(v_value_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_);
v_res_654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_654_, 0, _res.v0);
}
lean_dec(v_a_652_);
lean_dec_ref(v_a_651_);
lean_dec(v_a_650_);
lean_dec_ref(v_a_649_);
lean_dec(v_a_648_);
return v_res_654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue(lean_object* v_env_655_, lean_object* v_value_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg(v_value_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___boxed(lean_object* v_env_665_, lean_object* v_value_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue(v_env_665_, v_value_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
lean_dec(v_a_669_);
lean_dec_ref(v_a_668_);
lean_dec(v_a_667_);
lean_dec_ref(v_env_665_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0(lean_object* v_as_674_, size_t v_i_675_, size_t v_stop_676_, uint8_t v_b_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___redArg(v_as_674_, v_i_675_, v_stop_676_, v_b_677_, v___y_678_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0___boxed(lean_object* v_as_686_, lean_object* v_i_687_, lean_object* v_stop_688_, lean_object* v_b_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
size_t v_i_boxed_696_; size_t v_stop_boxed_697_; uint8_t v_b_boxed_698_; lean_object* v_res_699_; 
v_i_boxed_696_ = lean_unbox_usize(v_i_687_);
lean_dec(v_i_687_);
v_stop_boxed_697_ = lean_unbox_usize(v_stop_688_);
lean_dec(v_stop_688_);
v_b_boxed_698_ = lean_unbox(v_b_689_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__0(v_as_686_, v_i_boxed_696_, v_stop_boxed_697_, v_b_boxed_698_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v_as_686_);
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1(lean_object* v_upperBound_700_, lean_object* v_args_701_, lean_object* v_val_702_, lean_object* v_inst_703_, lean_object* v_R_704_, lean_object* v_a_705_, uint8_t v_b_706_, lean_object* v_c_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___redArg(v_upperBound_700_, v_args_701_, v_val_702_, v_a_705_, v_b_706_, v___y_708_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1___boxed(lean_object* v_upperBound_716_, lean_object* v_args_717_, lean_object* v_val_718_, lean_object* v_inst_719_, lean_object* v_R_720_, lean_object* v_a_721_, lean_object* v_b_722_, lean_object* v_c_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
uint8_t v_b_boxed_730_; lean_object* v_res_731_; 
v_b_boxed_730_ = lean_unbox(v_b_722_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__1(v_upperBound_716_, v_args_717_, v_val_718_, v_inst_719_, v_R_720_, v_a_721_, v_b_boxed_730_, v_c_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_731_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v_val_718_);
lean_dec_ref(v_args_717_);
lean_dec(v_upperBound_716_);
return v_res_731_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2(lean_object* v_as_732_, size_t v_i_733_, size_t v_stop_734_, uint8_t v_b_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___redArg(v_as_732_, v_i_733_, v_stop_734_, v_b_735_, v___y_736_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2___boxed(lean_object* v_as_744_, lean_object* v_i_745_, lean_object* v_stop_746_, lean_object* v_b_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
size_t v_i_boxed_754_; size_t v_stop_boxed_755_; uint8_t v_b_boxed_756_; lean_object* v_res_757_; 
v_i_boxed_754_ = lean_unbox_usize(v_i_745_);
lean_dec(v_i_745_);
v_stop_boxed_755_ = lean_unbox_usize(v_stop_746_);
lean_dec(v_stop_746_);
v_b_boxed_756_ = lean_unbox(v_b_747_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue_spec__2(v_as_744_, v_i_boxed_754_, v_stop_boxed_755_, v_b_boxed_756_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v_as_744_);
return v_res_757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg(lean_object* v_value_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_){
_start:
{
if (lean_ptr_tag(v_value_758_) == 0)
{
lean_object* v_decl_765_; lean_object* v_value_766_; 
v_decl_765_ = lean_ctor_get(v_value_758_, 0);
lean_inc_ref(v_decl_765_);
lean_dec_ref_known(v_value_758_, 1);
v_value_766_ = lean_ctor_get(v_decl_765_, 3);
lean_inc(v_value_766_);
lean_dec_ref(v_decl_765_);
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitLetValue___redArg(v_value_766_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_);
}
else
{
uint8_t v___x_769_; uint8_t v_tag_770_; lean_object* v___x_771_; 
lean_dec_ref(v_value_758_);
v___x_769_ = 0;
v_tag_770_ = 0;
v___x_771_ = lean_box(v___x_769_);
struct lean_results_1 _res = {v___x_771_, v_tag_770_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg___boxed(lean_object* v_value_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_res_779_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg(v_value_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
v_res_779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_779_, 0, _res.v0);
}
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
lean_dec(v_a_773_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl(lean_object* v_env_780_, lean_object* v_value_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg(v_value_781_, v_a_782_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___boxed(lean_object* v_env_790_, lean_object* v_value_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_){
_start:
{
lean_object* v_res_798_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl(v_env_790_, v_value_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_);
v_res_798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_798_, 0, _res.v0);
}
lean_dec(v_a_796_);
lean_dec_ref(v_a_795_);
lean_dec(v_a_794_);
lean_dec_ref(v_a_793_);
lean_dec(v_a_792_);
lean_dec_ref(v_env_790_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2___redArg(lean_object* v_a_799_, lean_object* v_b_800_, lean_object* v_x_801_){
_start:
{
if (!lean_is_scalar(v_x_801_))
{
lean_object* v_key_802_; lean_object* v_value_803_; lean_object* v_tail_804_; lean_object* v___x_806_; uint8_t v_isShared_807_; uint8_t v_isSharedCheck_816_; 
v_key_802_ = lean_ctor_get(v_x_801_, 0);
v_value_803_ = lean_ctor_get(v_x_801_, 1);
v_tail_804_ = lean_ctor_get(v_x_801_, 2);
v_isSharedCheck_816_ = !lean_is_exclusive(v_x_801_);
if (v_isSharedCheck_816_ == 0)
{
v___x_806_ = v_x_801_;
v_isShared_807_ = v_isSharedCheck_816_;
goto v_resetjp_805_;
}
else
{
lean_inc(v_tail_804_);
lean_inc(v_value_803_);
lean_inc(v_key_802_);
lean_dec(v_x_801_);
v___x_806_ = lean_box(0);
v_isShared_807_ = v_isSharedCheck_816_;
goto v_resetjp_805_;
}
v_resetjp_805_:
{
uint8_t v___x_808_; 
v___x_808_ = l_Lean_instBEqFVarId_beq(v_key_802_, v_a_799_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_809_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2___redArg(v_a_799_, v_b_800_, v_tail_804_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 2, v___x_809_);
v___x_811_ = v___x_806_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_key_802_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_value_803_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v___x_809_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
else
{
lean_object* v___x_814_; 
lean_dec(v_value_803_);
lean_dec(v_key_802_);
if (v_isShared_807_ == 0)
{
lean_ctor_set(v___x_806_, 1, v_b_800_);
lean_ctor_set(v___x_806_, 0, v_a_799_);
v___x_814_ = v___x_806_;
goto v_reusejp_813_;
}
else
{
lean_object* v_reuseFailAlloc_815_; 
v_reuseFailAlloc_815_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_815_, 0, v_a_799_);
lean_ctor_set(v_reuseFailAlloc_815_, 1, v_b_800_);
lean_ctor_set(v_reuseFailAlloc_815_, 2, v_tail_804_);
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
lean_dec(v_b_800_);
lean_dec(v_a_799_);
return v_x_801_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(lean_object* v_m_817_, lean_object* v_a_818_, lean_object* v_b_819_){
_start:
{
lean_object* v_size_820_; lean_object* v_buckets_821_; lean_object* v___x_823_; uint8_t v_isShared_824_; uint8_t v_isSharedCheck_864_; 
v_size_820_ = lean_ctor_get(v_m_817_, 0);
v_buckets_821_ = lean_ctor_get(v_m_817_, 1);
v_isSharedCheck_864_ = !lean_is_exclusive(v_m_817_);
if (v_isSharedCheck_864_ == 0)
{
v___x_823_ = v_m_817_;
v_isShared_824_ = v_isSharedCheck_864_;
goto v_resetjp_822_;
}
else
{
lean_inc(v_buckets_821_);
lean_inc(v_size_820_);
lean_dec(v_m_817_);
v___x_823_ = lean_box(0);
v_isShared_824_ = v_isSharedCheck_864_;
goto v_resetjp_822_;
}
v_resetjp_822_:
{
lean_object* v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v___x_828_; uint64_t v_fold_829_; uint64_t v___x_830_; uint64_t v___x_831_; uint64_t v___x_832_; size_t v___x_833_; size_t v___x_834_; size_t v___x_835_; size_t v___x_836_; size_t v___x_837_; lean_object* v_bkt_838_; uint8_t v___x_839_; 
v___x_825_ = lean_array_get_size(v_buckets_821_);
v___x_826_ = l_Lean_instHashableFVarId_hash(v_a_818_);
v___x_827_ = 32ULL;
v___x_828_ = lean_uint64_shift_right(v___x_826_, v___x_827_);
v_fold_829_ = lean_uint64_xor(v___x_826_, v___x_828_);
v___x_830_ = 16ULL;
v___x_831_ = lean_uint64_shift_right(v_fold_829_, v___x_830_);
v___x_832_ = lean_uint64_xor(v_fold_829_, v___x_831_);
v___x_833_ = lean_uint64_to_usize(v___x_832_);
v___x_834_ = lean_usize_of_nat(v___x_825_);
v___x_835_ = ((size_t)1ULL);
v___x_836_ = lean_usize_sub(v___x_834_, v___x_835_);
v___x_837_ = lean_usize_land(v___x_833_, v___x_836_);
v_bkt_838_ = lean_array_uget_borrowed(v_buckets_821_, v___x_837_);
v___x_839_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0_spec__0___redArg(v_a_818_, v_bkt_838_);
if (v___x_839_ == 0)
{
lean_object* v___x_840_; lean_object* v_size_x27_841_; lean_object* v___x_842_; lean_object* v_buckets_x27_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_840_ = lean_unsigned_to_nat(1u);
v_size_x27_841_ = lean_nat_add(v_size_820_, v___x_840_);
lean_dec(v_size_820_);
lean_inc(v_bkt_838_);
v___x_842_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_842_, 0, v_a_818_);
lean_ctor_set(v___x_842_, 1, v_b_819_);
lean_ctor_set(v___x_842_, 2, v_bkt_838_);
v_buckets_x27_843_ = lean_array_uset(v_buckets_821_, v___x_837_, v___x_842_);
v___x_844_ = lean_unsigned_to_nat(4u);
v___x_845_ = lean_nat_mul(v_size_x27_841_, v___x_844_);
v___x_846_ = lean_unsigned_to_nat(3u);
v___x_847_ = lean_nat_div(v___x_845_, v___x_846_);
lean_dec(v___x_845_);
v___x_848_ = lean_array_get_size(v_buckets_x27_843_);
v___x_849_ = lean_nat_dec_le(v___x_847_, v___x_848_);
lean_dec(v___x_847_);
if (v___x_849_ == 0)
{
lean_object* v_val_850_; lean_object* v___x_852_; 
v_val_850_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__1_spec__2___redArg(v_buckets_x27_843_);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 1, v_val_850_);
lean_ctor_set(v___x_823_, 0, v_size_x27_841_);
v___x_852_ = v___x_823_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v_size_x27_841_);
lean_ctor_set(v_reuseFailAlloc_853_, 1, v_val_850_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
else
{
lean_object* v___x_855_; 
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 1, v_buckets_x27_843_);
lean_ctor_set(v___x_823_, 0, v_size_x27_841_);
v___x_855_ = v___x_823_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_size_x27_841_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_buckets_x27_843_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
else
{
lean_object* v___x_857_; lean_object* v_buckets_x27_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_862_; 
lean_inc(v_bkt_838_);
v___x_857_ = lean_box(0);
v_buckets_x27_858_ = lean_array_uset(v_buckets_821_, v___x_837_, v___x_857_);
v___x_859_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2___redArg(v_a_818_, v_b_819_, v_bkt_838_);
v___x_860_ = lean_array_uset(v_buckets_x27_858_, v___x_837_, v___x_859_);
if (v_isShared_824_ == 0)
{
lean_ctor_set(v___x_823_, 1, v___x_860_);
v___x_862_ = v___x_823_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_size_820_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v___x_860_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg(lean_object* v_a_865_, lean_object* v_x_866_){
_start:
{
if (!lean_is_scalar(v_x_866_))
{
lean_object* v_key_868_; lean_object* v_value_869_; lean_object* v_tail_870_; uint8_t v___x_871_; 
v_key_868_ = lean_ctor_get(v_x_866_, 0);
v_value_869_ = lean_ctor_get(v_x_866_, 1);
v_tail_870_ = lean_ctor_get(v_x_866_, 2);
v___x_871_ = l_Lean_instBEqFVarId_beq(v_key_868_, v_a_865_);
if (v___x_871_ == 0)
{
v_x_866_ = v_tail_870_;
goto _start;
}
else
{
lean_object* v___x_873_; 
lean_inc(v_value_869_);
v___x_873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_873_, 0, v_value_869_);
return v___x_873_;
}
}
else
{
lean_object* v___x_867_; 
v___x_867_ = lean_box(0);
return v___x_867_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_874_, lean_object* v_x_875_){
_start:
{
lean_object* v_res_876_; 
v_res_876_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg(v_a_874_, v_x_875_);
lean_dec(v_x_875_);
lean_dec(v_a_874_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(lean_object* v_m_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_buckets_879_; lean_object* v___x_880_; uint64_t v___x_881_; uint64_t v___x_882_; uint64_t v___x_883_; uint64_t v_fold_884_; uint64_t v___x_885_; uint64_t v___x_886_; uint64_t v___x_887_; size_t v___x_888_; size_t v___x_889_; size_t v___x_890_; size_t v___x_891_; size_t v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
v_buckets_879_ = lean_ctor_get(v_m_877_, 1);
v___x_880_ = lean_array_get_size(v_buckets_879_);
v___x_881_ = l_Lean_instHashableFVarId_hash(v_a_878_);
v___x_882_ = 32ULL;
v___x_883_ = lean_uint64_shift_right(v___x_881_, v___x_882_);
v_fold_884_ = lean_uint64_xor(v___x_881_, v___x_883_);
v___x_885_ = 16ULL;
v___x_886_ = lean_uint64_shift_right(v_fold_884_, v___x_885_);
v___x_887_ = lean_uint64_xor(v_fold_884_, v___x_886_);
v___x_888_ = lean_uint64_to_usize(v___x_887_);
v___x_889_ = lean_usize_of_nat(v___x_880_);
v___x_890_ = ((size_t)1ULL);
v___x_891_ = lean_usize_sub(v___x_889_, v___x_890_);
v___x_892_ = lean_usize_land(v___x_888_, v___x_891_);
v___x_893_ = lean_array_uget_borrowed(v_buckets_879_, v___x_892_);
v___x_894_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg(v_a_878_, v___x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg___boxed(lean_object* v_m_895_, lean_object* v_a_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(v_m_895_, v_a_896_);
lean_dec(v_a_896_);
lean_dec_ref(v_m_895_);
return v_res_897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg(lean_object* v_plannedDecision_898_, lean_object* v_var_899_, lean_object* v_a_900_){
_start:
{
lean_object* v___x_902_; lean_object* v___x_903_; 
v___x_902_ = lean_st_ref_get(v_a_900_);
v___x_903_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(v___x_902_, v_var_899_);
lean_dec(v___x_902_);
if (lean_obj_tag(v___x_903_) == 1)
{
lean_object* v_val_904_; 
v_val_904_ = lean_ctor_get(v___x_903_, 0);
lean_inc(v_val_904_);
lean_dec_ref_known(v___x_903_, 1);
if (lean_obj_tag(v_val_904_) == 3)
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v_tag_909_; 
v___x_905_ = lean_st_ref_take(v_a_900_);
v___x_906_ = lean_box(0);
v___x_907_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v___x_905_, v_var_899_, v_plannedDecision_898_);
v___x_908_ = lean_st_ref_put(v_a_900_, v___x_907_);
v_tag_909_ = 0;
struct lean_results_1 _res = {v___x_906_, v_tag_909_};
return _res;
}
else
{
uint8_t v___x_910_; 
v___x_910_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_val_904_, v_plannedDecision_898_);
lean_dec(v_plannedDecision_898_);
lean_dec(v_val_904_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v_tag_916_; 
v___x_911_ = lean_st_ref_take(v_a_900_);
v___x_912_ = lean_box(0);
v___x_913_ = lean_box(2);
v___x_914_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v___x_911_, v_var_899_, v___x_913_);
v___x_915_ = lean_st_ref_put(v_a_900_, v___x_914_);
v_tag_916_ = 0;
struct lean_results_1 _res = {v___x_912_, v_tag_916_};
return _res;
}
else
{
lean_object* v___x_917_; uint8_t v_tag_918_; 
lean_dec(v_var_899_);
v___x_917_ = lean_box(0);
v_tag_918_ = 0;
struct lean_results_1 _res = {v___x_917_, v_tag_918_};
return _res;
}
}
}
else
{
lean_object* v___x_919_; uint8_t v_tag_920_; 
lean_dec(v___x_903_);
lean_dec(v_var_899_);
lean_dec(v_plannedDecision_898_);
v___x_919_ = lean_box(0);
v_tag_920_ = 0;
struct lean_results_1 _res = {v___x_919_, v_tag_920_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg___boxed(lean_object* v_plannedDecision_921_, lean_object* v_var_922_, lean_object* v_a_923_, lean_object* v_a_924_){
_start:
{
lean_object* v_res_925_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg(v_plannedDecision_921_, v_var_922_, v_a_923_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v_a_923_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar(lean_object* v_plannedDecision_926_, lean_object* v_var_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___redArg(v_plannedDecision_926_, v_var_927_, v_a_928_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___boxed(lean_object* v_plannedDecision_937_, lean_object* v_var_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar(v_plannedDecision_937_, v_var_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec(v_a_939_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0(lean_object* v_00_u03b2_947_, lean_object* v_m_948_, lean_object* v_a_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(v_m_948_, v_a_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___boxed(lean_object* v_00_u03b2_951_, lean_object* v_m_952_, lean_object* v_a_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0(v_00_u03b2_951_, v_m_952_, v_a_953_);
lean_dec(v_a_953_);
lean_dec_ref(v_m_952_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1(lean_object* v_00_u03b2_955_, lean_object* v_m_956_, lean_object* v_a_957_, lean_object* v_b_958_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_m_956_, v_a_957_, v_b_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0(lean_object* v_00_u03b2_960_, lean_object* v_a_961_, lean_object* v_x_962_){
_start:
{
lean_object* v___x_963_; 
v___x_963_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___redArg(v_a_961_, v_x_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_964_, lean_object* v_a_965_, lean_object* v_x_966_){
_start:
{
lean_object* v_res_967_; 
v_res_967_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0_spec__0(v_00_u03b2_964_, v_a_965_, v_x_966_);
lean_dec(v_x_966_);
lean_dec(v_a_965_);
return v_res_967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2(lean_object* v_00_u03b2_968_, lean_object* v_a_969_, lean_object* v_b_970_, lean_object* v_x_971_){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1_spec__2___redArg(v_a_969_, v_b_970_, v_x_971_);
return v___x_972_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg(lean_object* v_alt_973_, lean_object* v_f_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
switch(lean_ptr_tag(v_alt_973_))
{
case 0:
{
lean_object* v_code_982_; lean_object* v___x_983_; 
v_code_982_ = lean_ctor_get(v_alt_973_, 2);
lean_inc_ref(v_code_982_);
lean_dec_ref_known(v_alt_973_, 3);
lean_inc(v___y_980_);
lean_inc_ref(v___y_979_);
lean_inc(v___y_978_);
lean_inc_ref(v___y_977_);
lean_inc(v___y_976_);
lean_inc(v___y_975_);
v___x_983_ = lean_apply_8(v_f_974_, v_code_982_, v___y_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_983_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_983_);
lean_dec_ref(v___x_983_);
return _res;
}
case 1:
{
lean_object* v_code_984_; lean_object* v___x_985_; 
v_code_984_ = lean_ctor_get(v_alt_973_, 1);
lean_inc_ref(v_code_984_);
lean_dec_ref_known(v_alt_973_, 2);
lean_inc(v___y_980_);
lean_inc_ref(v___y_979_);
lean_inc(v___y_978_);
lean_inc_ref(v___y_977_);
lean_inc(v___y_976_);
lean_inc(v___y_975_);
v___x_985_ = lean_apply_8(v_f_974_, v_code_984_, v___y_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_985_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_985_);
lean_dec_ref(v___x_985_);
return _res;
}
case 2:
{
lean_object* v_code_986_; lean_object* v___x_987_; 
v_code_986_ = lean_ctor_get(v_alt_973_, 0);
lean_inc_ref(v_code_986_);
lean_dec_ref_known(v_alt_973_, 1);
lean_inc(v___y_980_);
lean_inc_ref(v___y_979_);
lean_inc(v___y_978_);
lean_inc_ref(v___y_977_);
lean_inc(v___y_976_);
lean_inc(v___y_975_);
v___x_987_ = lean_apply_8(v_f_974_, v_code_986_, v___y_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_987_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_987_);
lean_dec_ref(v___x_987_);
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg___boxed(lean_object* v_alt_988_, lean_object* v_f_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v_res_997_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg(v_alt_988_, v_f_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec(v___y_990_);
return v_res_997_;
}
}
static lean_object* _init_l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l_instMonadEIO___redArg();
return v___x_998_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(lean_object* v_msg_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v_toApplicative_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1076_; 
v___x_1011_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0);
v___x_1012_ = l_StateRefT_x27_instMonad___redArg(v___x_1011_);
v_toApplicative_1013_ = lean_ctor_get(v___x_1012_, 0);
v_isSharedCheck_1076_ = !lean_is_exclusive(v___x_1012_);
if (v_isSharedCheck_1076_ == 0)
{
lean_object* v_unused_1077_; 
v_unused_1077_ = lean_ctor_get(v___x_1012_, 1);
lean_dec(v_unused_1077_);
v___x_1015_ = v___x_1012_;
v_isShared_1016_ = v_isSharedCheck_1076_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_toApplicative_1013_);
lean_dec(v___x_1012_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1076_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v_toFunctor_1017_; lean_object* v_toSeq_1018_; lean_object* v_toSeqLeft_1019_; lean_object* v_toSeqRight_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1074_; 
v_toFunctor_1017_ = lean_ctor_get(v_toApplicative_1013_, 0);
v_toSeq_1018_ = lean_ctor_get(v_toApplicative_1013_, 2);
v_toSeqLeft_1019_ = lean_ctor_get(v_toApplicative_1013_, 3);
v_toSeqRight_1020_ = lean_ctor_get(v_toApplicative_1013_, 4);
v_isSharedCheck_1074_ = !lean_is_exclusive(v_toApplicative_1013_);
if (v_isSharedCheck_1074_ == 0)
{
lean_object* v_unused_1075_; 
v_unused_1075_ = lean_ctor_get(v_toApplicative_1013_, 1);
lean_dec(v_unused_1075_);
v___x_1022_ = v_toApplicative_1013_;
v_isShared_1023_ = v_isSharedCheck_1074_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_toSeqRight_1020_);
lean_inc(v_toSeqLeft_1019_);
lean_inc(v_toSeq_1018_);
lean_inc(v_toFunctor_1017_);
lean_dec(v_toApplicative_1013_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1074_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v___f_1024_; lean_object* v___f_1025_; lean_object* v___f_1026_; lean_object* v___f_1027_; lean_object* v___x_1028_; lean_object* v___f_1029_; lean_object* v___f_1030_; lean_object* v___f_1031_; lean_object* v___x_1033_; 
v___f_1024_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__1));
v___f_1025_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_1017_);
v___f_1026_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1026_, 0, v_toFunctor_1017_);
v___f_1027_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1027_, 0, v_toFunctor_1017_);
v___x_1028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___f_1026_);
lean_ctor_set(v___x_1028_, 1, v___f_1027_);
v___f_1029_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1029_, 0, v_toSeqRight_1020_);
v___f_1030_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1030_, 0, v_toSeqLeft_1019_);
v___f_1031_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1031_, 0, v_toSeq_1018_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 4, v___f_1029_);
lean_ctor_set(v___x_1022_, 3, v___f_1030_);
lean_ctor_set(v___x_1022_, 2, v___f_1031_);
lean_ctor_set(v___x_1022_, 1, v___f_1024_);
lean_ctor_set(v___x_1022_, 0, v___x_1028_);
v___x_1033_ = v___x_1022_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v___x_1028_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v___f_1024_);
lean_ctor_set(v_reuseFailAlloc_1073_, 2, v___f_1031_);
lean_ctor_set(v_reuseFailAlloc_1073_, 3, v___f_1030_);
lean_ctor_set(v_reuseFailAlloc_1073_, 4, v___f_1029_);
v___x_1033_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1035_; 
if (v_isShared_1016_ == 0)
{
lean_ctor_set(v___x_1015_, 1, v___f_1025_);
lean_ctor_set(v___x_1015_, 0, v___x_1033_);
v___x_1035_ = v___x_1015_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1072_, 1, v___f_1025_);
v___x_1035_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
lean_object* v___x_1036_; lean_object* v_toApplicative_1037_; lean_object* v___x_1039_; uint8_t v_isShared_1040_; uint8_t v_isSharedCheck_1070_; 
v___x_1036_ = l_StateRefT_x27_instMonad___redArg(v___x_1035_);
v_toApplicative_1037_ = lean_ctor_get(v___x_1036_, 0);
v_isSharedCheck_1070_ = !lean_is_exclusive(v___x_1036_);
if (v_isSharedCheck_1070_ == 0)
{
lean_object* v_unused_1071_; 
v_unused_1071_ = lean_ctor_get(v___x_1036_, 1);
lean_dec(v_unused_1071_);
v___x_1039_ = v___x_1036_;
v_isShared_1040_ = v_isSharedCheck_1070_;
goto v_resetjp_1038_;
}
else
{
lean_inc(v_toApplicative_1037_);
lean_dec(v___x_1036_);
v___x_1039_ = lean_box(0);
v_isShared_1040_ = v_isSharedCheck_1070_;
goto v_resetjp_1038_;
}
v_resetjp_1038_:
{
lean_object* v_toFunctor_1041_; lean_object* v_toSeq_1042_; lean_object* v_toSeqLeft_1043_; lean_object* v_toSeqRight_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1068_; 
v_toFunctor_1041_ = lean_ctor_get(v_toApplicative_1037_, 0);
v_toSeq_1042_ = lean_ctor_get(v_toApplicative_1037_, 2);
v_toSeqLeft_1043_ = lean_ctor_get(v_toApplicative_1037_, 3);
v_toSeqRight_1044_ = lean_ctor_get(v_toApplicative_1037_, 4);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_toApplicative_1037_);
if (v_isSharedCheck_1068_ == 0)
{
lean_object* v_unused_1069_; 
v_unused_1069_ = lean_ctor_get(v_toApplicative_1037_, 1);
lean_dec(v_unused_1069_);
v___x_1046_ = v_toApplicative_1037_;
v_isShared_1047_ = v_isSharedCheck_1068_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_toSeqRight_1044_);
lean_inc(v_toSeqLeft_1043_);
lean_inc(v_toSeq_1042_);
lean_inc(v_toFunctor_1041_);
lean_dec(v_toApplicative_1037_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1068_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___f_1048_; lean_object* v___f_1049_; lean_object* v___f_1050_; lean_object* v___f_1051_; lean_object* v___x_1052_; lean_object* v___f_1053_; lean_object* v___f_1054_; lean_object* v___f_1055_; lean_object* v___x_1057_; 
v___f_1048_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__3));
v___f_1049_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_1041_);
v___f_1050_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1050_, 0, v_toFunctor_1041_);
v___f_1051_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1051_, 0, v_toFunctor_1041_);
v___x_1052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___f_1050_);
lean_ctor_set(v___x_1052_, 1, v___f_1051_);
v___f_1053_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1053_, 0, v_toSeqRight_1044_);
v___f_1054_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1054_, 0, v_toSeqLeft_1043_);
v___f_1055_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1055_, 0, v_toSeq_1042_);
if (v_isShared_1047_ == 0)
{
lean_ctor_set(v___x_1046_, 4, v___f_1053_);
lean_ctor_set(v___x_1046_, 3, v___f_1054_);
lean_ctor_set(v___x_1046_, 2, v___f_1055_);
lean_ctor_set(v___x_1046_, 1, v___f_1048_);
lean_ctor_set(v___x_1046_, 0, v___x_1052_);
v___x_1057_ = v___x_1046_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v___x_1052_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v___f_1048_);
lean_ctor_set(v_reuseFailAlloc_1067_, 2, v___f_1055_);
lean_ctor_set(v_reuseFailAlloc_1067_, 3, v___f_1054_);
lean_ctor_set(v_reuseFailAlloc_1067_, 4, v___f_1053_);
v___x_1057_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
lean_object* v___x_1059_; 
if (v_isShared_1040_ == 0)
{
lean_ctor_set(v___x_1039_, 1, v___f_1049_);
lean_ctor_set(v___x_1039_, 0, v___x_1057_);
v___x_1059_ = v___x_1039_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v___x_1057_);
lean_ctor_set(v_reuseFailAlloc_1066_, 1, v___f_1049_);
v___x_1059_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_6684__overap_1064_; lean_object* v___x_1065_; 
v___x_1060_ = l_ReaderT_instMonad___redArg(v___x_1059_);
v___x_1061_ = l_StateRefT_x27_instMonad___redArg(v___x_1060_);
v___x_1062_ = lean_box(0);
v___x_1063_ = l_instInhabitedOfMonad___redArg(v___x_1061_, v___x_1062_);
v___x_6684__overap_1064_ = lean_panic_fn_borrowed(v___x_1063_, v_msg_1003_);
lean_dec(v___x_1063_);
lean_inc(v___y_1009_);
lean_inc_ref(v___y_1008_);
lean_inc(v___y_1007_);
lean_inc_ref(v___y_1006_);
lean_inc(v___y_1005_);
lean_inc(v___y_1004_);
v___x_1065_ = lean_apply_7(v___x_6684__overap_1064_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1065_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1065_);
lean_dec_ref(v___x_1065_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___boxed(lean_object* v_msg_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_res_1086_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(v_msg_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1086_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec(v___y_1079_);
return v_res_1086_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1090_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__2));
v___x_1091_ = lean_unsigned_to_nat(40u);
v___x_1092_ = lean_unsigned_to_nat(49u);
v___x_1093_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__1));
v___x_1094_ = ((lean_object*)(l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__0));
v___x_1095_ = l_mkPanicMessageWithDecl(v___x_1094_, v___x_1093_, v___x_1092_, v___x_1091_, v___x_1090_);
return v___x_1095_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(lean_object* v_f_1096_, lean_object* v_e_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v_ty_1106_; lean_object* v_body_1107_; uint8_t v___x_1112_; 
v___x_1112_ = l_Lean_Expr_hasFVar(v_e_1097_);
if (v___x_1112_ == 0)
{
lean_object* v___x_1113_; uint8_t v_tag_1114_; 
lean_dec_ref(v_e_1097_);
lean_dec_ref(v_f_1096_);
v___x_1113_ = lean_box(0);
v_tag_1114_ = 0;
struct lean_results_1 _res = {v___x_1113_, v_tag_1114_};
return _res;
}
else
{
switch(lean_ptr_tag(v_e_1097_))
{
case 1:
{
lean_object* v_fvarId_1115_; lean_object* v___x_1116_; 
v_fvarId_1115_ = lean_ctor_get(v_e_1097_, 0);
lean_inc(v_fvarId_1115_);
lean_dec_ref_known(v_e_1097_, 1);
lean_inc(v___y_1103_);
lean_inc_ref(v___y_1102_);
lean_inc(v___y_1101_);
lean_inc_ref(v___y_1100_);
lean_inc(v___y_1099_);
lean_inc(v___y_1098_);
v___x_1116_ = lean_apply_8(v_f_1096_, v_fvarId_1115_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1116_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1116_);
lean_dec_ref(v___x_1116_);
return _res;
}
case 2:
{
lean_object* v___x_1117_; 
lean_dec_ref_known(v_e_1097_, 1);
lean_dec_ref(v_f_1096_);
v___x_1117_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(v___x_1117_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
}
case 5:
{
lean_object* v_fn_1120_; lean_object* v_arg_1121_; lean_object* v___y_1122_; uint8_t v___y_1123_; 
v_fn_1120_ = lean_ctor_get(v_e_1097_, 0);
lean_inc_ref(v_fn_1120_);
v_arg_1121_ = lean_ctor_get(v_e_1097_, 1);
lean_inc_ref(v_arg_1121_);
lean_dec_ref_known(v_e_1097_, 2);
lean_inc_ref(v_f_1096_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1096_, v_fn_1120_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
lean_dec(v___y_1122_);
v_e_1097_ = v_arg_1121_;
goto _start;
}
else
{
lean_dec_ref(v_arg_1121_);
lean_dec_ref(v_f_1096_);
struct lean_results_1 _res = {v___y_1122_, v___y_1123_};
return _res;
}
}
case 6:
{
lean_object* v_binderType_1126_; lean_object* v_body_1127_; 
v_binderType_1126_ = lean_ctor_get(v_e_1097_, 1);
lean_inc_ref(v_binderType_1126_);
v_body_1127_ = lean_ctor_get(v_e_1097_, 2);
lean_inc_ref(v_body_1127_);
lean_dec_ref_known(v_e_1097_, 3);
v_ty_1106_ = v_binderType_1126_;
v_body_1107_ = v_body_1127_;
goto v___jp_1105_;
}
case 7:
{
lean_object* v_binderType_1128_; lean_object* v_body_1129_; 
v_binderType_1128_ = lean_ctor_get(v_e_1097_, 1);
lean_inc_ref(v_binderType_1128_);
v_body_1129_ = lean_ctor_get(v_e_1097_, 2);
lean_inc_ref(v_body_1129_);
lean_dec_ref_known(v_e_1097_, 3);
v_ty_1106_ = v_binderType_1128_;
v_body_1107_ = v_body_1129_;
goto v___jp_1105_;
}
case 8:
{
lean_object* v___x_1130_; 
lean_dec_ref_known(v_e_1097_, 4);
lean_dec_ref(v_f_1096_);
v___x_1130_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(v___x_1130_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
}
case 11:
{
lean_object* v___x_1133_; 
lean_dec_ref_known(v_e_1097_, 3);
lean_dec_ref(v_f_1096_);
v___x_1133_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1(v___x_1133_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
}
default: 
{
lean_object* v___x_1136_; uint8_t v_tag_1137_; 
lean_dec_ref(v_e_1097_);
lean_dec_ref(v_f_1096_);
v___x_1136_ = lean_box(0);
v_tag_1137_ = 0;
struct lean_results_1 _res = {v___x_1136_, v_tag_1137_};
return _res;
}
}
}
v___jp_1105_:
{
lean_object* v___y_1108_; uint8_t v___y_1109_; 
lean_inc_ref(v_f_1096_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1096_, v_ty_1106_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_dec(v___y_1108_);
v_e_1097_ = v_body_1107_;
goto _start;
}
else
{
lean_dec_ref(v_body_1107_);
lean_dec_ref(v_f_1096_);
struct lean_results_1 _res = {v___y_1108_, v___y_1109_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___boxed(lean_object* v_f_1138_, lean_object* v_e_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1138_, v_e_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v_res_1147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1147_, 0, _res.v0);
}
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec(v___y_1140_);
return v_res_1147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(lean_object* v_f_1148_, lean_object* v_param_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v_type_1157_; 
v_type_1157_ = lean_ctor_get(v_param_1149_, 2);
lean_inc_ref(v_type_1157_);
lean_dec_ref(v_param_1149_);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1148_, v_type_1157_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg___boxed(lean_object* v_f_1160_, lean_object* v_param_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
lean_object* v_res_1169_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(v_f_1160_, v_param_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
v_res_1169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1169_, 0, _res.v0);
}
lean_dec(v___y_1167_);
lean_dec_ref(v___y_1166_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec(v___y_1162_);
return v_res_1169_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5(uint8_t v_pu_1170_, lean_object* v_f_1171_, lean_object* v_as_1172_, size_t v_i_1173_, size_t v_stop_1174_, lean_object* v_b_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v___x_1183_; 
v___x_1183_ = lean_usize_dec_eq(v_i_1173_, v_stop_1174_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v___x_1184_ = lean_array_uget_borrowed(v_as_1172_, v_i_1173_);
lean_inc(v___x_1184_);
lean_inc_ref(v_f_1171_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(v_f_1171_, v___x_1184_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
size_t v___x_1187_; size_t v___x_1188_; 
v___x_1187_ = ((size_t)1ULL);
v___x_1188_ = lean_usize_add(v_i_1173_, v___x_1187_);
v_i_1173_ = v___x_1188_;
v_b_1175_ = v___y_1185_;
goto _start;
}
else
{
lean_dec_ref(v_f_1171_);
struct lean_results_1 _res = {v___y_1185_, v___y_1186_};
return _res;
}
}
else
{
uint8_t v_tag_1191_; 
lean_dec_ref(v_f_1171_);
v_tag_1191_ = 0;
struct lean_results_1 _res = {v_b_1175_, v_tag_1191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5___boxed(lean_object* v_pu_1192_, lean_object* v_f_1193_, lean_object* v_as_1194_, lean_object* v_i_1195_, lean_object* v_stop_1196_, lean_object* v_b_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
uint8_t v_pu_boxed_1205_; size_t v_i_boxed_1206_; size_t v_stop_boxed_1207_; lean_object* v_res_1208_; 
v_pu_boxed_1205_ = lean_unbox(v_pu_1192_);
v_i_boxed_1206_ = lean_unbox_usize(v_i_1195_);
lean_dec(v_i_1195_);
v_stop_boxed_1207_ = lean_unbox_usize(v_stop_1196_);
lean_dec(v_stop_1196_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5(v_pu_boxed_1205_, v_f_1193_, v_as_1194_, v_i_boxed_1206_, v_stop_boxed_1207_, v_b_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
v_res_1208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1208_, 0, _res.v0);
}
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v_as_1194_);
return v_res_1208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(lean_object* v_f_1209_, lean_object* v_arg_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_){
_start:
{
switch(lean_obj_tag(v_arg_1210_))
{
case 0:
{
lean_object* v___x_1218_; uint8_t v_tag_1219_; 
lean_dec_ref(v_f_1209_);
v___x_1218_ = lean_box(0);
v_tag_1219_ = 0;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
case 1:
{
lean_object* v_fvarId_1220_; lean_object* v___x_1221_; 
v_fvarId_1220_ = lean_ctor_get(v_arg_1210_, 0);
lean_inc(v_fvarId_1220_);
lean_dec_ref_known(v_arg_1210_, 1);
lean_inc(v___y_1216_);
lean_inc_ref(v___y_1215_);
lean_inc(v___y_1214_);
lean_inc_ref(v___y_1213_);
lean_inc(v___y_1212_);
lean_inc(v___y_1211_);
v___x_1221_ = lean_apply_8(v_f_1209_, v_fvarId_1220_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1221_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1221_);
lean_dec_ref(v___x_1221_);
return _res;
}
case 2:
{
lean_object* v_expr_1222_; 
v_expr_1222_ = lean_ctor_get(v_arg_1210_, 0);
lean_inc_ref(v_expr_1222_);
lean_dec_ref_known(v_arg_1210_, 1);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1209_, v_expr_1222_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg___boxed(lean_object* v_f_1225_, lean_object* v_arg_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_){
_start:
{
lean_object* v_res_1234_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(v_f_1225_, v_arg_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_);
v_res_1234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1234_, 0, _res.v0);
}
lean_dec(v___y_1232_);
lean_dec_ref(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v___y_1229_);
lean_dec(v___y_1228_);
lean_dec(v___y_1227_);
return v_res_1234_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(uint8_t v_pu_1235_, lean_object* v_f_1236_, lean_object* v_as_1237_, size_t v_i_1238_, size_t v_stop_1239_, lean_object* v_b_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
uint8_t v___x_1248_; 
v___x_1248_ = lean_usize_dec_eq(v_i_1238_, v_stop_1239_);
if (v___x_1248_ == 0)
{
lean_object* v___x_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v___x_1249_ = lean_array_uget_borrowed(v_as_1237_, v_i_1238_);
lean_inc(v___x_1249_);
lean_inc_ref(v_f_1236_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(v_f_1236_, v___x_1249_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
size_t v___x_1252_; size_t v___x_1253_; 
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = lean_usize_add(v_i_1238_, v___x_1252_);
v_i_1238_ = v___x_1253_;
v_b_1240_ = v___y_1250_;
goto _start;
}
else
{
lean_dec_ref(v_f_1236_);
struct lean_results_1 _res = {v___y_1250_, v___y_1251_};
return _res;
}
}
else
{
uint8_t v_tag_1256_; 
lean_dec_ref(v_f_1236_);
v_tag_1256_ = 0;
struct lean_results_1 _res = {v_b_1240_, v_tag_1256_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6___boxed(lean_object* v_pu_1257_, lean_object* v_f_1258_, lean_object* v_as_1259_, lean_object* v_i_1260_, lean_object* v_stop_1261_, lean_object* v_b_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_){
_start:
{
uint8_t v_pu_boxed_1270_; size_t v_i_boxed_1271_; size_t v_stop_boxed_1272_; lean_object* v_res_1273_; 
v_pu_boxed_1270_ = lean_unbox(v_pu_1257_);
v_i_boxed_1271_ = lean_unbox_usize(v_i_1260_);
lean_dec(v_i_1260_);
v_stop_boxed_1272_ = lean_unbox_usize(v_stop_1261_);
lean_dec(v_stop_1261_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_boxed_1270_, v_f_1258_, v_as_1259_, v_i_boxed_1271_, v_stop_boxed_1272_, v_b_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v___y_1268_);
lean_dec_ref(v___y_1267_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec(v___y_1263_);
lean_dec_ref(v_as_1259_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6(uint8_t v_pu_1274_, lean_object* v_f_1275_, lean_object* v_e_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_args_1285_; 
switch(lean_obj_tag(v_e_1276_))
{
case 2:
{
lean_object* v_struct_1295_; lean_object* v___x_1296_; 
v_struct_1295_ = lean_ctor_get(v_e_1276_, 2);
lean_inc(v_struct_1295_);
lean_dec_ref_known(v_e_1276_, 3);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1296_ = lean_apply_8(v_f_1275_, v_struct_1295_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1296_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1296_);
lean_dec_ref(v___x_1296_);
return _res;
}
case 3:
{
lean_object* v_args_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v_args_1297_ = lean_ctor_get(v_e_1276_, 2);
lean_inc_ref(v_args_1297_);
lean_dec_ref_known(v_e_1276_, 3);
v___x_1298_ = lean_unsigned_to_nat(0u);
v___x_1299_ = lean_array_get_size(v_args_1297_);
v___x_1300_ = lean_box(0);
v___x_1301_ = lean_nat_dec_lt(v___x_1298_, v___x_1299_);
if (v___x_1301_ == 0)
{
uint8_t v_tag_1302_; 
lean_dec_ref(v_args_1297_);
lean_dec_ref(v_f_1275_);
v_tag_1302_ = 0;
struct lean_results_1 _res = {v___x_1300_, v_tag_1302_};
return _res;
}
else
{
size_t v___x_1303_; size_t v___x_1304_; lean_object* v___y_1305_; uint8_t v___y_1306_; 
v___x_1303_ = ((size_t)0ULL);
v___x_1304_ = lean_usize_of_nat(v___x_1299_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1274_, v_f_1275_, v_args_1297_, v___x_1303_, v___x_1304_, v___x_1300_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
lean_dec_ref(v_args_1297_);
struct lean_results_1 _res = {v___y_1305_, v___y_1306_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_1307_; lean_object* v_args_1308_; lean_object* v___x_1309_; 
v_fvarId_1307_ = lean_ctor_get(v_e_1276_, 0);
lean_inc(v_fvarId_1307_);
v_args_1308_ = lean_ctor_get(v_e_1276_, 1);
lean_inc_ref(v_args_1308_);
lean_dec_ref_known(v_e_1276_, 2);
lean_inc_ref(v_f_1275_);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1309_ = lean_apply_8(v_f_1275_, v_fvarId_1307_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
if (lean_ptr_tag(v___x_1309_) == 0)
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; uint8_t v___x_1313_; 
lean_dec_ref_known(v___x_1309_, 1);
v___x_1310_ = lean_unsigned_to_nat(0u);
v___x_1311_ = lean_array_get_size(v_args_1308_);
v___x_1312_ = lean_box(0);
v___x_1313_ = lean_nat_dec_lt(v___x_1310_, v___x_1311_);
if (v___x_1313_ == 0)
{
uint8_t v_tag_1314_; 
lean_dec_ref(v_args_1308_);
lean_dec_ref(v_f_1275_);
v_tag_1314_ = 0;
struct lean_results_1 _res = {v___x_1312_, v_tag_1314_};
return _res;
}
else
{
size_t v___x_1315_; size_t v___x_1316_; lean_object* v___y_1317_; uint8_t v___y_1318_; 
v___x_1315_ = ((size_t)0ULL);
v___x_1316_ = lean_usize_of_nat(v___x_1311_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1274_, v_f_1275_, v_args_1308_, v___x_1315_, v___x_1316_, v___x_1312_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1317_ = _res.v0;
v___y_1318_ = _res.v1;
}
lean_dec_ref(v_args_1308_);
struct lean_results_1 _res = {v___y_1317_, v___y_1318_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1308_);
lean_dec_ref(v_f_1275_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1309_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1309_);
lean_dec_ref(v___x_1309_);
return _res;
}
}
case 5:
{
lean_object* v_args_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v_args_1319_ = lean_ctor_get(v_e_1276_, 1);
lean_inc_ref(v_args_1319_);
lean_dec_ref_known(v_e_1276_, 2);
v___x_1320_ = lean_unsigned_to_nat(0u);
v___x_1321_ = lean_array_get_size(v_args_1319_);
v___x_1322_ = lean_box(0);
v___x_1323_ = lean_nat_dec_lt(v___x_1320_, v___x_1321_);
if (v___x_1323_ == 0)
{
uint8_t v_tag_1324_; 
lean_dec_ref(v_args_1319_);
lean_dec_ref(v_f_1275_);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1322_, v_tag_1324_};
return _res;
}
else
{
size_t v___x_1325_; size_t v___x_1326_; lean_object* v___y_1327_; uint8_t v___y_1328_; 
v___x_1325_ = ((size_t)0ULL);
v___x_1326_ = lean_usize_of_nat(v___x_1321_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1274_, v_f_1275_, v_args_1319_, v___x_1325_, v___x_1326_, v___x_1322_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
lean_dec_ref(v_args_1319_);
struct lean_results_1 _res = {v___y_1327_, v___y_1328_};
return _res;
}
}
case 6:
{
lean_object* v_var_1329_; lean_object* v___x_1330_; 
v_var_1329_ = lean_ctor_get(v_e_1276_, 1);
lean_inc(v_var_1329_);
lean_dec_ref_known(v_e_1276_, 2);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1330_ = lean_apply_8(v_f_1275_, v_var_1329_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1330_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1330_);
lean_dec_ref(v___x_1330_);
return _res;
}
case 7:
{
lean_object* v_var_1331_; lean_object* v___x_1332_; 
v_var_1331_ = lean_ctor_get(v_e_1276_, 1);
lean_inc(v_var_1331_);
lean_dec_ref_known(v_e_1276_, 2);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1332_ = lean_apply_8(v_f_1275_, v_var_1331_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1332_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1332_);
lean_dec_ref(v___x_1332_);
return _res;
}
case 8:
{
lean_object* v_var_1333_; lean_object* v___x_1334_; 
v_var_1333_ = lean_ctor_get(v_e_1276_, 2);
lean_inc(v_var_1333_);
lean_dec_ref_known(v_e_1276_, 3);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1334_ = lean_apply_8(v_f_1275_, v_var_1333_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1334_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1334_);
lean_dec_ref(v___x_1334_);
return _res;
}
case 9:
{
lean_object* v_args_1335_; 
v_args_1335_ = lean_ctor_get(v_e_1276_, 1);
lean_inc_ref(v_args_1335_);
lean_dec_ref_known(v_e_1276_, 2);
v_args_1285_ = v_args_1335_;
goto v___jp_1284_;
}
case 10:
{
lean_object* v_args_1336_; 
v_args_1336_ = lean_ctor_get(v_e_1276_, 1);
lean_inc_ref(v_args_1336_);
lean_dec_ref_known(v_e_1276_, 2);
v_args_1285_ = v_args_1336_;
goto v___jp_1284_;
}
case 11:
{
lean_object* v_var_1337_; lean_object* v___x_1338_; 
v_var_1337_ = lean_ctor_get(v_e_1276_, 1);
lean_inc(v_var_1337_);
lean_dec_ref_known(v_e_1276_, 2);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1338_ = lean_apply_8(v_f_1275_, v_var_1337_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1338_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1338_);
lean_dec_ref(v___x_1338_);
return _res;
}
case 12:
{
lean_object* v_var_1339_; lean_object* v_args_1340_; lean_object* v___x_1341_; 
v_var_1339_ = lean_ctor_get(v_e_1276_, 0);
lean_inc(v_var_1339_);
v_args_1340_ = lean_ctor_get(v_e_1276_, 2);
lean_inc_ref(v_args_1340_);
lean_dec_ref_known(v_e_1276_, 3);
lean_inc_ref(v_f_1275_);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1341_ = lean_apply_8(v_f_1275_, v_var_1339_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
if (lean_ptr_tag(v___x_1341_) == 0)
{
lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
lean_dec_ref_known(v___x_1341_, 1);
v___x_1342_ = lean_unsigned_to_nat(0u);
v___x_1343_ = lean_array_get_size(v_args_1340_);
v___x_1344_ = lean_box(0);
v___x_1345_ = lean_nat_dec_lt(v___x_1342_, v___x_1343_);
if (v___x_1345_ == 0)
{
uint8_t v_tag_1346_; 
lean_dec_ref(v_args_1340_);
lean_dec_ref(v_f_1275_);
v_tag_1346_ = 0;
struct lean_results_1 _res = {v___x_1344_, v_tag_1346_};
return _res;
}
else
{
size_t v___x_1347_; size_t v___x_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v___x_1347_ = ((size_t)0ULL);
v___x_1348_ = lean_usize_of_nat(v___x_1343_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1274_, v_f_1275_, v_args_1340_, v___x_1347_, v___x_1348_, v___x_1344_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
lean_dec_ref(v_args_1340_);
struct lean_results_1 _res = {v___y_1349_, v___y_1350_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1340_);
lean_dec_ref(v_f_1275_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1341_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1341_);
lean_dec_ref(v___x_1341_);
return _res;
}
}
case 13:
{
lean_object* v_fvarId_1351_; lean_object* v___x_1352_; 
v_fvarId_1351_ = lean_ctor_get(v_e_1276_, 1);
lean_inc(v_fvarId_1351_);
lean_dec_ref_known(v_e_1276_, 2);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1352_ = lean_apply_8(v_f_1275_, v_fvarId_1351_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1352_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1352_);
lean_dec_ref(v___x_1352_);
return _res;
}
case 14:
{
lean_object* v_fvarId_1353_; lean_object* v___x_1354_; 
v_fvarId_1353_ = lean_ctor_get(v_e_1276_, 0);
lean_inc(v_fvarId_1353_);
lean_dec_ref_known(v_e_1276_, 1);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1354_ = lean_apply_8(v_f_1275_, v_fvarId_1353_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1354_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1354_);
lean_dec_ref(v___x_1354_);
return _res;
}
case 15:
{
lean_object* v_fvarId_1355_; lean_object* v___x_1356_; 
v_fvarId_1355_ = lean_ctor_get(v_e_1276_, 0);
lean_inc(v_fvarId_1355_);
lean_dec_ref_known(v_e_1276_, 1);
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
lean_inc(v___y_1278_);
lean_inc(v___y_1277_);
v___x_1356_ = lean_apply_8(v_f_1275_, v_fvarId_1355_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1356_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1356_);
lean_dec_ref(v___x_1356_);
return _res;
}
default: 
{
lean_object* v___x_1357_; uint8_t v_tag_1358_; 
lean_dec(v_e_1276_);
lean_dec_ref(v_f_1275_);
v___x_1357_ = lean_box(0);
v_tag_1358_ = 0;
struct lean_results_1 _res = {v___x_1357_, v_tag_1358_};
return _res;
}
}
v___jp_1284_:
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v___x_1289_; 
v___x_1286_ = lean_unsigned_to_nat(0u);
v___x_1287_ = lean_array_get_size(v_args_1285_);
v___x_1288_ = lean_box(0);
v___x_1289_ = lean_nat_dec_lt(v___x_1286_, v___x_1287_);
if (v___x_1289_ == 0)
{
uint8_t v_tag_1290_; 
lean_dec_ref(v_args_1285_);
lean_dec_ref(v_f_1275_);
v_tag_1290_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1290_};
return _res;
}
else
{
size_t v___x_1291_; size_t v___x_1292_; lean_object* v___y_1293_; uint8_t v___y_1294_; 
v___x_1291_ = ((size_t)0ULL);
v___x_1292_ = lean_usize_of_nat(v___x_1287_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1274_, v_f_1275_, v_args_1285_, v___x_1291_, v___x_1292_, v___x_1288_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v___y_1293_ = _res.v0;
v___y_1294_ = _res.v1;
}
lean_dec_ref(v_args_1285_);
struct lean_results_1 _res = {v___y_1293_, v___y_1294_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6___boxed(lean_object* v_pu_1359_, lean_object* v_f_1360_, lean_object* v_e_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_){
_start:
{
uint8_t v_pu_boxed_1369_; lean_object* v_res_1370_; 
v_pu_boxed_1369_ = lean_unbox(v_pu_1359_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6(v_pu_boxed_1369_, v_f_1360_, v_e_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_);
v_res_1370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1370_, 0, _res.v0);
}
lean_dec(v___y_1367_);
lean_dec_ref(v___y_1366_);
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec(v___y_1362_);
return v_res_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4(uint8_t v_pu_1371_, lean_object* v_f_1372_, lean_object* v_decl_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_){
_start:
{
lean_object* v_type_1381_; lean_object* v_value_1382_; lean_object* v___y_1383_; uint8_t v___y_1384_; 
v_type_1381_ = lean_ctor_get(v_decl_1373_, 2);
lean_inc_ref(v_type_1381_);
v_value_1382_ = lean_ctor_get(v_decl_1373_, 3);
lean_inc(v_value_1382_);
lean_dec_ref(v_decl_1373_);
lean_inc_ref(v_f_1372_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1372_, v_type_1381_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
if (v___y_1384_ == 0)
{
lean_dec(v___y_1383_);
return l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4_spec__6(v_pu_1371_, v_f_1372_, v_value_1382_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_, v___y_1378_, v___y_1379_);
}
else
{
lean_dec(v_value_1382_);
lean_dec_ref(v_f_1372_);
struct lean_results_1 _res = {v___y_1383_, v___y_1384_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4___boxed(lean_object* v_pu_1387_, lean_object* v_f_1388_, lean_object* v_decl_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_){
_start:
{
uint8_t v_pu_boxed_1397_; lean_object* v_res_1398_; 
v_pu_boxed_1397_ = lean_unbox(v_pu_1387_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4(v_pu_boxed_1397_, v_f_1388_, v_decl_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_);
v_res_1398_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1398_, 0, _res.v0);
}
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
lean_dec(v___y_1391_);
lean_dec(v___y_1390_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0___boxed(lean_object* v_pu_1399_, lean_object* v_f_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
uint8_t v_pu_boxed_1409_; lean_object* v_res_1410_; 
v_pu_boxed_1409_ = lean_unbox(v_pu_1399_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0(v_pu_boxed_1409_, v_f_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
lean_dec(v___y_1403_);
lean_dec(v___y_1402_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7(uint8_t v_pu_1411_, lean_object* v_f_1412_, lean_object* v_as_1413_, size_t v_i_1414_, size_t v_stop_1415_, lean_object* v_b_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
uint8_t v___x_1424_; 
v___x_1424_ = lean_usize_dec_eq(v_i_1414_, v_stop_1415_);
if (v___x_1424_ == 0)
{
lean_object* v___x_1425_; lean_object* v___f_1426_; lean_object* v___x_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; 
v___x_1425_ = lean_box(v_pu_1411_);
lean_inc_ref(v_f_1412_);
v___f_1426_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0___boxed), 10, 2);
lean_closure_set(v___f_1426_, 0, v___x_1425_);
lean_closure_set(v___f_1426_, 1, v_f_1412_);
v___x_1427_ = lean_array_uget_borrowed(v_as_1413_, v_i_1414_);
lean_inc(v___x_1427_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg(v___x_1427_, v___f_1426_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
size_t v___x_1430_; size_t v___x_1431_; 
v___x_1430_ = ((size_t)1ULL);
v___x_1431_ = lean_usize_add(v_i_1414_, v___x_1430_);
v_i_1414_ = v___x_1431_;
v_b_1416_ = v___y_1428_;
goto _start;
}
else
{
lean_dec_ref(v_f_1412_);
struct lean_results_1 _res = {v___y_1428_, v___y_1429_};
return _res;
}
}
else
{
uint8_t v_tag_1434_; 
lean_dec_ref(v_f_1412_);
v_tag_1434_ = 0;
struct lean_results_1 _res = {v_b_1416_, v_tag_1434_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(uint8_t v_pu_1435_, lean_object* v_f_1436_, lean_object* v_c_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_){
_start:
{
switch(lean_ptr_tag(v_c_1437_))
{
case 0:
{
lean_object* v_decl_1445_; lean_object* v_k_1446_; lean_object* v___y_1447_; uint8_t v___y_1448_; 
v_decl_1445_ = lean_ctor_get(v_c_1437_, 0);
lean_inc_ref(v_decl_1445_);
v_k_1446_ = lean_ctor_get(v_c_1437_, 1);
lean_inc_ref(v_k_1446_);
lean_dec_ref_known(v_c_1437_, 2);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__4(v_pu_1435_, v_f_1436_, v_decl_1445_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1447_ = _res.v0;
v___y_1448_ = _res.v1;
}
if (v___y_1448_ == 0)
{
lean_dec(v___y_1447_);
v_c_1437_ = v_k_1446_;
goto _start;
}
else
{
lean_dec_ref(v_k_1446_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1447_, v___y_1448_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_1451_; lean_object* v_args_1452_; lean_object* v___x_1453_; 
v_fvarId_1451_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1451_);
v_args_1452_ = lean_ctor_get(v_c_1437_, 1);
lean_inc_ref(v_args_1452_);
lean_dec_ref_known(v_c_1437_, 2);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1453_ = lean_apply_8(v_f_1436_, v_fvarId_1451_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1453_) == 0)
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; uint8_t v___x_1457_; 
lean_dec_ref_known(v___x_1453_, 1);
v___x_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = lean_array_get_size(v_args_1452_);
v___x_1456_ = lean_box(0);
v___x_1457_ = lean_nat_dec_lt(v___x_1454_, v___x_1455_);
if (v___x_1457_ == 0)
{
uint8_t v_tag_1458_; 
lean_dec_ref(v_args_1452_);
lean_dec_ref(v_f_1436_);
v_tag_1458_ = 0;
struct lean_results_1 _res = {v___x_1456_, v_tag_1458_};
return _res;
}
else
{
size_t v___x_1459_; size_t v___x_1460_; lean_object* v___y_1461_; uint8_t v___y_1462_; 
v___x_1459_ = ((size_t)0ULL);
v___x_1460_ = lean_usize_of_nat(v___x_1455_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1435_, v_f_1436_, v_args_1452_, v___x_1459_, v___x_1460_, v___x_1456_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
lean_dec_ref(v_args_1452_);
struct lean_results_1 _res = {v___y_1461_, v___y_1462_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1452_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1453_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1453_);
lean_dec_ref(v___x_1453_);
return _res;
}
}
case 4:
{
lean_object* v_cases_1463_; lean_object* v_resultType_1464_; lean_object* v_discr_1465_; lean_object* v_alts_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v_cases_1463_ = lean_ctor_get(v_c_1437_, 0);
lean_inc_ref(v_cases_1463_);
lean_dec_ref_known(v_c_1437_, 1);
v_resultType_1464_ = lean_ctor_get(v_cases_1463_, 1);
lean_inc_ref(v_resultType_1464_);
v_discr_1465_ = lean_ctor_get(v_cases_1463_, 2);
lean_inc(v_discr_1465_);
v_alts_1466_ = lean_ctor_get(v_cases_1463_, 3);
lean_inc_ref(v_alts_1466_);
lean_dec_ref(v_cases_1463_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1436_, v_resultType_1464_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
lean_object* v___x_1469_; 
lean_dec(v___y_1467_);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1469_ = lean_apply_8(v_f_1436_, v_discr_1465_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1469_) == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; uint8_t v___x_1473_; 
lean_dec_ref_known(v___x_1469_, 1);
v___x_1470_ = lean_unsigned_to_nat(0u);
v___x_1471_ = lean_array_get_size(v_alts_1466_);
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_nat_dec_lt(v___x_1470_, v___x_1471_);
if (v___x_1473_ == 0)
{
uint8_t v_tag_1474_; 
lean_dec_ref(v_alts_1466_);
lean_dec_ref(v_f_1436_);
v_tag_1474_ = 0;
struct lean_results_1 _res = {v___x_1472_, v_tag_1474_};
return _res;
}
else
{
size_t v___x_1475_; size_t v___x_1476_; lean_object* v___y_1477_; uint8_t v___y_1478_; 
v___x_1475_ = ((size_t)0ULL);
v___x_1476_ = lean_usize_of_nat(v___x_1471_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7(v_pu_1435_, v_f_1436_, v_alts_1466_, v___x_1475_, v___x_1476_, v___x_1472_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
lean_dec_ref(v_alts_1466_);
struct lean_results_1 _res = {v___y_1477_, v___y_1478_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_1466_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1469_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1469_);
lean_dec_ref(v___x_1469_);
return _res;
}
}
else
{
lean_dec_ref(v_alts_1466_);
lean_dec(v_discr_1465_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1467_, v___y_1468_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_1479_; lean_object* v___x_1480_; 
v_fvarId_1479_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1479_);
lean_dec_ref_known(v_c_1437_, 1);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1480_ = lean_apply_8(v_f_1436_, v_fvarId_1479_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1480_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1480_);
lean_dec_ref(v___x_1480_);
return _res;
}
case 6:
{
lean_object* v_type_1481_; 
v_type_1481_ = lean_ctor_get(v_c_1437_, 0);
lean_inc_ref(v_type_1481_);
lean_dec_ref_known(v_c_1437_, 1);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1436_, v_type_1481_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
}
case 7:
{
lean_object* v_fvarId_1484_; lean_object* v_y_1485_; lean_object* v_k_1486_; lean_object* v___x_1487_; 
v_fvarId_1484_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1484_);
v_y_1485_ = lean_ctor_get(v_c_1437_, 2);
lean_inc(v_y_1485_);
v_k_1486_ = lean_ctor_get(v_c_1437_, 3);
lean_inc_ref(v_k_1486_);
lean_dec_ref_known(v_c_1437_, 4);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1487_ = lean_apply_8(v_f_1436_, v_fvarId_1484_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1487_) == 0)
{
lean_object* v___y_1488_; uint8_t v___y_1489_; 
lean_dec_ref_known(v___x_1487_, 1);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(v_f_1436_, v_y_1485_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1488_ = _res.v0;
v___y_1489_ = _res.v1;
}
if (v___y_1489_ == 0)
{
lean_dec(v___y_1488_);
v_c_1437_ = v_k_1486_;
goto _start;
}
else
{
lean_dec_ref(v_k_1486_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1488_, v___y_1489_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1486_);
lean_dec(v_y_1485_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1487_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1487_);
lean_dec_ref(v___x_1487_);
return _res;
}
}
case 8:
{
lean_object* v_fvarId_1492_; lean_object* v_y_1493_; lean_object* v_k_1494_; lean_object* v___x_1495_; 
v_fvarId_1492_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1492_);
v_y_1493_ = lean_ctor_get(v_c_1437_, 2);
lean_inc(v_y_1493_);
v_k_1494_ = lean_ctor_get(v_c_1437_, 3);
lean_inc_ref(v_k_1494_);
lean_dec_ref_known(v_c_1437_, 4);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1495_ = lean_apply_8(v_f_1436_, v_fvarId_1492_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_object* v___x_1496_; 
lean_dec_ref_known(v___x_1495_, 1);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1496_ = lean_apply_8(v_f_1436_, v_y_1493_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1496_) == 0)
{
lean_dec_ref_known(v___x_1496_, 1);
v_c_1437_ = v_k_1494_;
goto _start;
}
else
{
lean_dec_ref(v_k_1494_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1496_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1496_);
lean_dec_ref(v___x_1496_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1494_);
lean_dec(v_y_1493_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1495_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1495_);
lean_dec_ref(v___x_1495_);
return _res;
}
}
case 9:
{
lean_object* v_fvarId_1499_; lean_object* v_y_1500_; lean_object* v_ty_1501_; lean_object* v_k_1502_; lean_object* v___x_1503_; 
v_fvarId_1499_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1499_);
v_y_1500_ = lean_ctor_get(v_c_1437_, 3);
lean_inc(v_y_1500_);
v_ty_1501_ = lean_ctor_get(v_c_1437_, 4);
lean_inc_ref(v_ty_1501_);
v_k_1502_ = lean_ctor_get(v_c_1437_, 5);
lean_inc_ref(v_k_1502_);
lean_dec_ref_known(v_c_1437_, 6);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1503_ = lean_apply_8(v_f_1436_, v_fvarId_1499_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1503_) == 0)
{
lean_object* v___x_1504_; 
lean_dec_ref_known(v___x_1503_, 1);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1504_ = lean_apply_8(v_f_1436_, v_y_1500_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1504_) == 0)
{
lean_object* v___y_1505_; uint8_t v___y_1506_; 
lean_dec_ref_known(v___x_1504_, 1);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1436_, v_ty_1501_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
if (v___y_1506_ == 0)
{
lean_dec(v___y_1505_);
v_c_1437_ = v_k_1502_;
goto _start;
}
else
{
lean_dec_ref(v_k_1502_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1505_, v___y_1506_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1502_);
lean_dec_ref(v_ty_1501_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1504_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1504_);
lean_dec_ref(v___x_1504_);
return _res;
}
}
else
{
lean_dec_ref(v_k_1502_);
lean_dec_ref(v_ty_1501_);
lean_dec(v_y_1500_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1503_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1503_);
lean_dec_ref(v___x_1503_);
return _res;
}
}
case 10:
{
lean_object* v_fvarId_1509_; lean_object* v_k_1510_; lean_object* v___x_1511_; 
v_fvarId_1509_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1509_);
v_k_1510_ = lean_ctor_get(v_c_1437_, 2);
lean_inc_ref(v_k_1510_);
lean_dec_ref_known(v_c_1437_, 3);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1511_ = lean_apply_8(v_f_1436_, v_fvarId_1509_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1511_) == 0)
{
lean_dec_ref_known(v___x_1511_, 1);
v_c_1437_ = v_k_1510_;
goto _start;
}
else
{
lean_dec_ref(v_k_1510_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1511_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1511_);
lean_dec_ref(v___x_1511_);
return _res;
}
}
case 11:
{
lean_object* v_fvarId_1514_; lean_object* v_k_1515_; lean_object* v___x_1516_; 
v_fvarId_1514_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1514_);
v_k_1515_ = lean_ctor_get(v_c_1437_, 2);
lean_inc_ref(v_k_1515_);
lean_dec_ref_known(v_c_1437_, 3);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1516_ = lean_apply_8(v_f_1436_, v_fvarId_1514_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_dec_ref_known(v___x_1516_, 1);
v_c_1437_ = v_k_1515_;
goto _start;
}
else
{
lean_dec_ref(v_k_1515_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1516_);
lean_dec_ref(v___x_1516_);
return _res;
}
}
case 12:
{
lean_object* v_fvarId_1519_; lean_object* v_k_1520_; lean_object* v___x_1521_; 
v_fvarId_1519_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1519_);
v_k_1520_ = lean_ctor_get(v_c_1437_, 3);
lean_inc_ref(v_k_1520_);
lean_dec_ref_known(v_c_1437_, 4);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1521_ = lean_apply_8(v_f_1436_, v_fvarId_1519_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1521_) == 0)
{
lean_dec_ref_known(v___x_1521_, 1);
v_c_1437_ = v_k_1520_;
goto _start;
}
else
{
lean_dec_ref(v_k_1520_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1521_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1521_);
lean_dec_ref(v___x_1521_);
return _res;
}
}
case 13:
{
lean_object* v_fvarId_1524_; lean_object* v_k_1525_; lean_object* v___x_1526_; 
v_fvarId_1524_ = lean_ctor_get(v_c_1437_, 0);
lean_inc(v_fvarId_1524_);
v_k_1525_ = lean_ctor_get(v_c_1437_, 1);
lean_inc_ref(v_k_1525_);
lean_dec_ref_known(v_c_1437_, 2);
lean_inc_ref(v_f_1436_);
lean_inc(v___y_1443_);
lean_inc_ref(v___y_1442_);
lean_inc(v___y_1441_);
lean_inc_ref(v___y_1440_);
lean_inc(v___y_1439_);
lean_inc(v___y_1438_);
v___x_1526_ = lean_apply_8(v_f_1436_, v_fvarId_1524_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, lean_box(0));
if (lean_ptr_tag(v___x_1526_) == 0)
{
lean_dec_ref_known(v___x_1526_, 1);
v_c_1437_ = v_k_1525_;
goto _start;
}
else
{
lean_dec_ref(v_k_1525_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1526_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1526_);
lean_dec_ref(v___x_1526_);
return _res;
}
}
case 14:
{
lean_object* v_args_1529_; lean_object* v_k_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; uint8_t v___x_1533_; 
v_args_1529_ = lean_ctor_get(v_c_1437_, 2);
lean_inc_ref(v_args_1529_);
v_k_1530_ = lean_ctor_get(v_c_1437_, 3);
lean_inc_ref(v_k_1530_);
lean_dec_ref_known(v_c_1437_, 4);
v___x_1531_ = lean_unsigned_to_nat(0u);
v___x_1532_ = lean_array_get_size(v_args_1529_);
v___x_1533_ = lean_nat_dec_lt(v___x_1531_, v___x_1532_);
if (v___x_1533_ == 0)
{
lean_dec_ref(v_args_1529_);
v_c_1437_ = v_k_1530_;
goto _start;
}
else
{
lean_object* v___x_1536_; size_t v___x_1537_; size_t v___x_1538_; lean_object* v___y_1539_; uint8_t v___y_1540_; 
v___x_1536_ = lean_box(0);
v___x_1537_ = ((size_t)0ULL);
v___x_1538_ = lean_usize_of_nat(v___x_1532_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1435_, v_f_1436_, v_args_1529_, v___x_1537_, v___x_1538_, v___x_1536_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
lean_dec_ref(v_args_1529_);
if (v___y_1540_ == 0)
{
lean_dec(v___y_1539_);
v_c_1437_ = v_k_1530_;
goto _start;
}
else
{
lean_dec_ref(v_k_1530_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1539_, v___y_1540_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; uint8_t v___x_1547_; 
v_args_1543_ = lean_ctor_get(v_c_1437_, 0);
lean_inc_ref(v_args_1543_);
lean_dec_ref_known(v_c_1437_, 1);
v___x_1544_ = lean_unsigned_to_nat(0u);
v___x_1545_ = lean_array_get_size(v_args_1543_);
v___x_1546_ = lean_box(0);
v___x_1547_ = lean_nat_dec_lt(v___x_1544_, v___x_1545_);
if (v___x_1547_ == 0)
{
uint8_t v_tag_1548_; 
lean_dec_ref(v_args_1543_);
lean_dec_ref(v_f_1436_);
v_tag_1548_ = 0;
struct lean_results_1 _res = {v___x_1546_, v_tag_1548_};
return _res;
}
else
{
size_t v___x_1549_; size_t v___x_1550_; lean_object* v___y_1551_; uint8_t v___y_1552_; 
v___x_1549_ = ((size_t)0ULL);
v___x_1550_ = lean_usize_of_nat(v___x_1545_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__6(v_pu_1435_, v_f_1436_, v_args_1543_, v___x_1549_, v___x_1550_, v___x_1546_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
lean_dec_ref(v_args_1543_);
struct lean_results_1 _res = {v___y_1551_, v___y_1552_};
return _res;
}
}
default: 
{
lean_object* v_decl_1553_; lean_object* v_k_1554_; lean_object* v_params_1555_; lean_object* v_type_1556_; lean_object* v_value_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; uint8_t v___x_1560_; 
v_decl_1553_ = lean_ctor_get(v_c_1437_, 0);
lean_inc_ref(v_decl_1553_);
v_k_1554_ = lean_ctor_get(v_c_1437_, 1);
lean_inc_ref(v_k_1554_);
lean_dec_ref(v_c_1437_);
v_params_1555_ = lean_ctor_get(v_decl_1553_, 2);
lean_inc_ref(v_params_1555_);
v_type_1556_ = lean_ctor_get(v_decl_1553_, 3);
lean_inc_ref(v_type_1556_);
v_value_1557_ = lean_ctor_get(v_decl_1553_, 4);
lean_inc_ref(v_value_1557_);
lean_dec_ref(v_decl_1553_);
v___x_1558_ = lean_unsigned_to_nat(0u);
v___x_1559_ = lean_array_get_size(v_params_1555_);
v___x_1560_ = lean_nat_dec_lt(v___x_1558_, v___x_1559_);
if (v___x_1560_ == 0)
{
lean_object* v___y_1561_; uint8_t v___y_1562_; 
lean_dec_ref(v_params_1555_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1436_, v_type_1556_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1561_ = _res.v0;
v___y_1562_ = _res.v1;
}
if (v___y_1562_ == 0)
{
lean_object* v___y_1563_; uint8_t v___y_1564_; 
lean_dec(v___y_1561_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v_pu_1435_, v_f_1436_, v_value_1557_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1563_ = _res.v0;
v___y_1564_ = _res.v1;
}
if (v___y_1564_ == 0)
{
lean_dec(v___y_1563_);
v_c_1437_ = v_k_1554_;
goto _start;
}
else
{
lean_dec_ref(v_k_1554_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1563_, v___y_1564_};
return _res;
}
}
else
{
lean_dec_ref(v_value_1557_);
lean_dec_ref(v_k_1554_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1561_, v___y_1562_};
return _res;
}
}
else
{
lean_object* v___x_1567_; size_t v___x_1568_; size_t v___x_1569_; lean_object* v___y_1570_; uint8_t v___y_1571_; 
v___x_1567_ = lean_box(0);
v___x_1568_ = ((size_t)0ULL);
v___x_1569_ = lean_usize_of_nat(v___x_1559_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__5(v_pu_1435_, v_f_1436_, v_params_1555_, v___x_1568_, v___x_1569_, v___x_1567_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
lean_dec_ref(v_params_1555_);
if (v___y_1571_ == 0)
{
lean_object* v___y_1572_; uint8_t v___y_1573_; 
lean_dec(v___y_1570_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0(v_f_1436_, v_type_1556_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1572_ = _res.v0;
v___y_1573_ = _res.v1;
}
if (v___y_1573_ == 0)
{
lean_object* v___y_1574_; uint8_t v___y_1575_; 
lean_dec(v___y_1572_);
lean_inc_ref(v_f_1436_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v_pu_1435_, v_f_1436_, v_value_1557_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
if (v___y_1575_ == 0)
{
lean_dec(v___y_1574_);
v_c_1437_ = v_k_1554_;
goto _start;
}
else
{
lean_dec_ref(v_k_1554_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1574_, v___y_1575_};
return _res;
}
}
else
{
lean_dec_ref(v_value_1557_);
lean_dec_ref(v_k_1554_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1572_, v___y_1573_};
return _res;
}
}
else
{
lean_dec_ref(v_value_1557_);
lean_dec_ref(v_type_1556_);
lean_dec_ref(v_k_1554_);
lean_dec_ref(v_f_1436_);
struct lean_results_1 _res = {v___y_1570_, v___y_1571_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___lam__0(uint8_t v_pu_1578_, lean_object* v_f_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v_pu_1578_, v_f_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7___boxed(lean_object* v_pu_1590_, lean_object* v_f_1591_, lean_object* v_as_1592_, lean_object* v_i_1593_, lean_object* v_stop_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
uint8_t v_pu_boxed_1603_; size_t v_i_boxed_1604_; size_t v_stop_boxed_1605_; lean_object* v_res_1606_; 
v_pu_boxed_1603_ = lean_unbox(v_pu_1590_);
v_i_boxed_1604_ = lean_unbox_usize(v_i_1593_);
lean_dec(v_i_1593_);
v_stop_boxed_1605_ = lean_unbox_usize(v_stop_1594_);
lean_dec(v_stop_1594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__7(v_pu_boxed_1603_, v_f_1591_, v_as_1592_, v_i_boxed_1604_, v_stop_boxed_1605_, v_b_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
v_res_1606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1606_, 0, _res.v0);
}
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec(v___y_1596_);
lean_dec_ref(v_as_1592_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1___boxed(lean_object* v_pu_1607_, lean_object* v_f_1608_, lean_object* v_c_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_){
_start:
{
uint8_t v_pu_boxed_1617_; lean_object* v_res_1618_; 
v_pu_boxed_1617_ = lean_unbox(v_pu_1607_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v_pu_boxed_1617_, v_f_1608_, v_c_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_);
v_res_1618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1618_, 0, _res.v0);
}
lean_dec(v___y_1615_);
lean_dec_ref(v___y_1614_);
lean_dec(v___y_1613_);
lean_dec_ref(v___y_1612_);
lean_dec(v___y_1611_);
lean_dec(v___y_1610_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2(lean_object* v___x_1619_, lean_object* v_as_1620_, size_t v_i_1621_, size_t v_stop_1622_, lean_object* v_b_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_){
_start:
{
uint8_t v___x_1631_; 
v___x_1631_ = lean_usize_dec_eq(v_i_1621_, v_stop_1622_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___y_1634_; uint8_t v___y_1635_; 
lean_inc(v___x_1619_);
v___x_1632_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___boxed), 9, 1);
lean_closure_set(v___x_1632_, 0, v___x_1619_);
v___x_1633_ = lean_array_uget_borrowed(v_as_1620_, v_i_1621_);
lean_inc(v___x_1633_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(v___x_1632_, v___x_1633_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
if (v___y_1635_ == 0)
{
size_t v___x_1636_; size_t v___x_1637_; 
v___x_1636_ = ((size_t)1ULL);
v___x_1637_ = lean_usize_add(v_i_1621_, v___x_1636_);
v_i_1621_ = v___x_1637_;
v_b_1623_ = v___y_1634_;
goto _start;
}
else
{
lean_dec(v___x_1619_);
struct lean_results_1 _res = {v___y_1634_, v___y_1635_};
return _res;
}
}
else
{
uint8_t v_tag_1640_; 
lean_dec(v___x_1619_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v_b_1623_, v_tag_1640_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2___boxed(lean_object* v___x_1641_, lean_object* v_as_1642_, lean_object* v_i_1643_, lean_object* v_stop_1644_, lean_object* v_b_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_){
_start:
{
size_t v_i_boxed_1653_; size_t v_stop_boxed_1654_; lean_object* v_res_1655_; 
v_i_boxed_1653_ = lean_unbox_usize(v_i_1643_);
lean_dec(v_i_1643_);
v_stop_boxed_1654_ = lean_unbox_usize(v_stop_1644_);
lean_dec(v_stop_1644_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2(v___x_1641_, v_as_1642_, v_i_boxed_1653_, v_stop_boxed_1654_, v_b_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_);
v_res_1655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1655_, 0, _res.v0);
}
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec(v___y_1649_);
lean_dec_ref(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v_as_1642_);
return v_res_1655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt(lean_object* v_alt_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_){
_start:
{
uint8_t v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1664_ = 0;
v___x_1665_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(v_alt_1656_);
lean_inc(v___x_1665_);
v___x_1666_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar___boxed), 9, 1);
lean_closure_set(v___x_1666_, 0, v___x_1665_);
switch(lean_ptr_tag(v_alt_1656_))
{
case 0:
{
lean_object* v_params_1667_; lean_object* v_code_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
v_params_1667_ = lean_ctor_get(v_alt_1656_, 1);
lean_inc_ref(v_params_1667_);
v_code_1668_ = lean_ctor_get(v_alt_1656_, 2);
lean_inc_ref(v_code_1668_);
lean_dec_ref_known(v_alt_1656_, 3);
v___x_1669_ = lean_unsigned_to_nat(0u);
v___x_1670_ = lean_array_get_size(v_params_1667_);
v___x_1671_ = lean_nat_dec_lt(v___x_1669_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_dec_ref(v_params_1667_);
lean_dec(v___x_1665_);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v___x_1664_, v___x_1666_, v_code_1668_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
}
else
{
lean_object* v___x_1674_; size_t v___x_1675_; size_t v___x_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; 
v___x_1674_ = lean_box(0);
v___x_1675_ = ((size_t)0ULL);
v___x_1676_ = lean_usize_of_nat(v___x_1670_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__2(v___x_1665_, v_params_1667_, v___x_1675_, v___x_1676_, v___x_1674_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
v___y_1677_ = _res.v0;
v___y_1678_ = _res.v1;
}
lean_dec_ref(v_params_1667_);
if (v___y_1678_ == 0)
{
lean_dec(v___y_1677_);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v___x_1664_, v___x_1666_, v_code_1668_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
}
else
{
lean_dec_ref(v_code_1668_);
lean_dec_ref(v___x_1666_);
struct lean_results_1 _res = {v___y_1677_, v___y_1678_};
return _res;
}
}
}
case 1:
{
lean_object* v_code_1681_; 
lean_dec(v___x_1665_);
v_code_1681_ = lean_ctor_get(v_alt_1656_, 1);
lean_inc_ref(v_code_1681_);
lean_dec_ref_known(v_alt_1656_, 2);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v___x_1664_, v___x_1666_, v_code_1681_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
}
case 2:
{
lean_object* v_code_1684_; 
lean_dec(v___x_1665_);
v_code_1684_ = lean_ctor_get(v_alt_1656_, 0);
lean_inc_ref(v_code_1684_);
lean_dec_ref_known(v_alt_1656_, 1);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1(v___x_1664_, v___x_1666_, v_code_1684_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt___boxed(lean_object* v_alt_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt(v_alt_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_, v_a_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v_a_1693_);
lean_dec_ref(v_a_1692_);
lean_dec(v_a_1691_);
lean_dec_ref(v_a_1690_);
lean_dec(v_a_1689_);
lean_dec(v_a_1688_);
return v_res_1695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0(uint8_t v_pu_1696_, lean_object* v_f_1697_, lean_object* v_param_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
return l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___redArg(v_f_1697_, v_param_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0___boxed(lean_object* v_pu_1708_, lean_object* v_f_1709_, lean_object* v_param_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
uint8_t v_pu_boxed_1718_; lean_object* v_res_1719_; 
v_pu_boxed_1718_ = lean_unbox(v_pu_1708_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0(v_pu_boxed_1718_, v_f_1709_, v_param_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v_res_1719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1719_, 0, _res.v0);
}
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec(v___y_1711_);
return v_res_1719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3(uint8_t v_pu_1720_, lean_object* v_alt_1721_, lean_object* v_f_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___redArg(v_alt_1721_, v_f_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3___boxed(lean_object* v_pu_1732_, lean_object* v_alt_1733_, lean_object* v_f_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
uint8_t v_pu_boxed_1742_; lean_object* v_res_1743_; 
v_pu_boxed_1742_ = lean_unbox(v_pu_1732_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__3(v_pu_boxed_1742_, v_alt_1733_, v_f_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_);
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
lean_dec(v___y_1740_);
lean_dec_ref(v___y_1739_);
lean_dec(v___y_1738_);
lean_dec_ref(v___y_1737_);
lean_dec(v___y_1736_);
lean_dec(v___y_1735_);
return v_res_1743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2(uint8_t v_pu_1744_, lean_object* v_f_1745_, lean_object* v_arg_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
return l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___redArg(v_f_1745_, v_arg_1746_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2___boxed(lean_object* v_pu_1756_, lean_object* v_f_1757_, lean_object* v_arg_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_){
_start:
{
uint8_t v_pu_boxed_1766_; lean_object* v_res_1767_; 
v_pu_boxed_1766_ = lean_unbox(v_pu_1756_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__1_spec__2(v_pu_boxed_1766_, v_f_1757_, v_arg_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_);
v_res_1767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1767_, 0, _res.v0);
}
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec(v___y_1759_);
return v_res_1767_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0(lean_object* v_as_1768_, size_t v_i_1769_, size_t v_stop_1770_, lean_object* v_b_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
uint8_t v___x_1779_; 
v___x_1779_ = lean_usize_dec_eq(v_i_1769_, v_stop_1770_);
if (v___x_1779_ == 0)
{
lean_object* v___x_1780_; lean_object* v___y_1781_; uint8_t v___y_1782_; 
v___x_1780_ = lean_array_uget_borrowed(v_as_1768_, v_i_1769_);
lean_inc(v___x_1780_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt(v___x_1780_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
size_t v___x_1783_; size_t v___x_1784_; 
v___x_1783_ = ((size_t)1ULL);
v___x_1784_ = lean_usize_add(v_i_1769_, v___x_1783_);
v_i_1769_ = v___x_1784_;
v_b_1771_ = v___y_1781_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1781_, v___y_1782_};
return _res;
}
}
else
{
uint8_t v_tag_1787_; 
v_tag_1787_ = 0;
struct lean_results_1 _res = {v_b_1771_, v_tag_1787_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0___boxed(lean_object* v_as_1788_, lean_object* v_i_1789_, lean_object* v_stop_1790_, lean_object* v_b_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_){
_start:
{
size_t v_i_boxed_1799_; size_t v_stop_boxed_1800_; lean_object* v_res_1801_; 
v_i_boxed_1799_ = lean_unbox_usize(v_i_1789_);
lean_dec(v_i_1789_);
v_stop_boxed_1800_ = lean_unbox_usize(v_stop_1790_);
lean_dec(v_stop_1790_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0(v_as_1788_, v_i_boxed_1799_, v_stop_boxed_1800_, v_b_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
v_res_1801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1801_, 0, _res.v0);
}
lean_dec(v___y_1797_);
lean_dec_ref(v___y_1796_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v_as_1788_);
return v_res_1801_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases(lean_object* v_cs_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_){
_start:
{
lean_object* v_alts_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; uint8_t v___x_1814_; 
v_alts_1810_ = lean_ctor_get(v_cs_1802_, 3);
v___x_1811_ = lean_unsigned_to_nat(0u);
v___x_1812_ = lean_array_get_size(v_alts_1810_);
v___x_1813_ = lean_box(0);
v___x_1814_ = lean_nat_dec_lt(v___x_1811_, v___x_1812_);
if (v___x_1814_ == 0)
{
uint8_t v_tag_1815_; 
v_tag_1815_ = 0;
struct lean_results_1 _res = {v___x_1813_, v_tag_1815_};
return _res;
}
else
{
size_t v___x_1816_; size_t v___x_1817_; 
v___x_1816_ = ((size_t)0ULL);
v___x_1817_ = lean_usize_of_nat(v___x_1812_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases_spec__0(v_alts_1810_, v___x_1816_, v___x_1817_, v___x_1813_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases___boxed(lean_object* v_cs_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_){
_start:
{
lean_object* v_res_1828_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases(v_cs_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_, v_a_1826_);
v_res_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1828_, 0, _res.v0);
}
lean_dec(v_a_1826_);
lean_dec_ref(v_a_1825_);
lean_dec(v_a_1824_);
lean_dec_ref(v_a_1823_);
lean_dec(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_cs_1820_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__0(lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
if (!lean_is_scalar(v_a_1829_))
{
lean_object* v_head_1832_; lean_object* v_tail_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1844_; 
v_head_1832_ = lean_ctor_get(v_a_1829_, 0);
v_tail_1833_ = lean_ctor_get(v_a_1829_, 1);
v_isSharedCheck_1844_ = !lean_is_exclusive(v_a_1829_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1835_ = v_a_1829_;
v_isShared_1836_ = v_isSharedCheck_1844_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_tail_1833_);
lean_inc(v_head_1832_);
lean_dec(v_a_1829_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1844_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1841_; 
v___x_1837_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_head_1832_);
lean_dec(v_head_1832_);
v___x_1838_ = lean_box(2);
v___x_1839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1837_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 1, v_a_1830_);
lean_ctor_set(v___x_1835_, 0, v___x_1839_);
v___x_1841_ = v___x_1835_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v___x_1839_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_a_1830_);
v___x_1841_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
v_a_1829_ = v_tail_1833_;
v_a_1830_ = v___x_1841_;
goto _start;
}
}
}
else
{
lean_object* v___x_1831_; 
v___x_1831_ = l_List_reverse___redArg(v_a_1830_);
return v___x_1831_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(lean_object* v_as_x27_1845_, lean_object* v_b_1846_){
_start:
{
if (!lean_is_scalar(v_as_x27_1845_))
{
lean_object* v_head_1847_; lean_object* v_tail_1848_; lean_object* v_fst_1849_; lean_object* v_snd_1850_; lean_object* v_r_1851_; 
v_head_1847_ = lean_ctor_get(v_as_x27_1845_, 0);
v_tail_1848_ = lean_ctor_get(v_as_x27_1845_, 1);
v_fst_1849_ = lean_ctor_get(v_head_1847_, 0);
v_snd_1850_ = lean_ctor_get(v_head_1847_, 1);
lean_inc(v_snd_1850_);
lean_inc(v_fst_1849_);
v_r_1851_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_b_1846_, v_fst_1849_, v_snd_1850_);
v_as_x27_1845_ = v_tail_1848_;
v_b_1846_ = v_r_1851_;
goto _start;
}
else
{
return v_b_1846_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg___boxed(lean_object* v_as_x27_1853_, lean_object* v_b_1854_){
_start:
{
lean_object* v_res_1855_; 
v_res_1855_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(v_as_x27_1853_, v_b_1854_);
lean_dec(v_as_x27_1853_);
return v_res_1855_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1(lean_object* v_m_1856_, lean_object* v_l_1857_){
_start:
{
lean_object* v___x_1858_; 
v___x_1858_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(v_l_1857_, v_m_1856_);
return v___x_1858_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1___boxed(lean_object* v_m_1859_, lean_object* v_l_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l_Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1(v_m_1859_, v_l_1860_);
lean_dec(v_l_1860_);
return v_res_1861_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg(lean_object* v_x_1862_, lean_object* v_x_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_){
_start:
{
if (!lean_is_scalar(v_x_1863_))
{
lean_object* v_head_1870_; lean_object* v_tail_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1922_; 
v_head_1870_ = lean_ctor_get(v_x_1863_, 0);
v_tail_1871_ = lean_ctor_get(v_x_1863_, 1);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_x_1863_);
if (v_isSharedCheck_1922_ == 0)
{
v___x_1873_ = v_x_1863_;
v_isShared_1874_ = v_isSharedCheck_1922_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_tail_1871_);
lean_inc(v_head_1870_);
lean_dec(v_x_1863_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1922_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v_fst_1875_; lean_object* v_snd_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1921_; 
v_fst_1875_ = lean_ctor_get(v_x_1862_, 0);
v_snd_1876_ = lean_ctor_get(v_x_1862_, 1);
v_isSharedCheck_1921_ = !lean_is_exclusive(v_x_1862_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1878_ = v_x_1862_;
v_isShared_1879_ = v_isSharedCheck_1921_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_snd_1876_);
lean_inc(v_fst_1875_);
lean_dec(v_x_1862_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1921_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___y_1881_; lean_object* v___y_1882_; lean_object* v___y_1883_; lean_object* v___y_1884_; 
if (lean_obj_tag(v_head_1870_) == 0)
{
lean_object* v_decl_1908_; lean_object* v___y_1909_; uint8_t v___y_1910_; 
v_decl_1908_ = lean_ctor_get(v_head_1870_, 0);
lean_inc_ref(v_decl_1908_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_ignore_x3f___redArg(v_decl_1908_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
v___y_1909_ = _res.v0;
v___y_1910_ = _res.v1;
}
if (v___y_1910_ == 0)
{
uint8_t v___x_1911_; 
v___x_1911_ = lean_unbox(v___y_1909_);
lean_dec(v___y_1909_);
if (v___x_1911_ == 0)
{
lean_del_object(v___x_1873_);
v___y_1881_ = v___y_1864_;
v___y_1882_ = v___y_1865_;
v___y_1883_ = v___y_1866_;
v___y_1884_ = v___y_1867_;
goto v___jp_1880_;
}
else
{
lean_object* v_fvarId_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1916_; 
lean_inc_ref(v_decl_1908_);
lean_dec_ref_known(v_head_1870_, 1);
lean_del_object(v___x_1878_);
v_fvarId_1912_ = lean_ctor_get(v_decl_1908_, 0);
lean_inc(v_fvarId_1912_);
lean_dec_ref(v_decl_1908_);
v___x_1913_ = lean_box(2);
v___x_1914_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_fst_1875_, v_fvarId_1912_, v___x_1913_);
if (v_isShared_1874_ == 0)
{
lean_ctor_set_tag(v___x_1873_, 0);
lean_ctor_set(v___x_1873_, 1, v_snd_1876_);
lean_ctor_set(v___x_1873_, 0, v___x_1914_);
v___x_1916_ = v___x_1873_;
goto v_reusejp_1915_;
}
else
{
lean_object* v_reuseFailAlloc_1919_; 
v_reuseFailAlloc_1919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1919_, 0, v___x_1914_);
lean_ctor_set(v_reuseFailAlloc_1919_, 1, v_snd_1876_);
v___x_1916_ = v_reuseFailAlloc_1919_;
goto v_reusejp_1915_;
}
v_reusejp_1915_:
{
v_x_1862_ = v___x_1916_;
v_x_1863_ = v_tail_1871_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1920_; 
lean_dec_ref_known(v_head_1870_, 1);
lean_del_object(v___x_1878_);
lean_dec(v_snd_1876_);
lean_dec(v_fst_1875_);
lean_del_object(v___x_1873_);
lean_dec(v_tail_1871_);
v_tag_1920_ = 1;
struct lean_results_1 _res = {v___y_1909_, v_tag_1920_};
return _res;
}
}
else
{
lean_del_object(v___x_1873_);
v___y_1881_ = v___y_1864_;
v___y_1882_ = v___y_1865_;
v___y_1883_ = v___y_1866_;
v___y_1884_ = v___y_1867_;
goto v___jp_1880_;
}
v___jp_1880_:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___y_1887_; uint8_t v___y_1888_; 
v___x_1885_ = lean_st_ref_get(v___y_1884_);
lean_dec(v___x_1885_);
v___x_1886_ = lean_st_mk_ref(v_snd_1876_);
lean_inc(v_head_1870_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitDecl___redArg(v_head_1870_, v___x_1886_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_);
v___y_1887_ = _res.v0;
v___y_1888_ = _res.v1;
}
if (v___y_1888_ == 0)
{
lean_object* v___x_1889_; uint8_t v___x_1890_; 
v___x_1889_ = lean_st_ref_get(v___x_1886_);
lean_dec(v___x_1886_);
v___x_1890_ = lean_unbox(v___y_1887_);
lean_dec(v___y_1887_);
if (v___x_1890_ == 0)
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1895_; 
v___x_1891_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_head_1870_);
lean_dec(v_head_1870_);
v___x_1892_ = lean_box(3);
v___x_1893_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_fst_1875_, v___x_1891_, v___x_1892_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1889_);
lean_ctor_set(v___x_1878_, 0, v___x_1893_);
v___x_1895_ = v___x_1878_;
goto v_reusejp_1894_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v___x_1893_);
lean_ctor_set(v_reuseFailAlloc_1898_, 1, v___x_1889_);
v___x_1895_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1894_;
}
v_reusejp_1894_:
{
v_x_1862_ = v___x_1895_;
v_x_1863_ = v_tail_1871_;
goto _start;
}
}
else
{
lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1903_; 
v___x_1899_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_head_1870_);
lean_dec(v_head_1870_);
v___x_1900_ = lean_box(2);
v___x_1901_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_fst_1875_, v___x_1899_, v___x_1900_);
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1889_);
lean_ctor_set(v___x_1878_, 0, v___x_1901_);
v___x_1903_ = v___x_1878_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v___x_1901_);
lean_ctor_set(v_reuseFailAlloc_1906_, 1, v___x_1889_);
v___x_1903_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
v_x_1862_ = v___x_1903_;
v_x_1863_ = v_tail_1871_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1907_; 
lean_dec(v___x_1886_);
lean_del_object(v___x_1878_);
lean_dec(v_fst_1875_);
lean_dec(v_tail_1871_);
lean_dec(v_head_1870_);
v_tag_1907_ = 1;
struct lean_results_1 _res = {v___y_1887_, v_tag_1907_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1869_; 
v_tag_1869_ = 0;
struct lean_results_1 _res = {v_x_1862_, v_tag_1869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg___boxed(lean_object* v_x_1923_, lean_object* v_x_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_){
_start:
{
lean_object* v_res_1930_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg(v_x_1923_, v_x_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
v_res_1930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1930_, 0, _res.v0);
}
lean_dec(v___y_1928_);
lean_dec_ref(v___y_1927_);
lean_dec(v___y_1926_);
lean_dec_ref(v___y_1925_);
return v_res_1930_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0(void){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1931_ = lean_box(0);
v___x_1932_ = lean_unsigned_to_nat(16u);
v___x_1933_ = lean_mk_array(v___x_1932_, v___x_1931_);
return v___x_1933_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1(void){
_start:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0, &l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__0);
v___x_1935_ = lean_unsigned_to_nat(0u);
v___x_1936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1935_);
lean_ctor_set(v___x_1936_, 1, v___x_1934_);
return v___x_1936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions(lean_object* v_cs_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v_map_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1964_; lean_object* v___y_1965_; lean_object* v_typeName_1972_; lean_object* v_discr_1973_; lean_object* v___x_1974_; uint8_t v___x_1975_; 
v_typeName_1972_ = lean_ctor_get(v_cs_1946_, 0);
v_discr_1973_ = lean_ctor_get(v_cs_1946_, 2);
v___x_1974_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__4));
v___x_1975_ = lean_name_eq(v_typeName_1972_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; uint8_t v___x_1977_; 
v___x_1976_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__6));
v___x_1977_ = lean_name_eq(v_typeName_1972_, v___x_1976_);
if (v___x_1977_ == 0)
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1978_ = l_List_lengthTR___redArg(v_a_1947_);
v___x_1979_ = lean_unsigned_to_nat(0u);
v___x_1980_ = lean_unsigned_to_nat(4u);
v___x_1981_ = lean_nat_mul(v___x_1978_, v___x_1980_);
lean_dec(v___x_1978_);
v___x_1982_ = lean_unsigned_to_nat(3u);
v___x_1983_ = lean_nat_div(v___x_1981_, v___x_1982_);
lean_dec(v___x_1981_);
v___x_1984_ = l_Nat_nextPowerOfTwo(v___x_1983_);
lean_dec(v___x_1983_);
v___x_1985_ = lean_box(0);
v___x_1986_ = lean_mk_array(v___x_1984_, v___x_1985_);
v___x_1987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1987_, 0, v___x_1979_);
lean_ctor_set(v___x_1987_, 1, v___x_1986_);
v___x_1988_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1, &l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1);
v___x_1989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1989_, 0, v___x_1987_);
lean_ctor_set(v___x_1989_, 1, v___x_1988_);
lean_inc(v_a_1947_);
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg(v___x_1989_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
lean_object* v_fst_1992_; uint8_t v___x_1993_; 
v_fst_1992_ = lean_ctor_get(v___y_1990_, 0);
lean_inc(v_fst_1992_);
lean_dec(v___y_1990_);
v___x_1993_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(v_fst_1992_, v_discr_1973_);
if (v___x_1993_ == 0)
{
v_map_1960_ = v_fst_1992_;
v___y_1961_ = v_a_1947_;
v___y_1962_ = v_a_1948_;
v___y_1963_ = v_a_1949_;
v___y_1964_ = v_a_1950_;
v___y_1965_ = v_a_1951_;
goto v___jp_1959_;
}
else
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_box(2);
lean_inc(v_discr_1973_);
v___x_1995_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_fst_1992_, v_discr_1973_, v___x_1994_);
v_map_1960_ = v___x_1995_;
v___y_1961_ = v_a_1947_;
v___y_1962_ = v_a_1948_;
v___y_1963_ = v_a_1949_;
v___y_1964_ = v_a_1950_;
v___y_1965_ = v_a_1951_;
goto v___jp_1959_;
}
}
else
{
uint8_t v_tag_1996_; 
lean_dec_ref(v_cs_1946_);
v_tag_1996_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_1996_};
return _res;
}
}
else
{
lean_dec_ref(v_cs_1946_);
goto v___jp_1953_;
}
}
else
{
lean_dec_ref(v_cs_1946_);
goto v___jp_1953_;
}
v___jp_1953_:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; uint8_t v_tag_1958_; 
v___x_1954_ = lean_box(0);
lean_inc(v_a_1947_);
v___x_1955_ = l_List_mapTR_loop___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__0(v_a_1947_, v___x_1954_);
v___x_1956_ = lean_obj_once(&l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1, &l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1_once, _init_l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___closed__1);
v___x_1957_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(v___x_1955_, v___x_1956_);
lean_dec(v___x_1955_);
v_tag_1958_ = 0;
struct lean_results_1 _res = {v___x_1957_, v_tag_1958_};
return _res;
}
v___jp_1959_:
{
lean_object* v___x_1966_; lean_object* v___y_1967_; uint8_t v___y_1968_; 
v___x_1966_ = lean_st_mk_ref(v_map_1960_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goCases(v_cs_1946_, v___x_1966_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
lean_dec_ref(v_cs_1946_);
if (v___y_1968_ == 0)
{
lean_object* v___x_1969_; uint8_t v_tag_1970_; 
lean_dec(v___y_1967_);
v___x_1969_ = lean_st_ref_get(v___x_1966_);
lean_dec(v___x_1966_);
v_tag_1970_ = 0;
struct lean_results_1 _res = {v___x_1969_, v_tag_1970_};
return _res;
}
else
{
uint8_t v_tag_1971_; 
lean_dec(v___x_1966_);
v_tag_1971_ = 1;
struct lean_results_1 _res = {v___y_1967_, v_tag_1971_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions___boxed(lean_object* v_cs_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions(v_cs_1997_, v_a_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
lean_dec(v_a_1998_);
return v_res_2004_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2(lean_object* v_x_2005_, lean_object* v_x_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, lean_object* v___y_2011_){
_start:
{
return l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___redArg(v_x_2005_, v_x_2006_, v___y_2008_, v___y_2009_, v___y_2010_, v___y_2011_);
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2___boxed(lean_object* v_x_2015_, lean_object* v_x_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__2(v_x_2015_, v_x_2016_, v___y_2017_, v___y_2018_, v___y_2019_, v___y_2020_, v___y_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
lean_dec(v___y_2021_);
lean_dec_ref(v___y_2020_);
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
return v_res_2023_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1(lean_object* v_as_2024_, lean_object* v_as_x27_2025_, lean_object* v_b_2026_, lean_object* v_a_2027_){
_start:
{
lean_object* v___x_2028_; 
v___x_2028_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___redArg(v_as_x27_2025_, v_b_2026_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1___boxed(lean_object* v_as_2029_, lean_object* v_as_x27_2030_, lean_object* v_b_2031_, lean_object* v_a_2032_){
_start:
{
lean_object* v_res_2033_; 
v_res_2033_ = l_List_forIn_x27_loop___at___00Std_DHashMap_Internal_Raw_u2080_Const_insertMany___at___00Lean_Compiler_LCNF_FloatLetIn_initialDecisions_spec__1_spec__1(v_as_2029_, v_as_x27_2030_, v_b_2031_, v_a_2032_);
lean_dec(v_as_x27_2030_);
lean_dec(v_as_2029_);
return v_res_2033_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg(lean_object* v_a_2034_, lean_object* v_x_2035_){
_start:
{
if (!lean_is_scalar(v_x_2035_))
{
lean_object* v_key_2037_; lean_object* v_tail_2038_; uint8_t v___x_2039_; 
v_key_2037_ = lean_ctor_get(v_x_2035_, 0);
v_tail_2038_ = lean_ctor_get(v_x_2035_, 2);
v___x_2039_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_key_2037_, v_a_2034_);
if (v___x_2039_ == 0)
{
v_x_2035_ = v_tail_2038_;
goto _start;
}
else
{
return v___x_2039_;
}
}
else
{
uint8_t v___x_2036_; 
v___x_2036_ = 0;
return v___x_2036_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg___boxed(lean_object* v_a_2041_, lean_object* v_x_2042_){
_start:
{
uint8_t v_res_2043_; lean_object* v_r_2044_; 
v_res_2043_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg(v_a_2041_, v_x_2042_);
lean_dec(v_x_2042_);
lean_dec(v_a_2041_);
v_r_2044_ = lean_box(v_res_2043_);
return v_r_2044_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2___redArg(lean_object* v_a_2045_, lean_object* v_b_2046_, lean_object* v_x_2047_){
_start:
{
if (!lean_is_scalar(v_x_2047_))
{
lean_object* v_key_2048_; lean_object* v_value_2049_; lean_object* v_tail_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2062_; 
v_key_2048_ = lean_ctor_get(v_x_2047_, 0);
v_value_2049_ = lean_ctor_get(v_x_2047_, 1);
v_tail_2050_ = lean_ctor_get(v_x_2047_, 2);
v_isSharedCheck_2062_ = !lean_is_exclusive(v_x_2047_);
if (v_isSharedCheck_2062_ == 0)
{
v___x_2052_ = v_x_2047_;
v_isShared_2053_ = v_isSharedCheck_2062_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_tail_2050_);
lean_inc(v_value_2049_);
lean_inc(v_key_2048_);
lean_dec(v_x_2047_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2062_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
uint8_t v___x_2054_; 
v___x_2054_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_key_2048_, v_a_2045_);
if (v___x_2054_ == 0)
{
lean_object* v___x_2055_; lean_object* v___x_2057_; 
v___x_2055_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2___redArg(v_a_2045_, v_b_2046_, v_tail_2050_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 2, v___x_2055_);
v___x_2057_ = v___x_2052_;
goto v_reusejp_2056_;
}
else
{
lean_object* v_reuseFailAlloc_2058_; 
v_reuseFailAlloc_2058_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2058_, 0, v_key_2048_);
lean_ctor_set(v_reuseFailAlloc_2058_, 1, v_value_2049_);
lean_ctor_set(v_reuseFailAlloc_2058_, 2, v___x_2055_);
v___x_2057_ = v_reuseFailAlloc_2058_;
goto v_reusejp_2056_;
}
v_reusejp_2056_:
{
return v___x_2057_;
}
}
else
{
lean_object* v___x_2060_; 
lean_dec(v_value_2049_);
lean_dec(v_key_2048_);
if (v_isShared_2053_ == 0)
{
lean_ctor_set(v___x_2052_, 1, v_b_2046_);
lean_ctor_set(v___x_2052_, 0, v_a_2045_);
v___x_2060_ = v___x_2052_;
goto v_reusejp_2059_;
}
else
{
lean_object* v_reuseFailAlloc_2061_; 
v_reuseFailAlloc_2061_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2061_, 0, v_a_2045_);
lean_ctor_set(v_reuseFailAlloc_2061_, 1, v_b_2046_);
lean_ctor_set(v_reuseFailAlloc_2061_, 2, v_tail_2050_);
v___x_2060_ = v_reuseFailAlloc_2061_;
goto v_reusejp_2059_;
}
v_reusejp_2059_:
{
return v___x_2060_;
}
}
}
}
else
{
lean_dec(v_b_2046_);
lean_dec(v_a_2045_);
return v_x_2047_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_2063_, lean_object* v_x_2064_){
_start:
{
if (!lean_is_scalar(v_x_2064_))
{
lean_object* v_key_2065_; lean_object* v_value_2066_; lean_object* v_tail_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2090_; 
v_key_2065_ = lean_ctor_get(v_x_2064_, 0);
v_value_2066_ = lean_ctor_get(v_x_2064_, 1);
v_tail_2067_ = lean_ctor_get(v_x_2064_, 2);
v_isSharedCheck_2090_ = !lean_is_exclusive(v_x_2064_);
if (v_isSharedCheck_2090_ == 0)
{
v___x_2069_ = v_x_2064_;
v_isShared_2070_ = v_isSharedCheck_2090_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_tail_2067_);
lean_inc(v_value_2066_);
lean_inc(v_key_2065_);
lean_dec(v_x_2064_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2090_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___x_2071_; uint64_t v___x_2072_; uint64_t v___x_2073_; uint64_t v___x_2074_; uint64_t v_fold_2075_; uint64_t v___x_2076_; uint64_t v___x_2077_; uint64_t v___x_2078_; size_t v___x_2079_; size_t v___x_2080_; size_t v___x_2081_; size_t v___x_2082_; size_t v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2086_; 
v___x_2071_ = lean_array_get_size(v_x_2063_);
v___x_2072_ = l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(v_key_2065_);
v___x_2073_ = 32ULL;
v___x_2074_ = lean_uint64_shift_right(v___x_2072_, v___x_2073_);
v_fold_2075_ = lean_uint64_xor(v___x_2072_, v___x_2074_);
v___x_2076_ = 16ULL;
v___x_2077_ = lean_uint64_shift_right(v_fold_2075_, v___x_2076_);
v___x_2078_ = lean_uint64_xor(v_fold_2075_, v___x_2077_);
v___x_2079_ = lean_uint64_to_usize(v___x_2078_);
v___x_2080_ = lean_usize_of_nat(v___x_2071_);
v___x_2081_ = ((size_t)1ULL);
v___x_2082_ = lean_usize_sub(v___x_2080_, v___x_2081_);
v___x_2083_ = lean_usize_land(v___x_2079_, v___x_2082_);
v___x_2084_ = lean_array_uget_borrowed(v_x_2063_, v___x_2083_);
lean_inc(v___x_2084_);
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 2, v___x_2084_);
v___x_2086_ = v___x_2069_;
goto v_reusejp_2085_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_key_2065_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v_value_2066_);
lean_ctor_set(v_reuseFailAlloc_2089_, 2, v___x_2084_);
v___x_2086_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2085_;
}
v_reusejp_2085_:
{
lean_object* v___x_2087_; 
v___x_2087_ = lean_array_uset(v_x_2063_, v___x_2083_, v___x_2086_);
v_x_2063_ = v___x_2087_;
v_x_2064_ = v_tail_2067_;
goto _start;
}
}
}
else
{
return v_x_2063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2___redArg(lean_object* v_i_2091_, lean_object* v_source_2092_, lean_object* v_target_2093_){
_start:
{
lean_object* v___x_2094_; uint8_t v___x_2095_; 
v___x_2094_ = lean_array_get_size(v_source_2092_);
v___x_2095_ = lean_nat_dec_lt(v_i_2091_, v___x_2094_);
if (v___x_2095_ == 0)
{
lean_dec_ref(v_source_2092_);
lean_dec(v_i_2091_);
return v_target_2093_;
}
else
{
lean_object* v_xs_2096_; lean_object* v_es_2097_; lean_object* v___x_2098_; lean_object* v_source_2099_; lean_object* v_target_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; 
v_xs_2096_ = lean_ensure_exclusive_array(v_source_2092_);
v_es_2097_ = lean_array_fget_borrowed(v_xs_2096_, v_i_2091_);
v___x_2098_ = lean_box(0);
v_source_2099_ = lean_array_fset_exclusive_no_dec(v_xs_2096_, v_i_2091_, v___x_2098_);
v_target_2100_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4___redArg(v_target_2093_, v_es_2097_);
v___x_2101_ = lean_unsigned_to_nat(1u);
v___x_2102_ = lean_nat_add(v_i_2091_, v___x_2101_);
lean_dec(v_i_2091_);
v_i_2091_ = v___x_2102_;
v_source_2092_ = v_source_2099_;
v_target_2093_ = v_target_2100_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1___redArg(lean_object* v_data_2104_){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v_nbuckets_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2105_ = lean_array_get_size(v_data_2104_);
v___x_2106_ = lean_unsigned_to_nat(2u);
v_nbuckets_2107_ = lean_nat_mul(v___x_2105_, v___x_2106_);
v___x_2108_ = lean_unsigned_to_nat(0u);
v___x_2109_ = lean_box(0);
v___x_2110_ = lean_mk_array(v_nbuckets_2107_, v___x_2109_);
v___x_2111_ = lean_array_propagate_mark(v_data_2104_, v___x_2110_);
v___x_2112_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2___redArg(v___x_2108_, v_data_2104_, v___x_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(lean_object* v_m_2113_, lean_object* v_a_2114_, lean_object* v_b_2115_){
_start:
{
lean_object* v_size_2116_; lean_object* v_buckets_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2160_; 
v_size_2116_ = lean_ctor_get(v_m_2113_, 0);
v_buckets_2117_ = lean_ctor_get(v_m_2113_, 1);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_m_2113_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2119_ = v_m_2113_;
v_isShared_2120_ = v_isSharedCheck_2160_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_buckets_2117_);
lean_inc(v_size_2116_);
lean_dec(v_m_2113_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2160_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2121_; uint64_t v___x_2122_; uint64_t v___x_2123_; uint64_t v___x_2124_; uint64_t v_fold_2125_; uint64_t v___x_2126_; uint64_t v___x_2127_; uint64_t v___x_2128_; size_t v___x_2129_; size_t v___x_2130_; size_t v___x_2131_; size_t v___x_2132_; size_t v___x_2133_; lean_object* v_bkt_2134_; uint8_t v___x_2135_; 
v___x_2121_ = lean_array_get_size(v_buckets_2117_);
v___x_2122_ = l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(v_a_2114_);
v___x_2123_ = 32ULL;
v___x_2124_ = lean_uint64_shift_right(v___x_2122_, v___x_2123_);
v_fold_2125_ = lean_uint64_xor(v___x_2122_, v___x_2124_);
v___x_2126_ = 16ULL;
v___x_2127_ = lean_uint64_shift_right(v_fold_2125_, v___x_2126_);
v___x_2128_ = lean_uint64_xor(v_fold_2125_, v___x_2127_);
v___x_2129_ = lean_uint64_to_usize(v___x_2128_);
v___x_2130_ = lean_usize_of_nat(v___x_2121_);
v___x_2131_ = ((size_t)1ULL);
v___x_2132_ = lean_usize_sub(v___x_2130_, v___x_2131_);
v___x_2133_ = lean_usize_land(v___x_2129_, v___x_2132_);
v_bkt_2134_ = lean_array_uget_borrowed(v_buckets_2117_, v___x_2133_);
v___x_2135_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg(v_a_2114_, v_bkt_2134_);
if (v___x_2135_ == 0)
{
lean_object* v___x_2136_; lean_object* v_size_x27_2137_; lean_object* v___x_2138_; lean_object* v_buckets_x27_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2136_ = lean_unsigned_to_nat(1u);
v_size_x27_2137_ = lean_nat_add(v_size_2116_, v___x_2136_);
lean_dec(v_size_2116_);
lean_inc(v_bkt_2134_);
v___x_2138_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2138_, 0, v_a_2114_);
lean_ctor_set(v___x_2138_, 1, v_b_2115_);
lean_ctor_set(v___x_2138_, 2, v_bkt_2134_);
v_buckets_x27_2139_ = lean_array_uset(v_buckets_2117_, v___x_2133_, v___x_2138_);
v___x_2140_ = lean_unsigned_to_nat(4u);
v___x_2141_ = lean_nat_mul(v_size_x27_2137_, v___x_2140_);
v___x_2142_ = lean_unsigned_to_nat(3u);
v___x_2143_ = lean_nat_div(v___x_2141_, v___x_2142_);
lean_dec(v___x_2141_);
v___x_2144_ = lean_array_get_size(v_buckets_x27_2139_);
v___x_2145_ = lean_nat_dec_le(v___x_2143_, v___x_2144_);
lean_dec(v___x_2143_);
if (v___x_2145_ == 0)
{
lean_object* v_val_2146_; lean_object* v___x_2148_; 
v_val_2146_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1___redArg(v_buckets_x27_2139_);
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 1, v_val_2146_);
lean_ctor_set(v___x_2119_, 0, v_size_x27_2137_);
v___x_2148_ = v___x_2119_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_size_x27_2137_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v_val_2146_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
else
{
lean_object* v___x_2151_; 
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 1, v_buckets_x27_2139_);
lean_ctor_set(v___x_2119_, 0, v_size_x27_2137_);
v___x_2151_ = v___x_2119_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_size_x27_2137_);
lean_ctor_set(v_reuseFailAlloc_2152_, 1, v_buckets_x27_2139_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
else
{
lean_object* v___x_2153_; lean_object* v_buckets_x27_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2158_; 
lean_inc(v_bkt_2134_);
v___x_2153_ = lean_box(0);
v_buckets_x27_2154_ = lean_array_uset(v_buckets_2117_, v___x_2133_, v___x_2153_);
v___x_2155_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2___redArg(v_a_2114_, v_b_2115_, v_bkt_2134_);
v___x_2156_ = lean_array_uset(v_buckets_x27_2154_, v___x_2133_, v___x_2155_);
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 1, v___x_2156_);
v___x_2158_ = v___x_2119_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_size_2116_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1(lean_object* v_as_2161_, size_t v_i_2162_, size_t v_stop_2163_, lean_object* v_b_2164_){
_start:
{
uint8_t v___x_2165_; 
v___x_2165_ = lean_usize_dec_eq(v_i_2162_, v_stop_2163_);
if (v___x_2165_ == 0)
{
lean_object* v___x_2166_; size_t v___x_2167_; size_t v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v___x_2166_ = lean_box(0);
v___x_2167_ = ((size_t)1ULL);
v___x_2168_ = lean_usize_sub(v_i_2162_, v___x_2167_);
v___x_2169_ = lean_array_uget_borrowed(v_as_2161_, v___x_2168_);
v___x_2170_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(v___x_2169_);
v___x_2171_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(v_b_2164_, v___x_2170_, v___x_2166_);
v_i_2162_ = v___x_2168_;
v_b_2164_ = v___x_2171_;
goto _start;
}
else
{
return v_b_2164_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1___boxed(lean_object* v_as_2173_, lean_object* v_i_2174_, lean_object* v_stop_2175_, lean_object* v_b_2176_){
_start:
{
size_t v_i_boxed_2177_; size_t v_stop_boxed_2178_; lean_object* v_res_2179_; 
v_i_boxed_2177_ = lean_unbox_usize(v_i_2174_);
lean_dec(v_i_2174_);
v_stop_boxed_2178_ = lean_unbox_usize(v_stop_2175_);
lean_dec(v_stop_2175_);
v_res_2179_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1(v_as_2173_, v_i_boxed_2177_, v_stop_boxed_2178_, v_b_2176_);
lean_dec_ref(v_as_2173_);
return v_res_2179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms(lean_object* v_cs_2180_){
_start:
{
lean_object* v_alts_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v_map_2196_; uint8_t v___x_2197_; 
v_alts_2181_ = lean_ctor_get(v_cs_2180_, 3);
v___x_2182_ = lean_array_get_size(v_alts_2181_);
v___x_2183_ = lean_unsigned_to_nat(1u);
v___x_2184_ = lean_nat_add(v___x_2182_, v___x_2183_);
v___x_2185_ = lean_unsigned_to_nat(0u);
v___x_2186_ = lean_unsigned_to_nat(4u);
v___x_2187_ = lean_nat_mul(v___x_2184_, v___x_2186_);
lean_dec(v___x_2184_);
v___x_2188_ = lean_unsigned_to_nat(3u);
v___x_2189_ = lean_nat_div(v___x_2187_, v___x_2188_);
lean_dec(v___x_2187_);
v___x_2190_ = l_Nat_nextPowerOfTwo(v___x_2189_);
lean_dec(v___x_2189_);
v___x_2191_ = lean_box(0);
v___x_2192_ = lean_mk_array(v___x_2190_, v___x_2191_);
v___x_2193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2193_, 0, v___x_2185_);
lean_ctor_set(v___x_2193_, 1, v___x_2192_);
v___x_2194_ = lean_box(2);
v___x_2195_ = lean_box(0);
v_map_2196_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(v___x_2193_, v___x_2194_, v___x_2195_);
v___x_2197_ = lean_nat_dec_lt(v___x_2185_, v___x_2182_);
if (v___x_2197_ == 0)
{
return v_map_2196_;
}
else
{
size_t v___x_2198_; size_t v___x_2199_; lean_object* v___x_2200_; 
v___x_2198_ = lean_usize_of_nat(v___x_2182_);
v___x_2199_ = ((size_t)0ULL);
v___x_2200_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__1(v_alts_2181_, v___x_2198_, v___x_2199_, v_map_2196_);
return v___x_2200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms___boxed(lean_object* v_cs_2201_){
_start:
{
lean_object* v_res_2202_; 
v_res_2202_ = l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms(v_cs_2201_);
lean_dec_ref(v_cs_2201_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0(lean_object* v_00_u03b2_2203_, lean_object* v_m_2204_, lean_object* v_a_2205_, lean_object* v_b_2206_){
_start:
{
lean_object* v___x_2207_; 
v___x_2207_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(v_m_2204_, v_a_2205_, v_b_2206_);
return v___x_2207_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0(lean_object* v_00_u03b2_2208_, lean_object* v_a_2209_, lean_object* v_x_2210_){
_start:
{
uint8_t v___x_2211_; 
v___x_2211_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___redArg(v_a_2209_, v_x_2210_);
return v___x_2211_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2212_, lean_object* v_a_2213_, lean_object* v_x_2214_){
_start:
{
uint8_t v_res_2215_; lean_object* v_r_2216_; 
v_res_2215_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__0(v_00_u03b2_2212_, v_a_2213_, v_x_2214_);
lean_dec(v_x_2214_);
lean_dec(v_a_2213_);
v_r_2216_ = lean_box(v_res_2215_);
return v_r_2216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1(lean_object* v_00_u03b2_2217_, lean_object* v_data_2218_){
_start:
{
lean_object* v___x_2219_; 
v___x_2219_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1___redArg(v_data_2218_);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2(lean_object* v_00_u03b2_2220_, lean_object* v_a_2221_, lean_object* v_b_2222_, lean_object* v_x_2223_){
_start:
{
lean_object* v___x_2224_; 
v___x_2224_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__2___redArg(v_a_2221_, v_b_2222_, v_x_2223_);
return v___x_2224_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2225_, lean_object* v_i_2226_, lean_object* v_source_2227_, lean_object* v_target_2228_){
_start:
{
lean_object* v___x_2229_; 
v___x_2229_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2___redArg(v_i_2226_, v_source_2227_, v_target_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_2230_, lean_object* v_x_2231_, lean_object* v_x_2232_){
_start:
{
lean_object* v___x_2233_; 
v___x_2233_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0_spec__1_spec__2_spec__4___redArg(v_x_2231_, v_x_2232_);
return v___x_2233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(lean_object* v_fvar_2234_, lean_object* v_a_2235_){
_start:
{
lean_object* v___x_2237_; lean_object* v_decision_2238_; uint8_t v___x_2239_; 
v___x_2237_ = lean_st_ref_get(v_a_2235_);
v_decision_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc_ref(v_decision_2238_);
lean_dec(v___x_2237_);
v___x_2239_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_visitArg_spec__0___redArg(v_decision_2238_, v_fvar_2234_);
lean_dec_ref(v_decision_2238_);
if (v___x_2239_ == 0)
{
lean_object* v___x_2240_; uint8_t v_tag_2241_; 
lean_dec(v_fvar_2234_);
v___x_2240_ = lean_box(0);
v_tag_2241_ = 0;
struct lean_results_1 _res = {v___x_2240_, v_tag_2241_};
return _res;
}
else
{
lean_object* v___x_2242_; lean_object* v_decision_2243_; lean_object* v_newArms_2244_; lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2256_; 
v___x_2242_ = lean_st_ref_take(v_a_2235_);
v_decision_2243_ = lean_ctor_get(v___x_2242_, 0);
v_newArms_2244_ = lean_ctor_get(v___x_2242_, 1);
v_isSharedCheck_2256_ = !lean_is_exclusive(v___x_2242_);
if (v_isSharedCheck_2256_ == 0)
{
v___x_2246_ = v___x_2242_;
v_isShared_2247_ = v_isSharedCheck_2256_;
goto v_resetjp_2245_;
}
else
{
lean_inc(v_newArms_2244_);
lean_inc(v_decision_2243_);
lean_dec(v___x_2242_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2256_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2252_; 
v___x_2248_ = lean_box(0);
v___x_2249_ = lean_box(2);
v___x_2250_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_decision_2243_, v_fvar_2234_, v___x_2249_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 0, v___x_2250_);
v___x_2252_ = v___x_2246_;
goto v_reusejp_2251_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2255_, 1, v_newArms_2244_);
v___x_2252_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2251_;
}
v_reusejp_2251_:
{
lean_object* v___x_2253_; uint8_t v_tag_2254_; 
v___x_2253_ = lean_st_ref_put(v_a_2235_, v___x_2252_);
v_tag_2254_ = 0;
struct lean_results_1 _res = {v___x_2248_, v_tag_2254_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg___boxed(lean_object* v_fvar_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_){
_start:
{
lean_object* v_res_2260_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvar_2257_, v_a_2258_);
v_res_2260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2260_, 0, _res.v0);
}
lean_dec(v_a_2258_);
return v_res_2260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar(lean_object* v_fvar_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvar_2261_, v_a_2262_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___boxed(lean_object* v_fvar_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_){
_start:
{
lean_object* v_res_2279_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar(v_fvar_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_);
v_res_2279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2279_, 0, _res.v0);
}
lean_dec(v_a_2277_);
lean_dec_ref(v_a_2276_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec(v_a_2272_);
return v_res_2279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg(lean_object* v_alt_2280_, lean_object* v_f_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
switch(lean_ptr_tag(v_alt_2280_))
{
case 0:
{
lean_object* v_code_2289_; lean_object* v___x_2290_; 
v_code_2289_ = lean_ctor_get(v_alt_2280_, 2);
lean_inc_ref(v_code_2289_);
lean_dec_ref_known(v_alt_2280_, 3);
lean_inc(v___y_2287_);
lean_inc_ref(v___y_2286_);
lean_inc(v___y_2285_);
lean_inc_ref(v___y_2284_);
lean_inc(v___y_2283_);
lean_inc(v___y_2282_);
v___x_2290_ = lean_apply_8(v_f_2281_, v_code_2289_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2290_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2290_);
lean_dec_ref(v___x_2290_);
return _res;
}
case 1:
{
lean_object* v_code_2291_; lean_object* v___x_2292_; 
v_code_2291_ = lean_ctor_get(v_alt_2280_, 1);
lean_inc_ref(v_code_2291_);
lean_dec_ref_known(v_alt_2280_, 2);
lean_inc(v___y_2287_);
lean_inc_ref(v___y_2286_);
lean_inc(v___y_2285_);
lean_inc_ref(v___y_2284_);
lean_inc(v___y_2283_);
lean_inc(v___y_2282_);
v___x_2292_ = lean_apply_8(v_f_2281_, v_code_2291_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2292_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2292_);
lean_dec_ref(v___x_2292_);
return _res;
}
case 2:
{
lean_object* v_code_2293_; lean_object* v___x_2294_; 
v_code_2293_ = lean_ctor_get(v_alt_2280_, 0);
lean_inc_ref(v_code_2293_);
lean_dec_ref_known(v_alt_2280_, 1);
lean_inc(v___y_2287_);
lean_inc_ref(v___y_2286_);
lean_inc(v___y_2285_);
lean_inc_ref(v___y_2284_);
lean_inc(v___y_2283_);
lean_inc(v___y_2282_);
v___x_2294_ = lean_apply_8(v_f_2281_, v_code_2293_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2294_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2294_);
lean_dec_ref(v___x_2294_);
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg___boxed(lean_object* v_alt_2295_, lean_object* v_f_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_){
_start:
{
lean_object* v_res_2304_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg(v_alt_2295_, v_f_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_);
v_res_2304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2304_, 0, _res.v0);
}
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec(v___y_2297_);
return v_res_2304_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(lean_object* v_msg_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v_toApplicative_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2378_; 
v___x_2313_ = lean_obj_once(&l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0, &l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0_once, _init_l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__0);
v___x_2314_ = l_StateRefT_x27_instMonad___redArg(v___x_2313_);
v_toApplicative_2315_ = lean_ctor_get(v___x_2314_, 0);
v_isSharedCheck_2378_ = !lean_is_exclusive(v___x_2314_);
if (v_isSharedCheck_2378_ == 0)
{
lean_object* v_unused_2379_; 
v_unused_2379_ = lean_ctor_get(v___x_2314_, 1);
lean_dec(v_unused_2379_);
v___x_2317_ = v___x_2314_;
v_isShared_2318_ = v_isSharedCheck_2378_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_toApplicative_2315_);
lean_dec(v___x_2314_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2378_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v_toFunctor_2319_; lean_object* v_toSeq_2320_; lean_object* v_toSeqLeft_2321_; lean_object* v_toSeqRight_2322_; lean_object* v___x_2324_; uint8_t v_isShared_2325_; uint8_t v_isSharedCheck_2376_; 
v_toFunctor_2319_ = lean_ctor_get(v_toApplicative_2315_, 0);
v_toSeq_2320_ = lean_ctor_get(v_toApplicative_2315_, 2);
v_toSeqLeft_2321_ = lean_ctor_get(v_toApplicative_2315_, 3);
v_toSeqRight_2322_ = lean_ctor_get(v_toApplicative_2315_, 4);
v_isSharedCheck_2376_ = !lean_is_exclusive(v_toApplicative_2315_);
if (v_isSharedCheck_2376_ == 0)
{
lean_object* v_unused_2377_; 
v_unused_2377_ = lean_ctor_get(v_toApplicative_2315_, 1);
lean_dec(v_unused_2377_);
v___x_2324_ = v_toApplicative_2315_;
v_isShared_2325_ = v_isSharedCheck_2376_;
goto v_resetjp_2323_;
}
else
{
lean_inc(v_toSeqRight_2322_);
lean_inc(v_toSeqLeft_2321_);
lean_inc(v_toSeq_2320_);
lean_inc(v_toFunctor_2319_);
lean_dec(v_toApplicative_2315_);
v___x_2324_ = lean_box(0);
v_isShared_2325_ = v_isSharedCheck_2376_;
goto v_resetjp_2323_;
}
v_resetjp_2323_:
{
lean_object* v___f_2326_; lean_object* v___f_2327_; lean_object* v___f_2328_; lean_object* v___f_2329_; lean_object* v___x_2330_; lean_object* v___f_2331_; lean_object* v___f_2332_; lean_object* v___f_2333_; lean_object* v___x_2335_; 
v___f_2326_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__1));
v___f_2327_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__2));
lean_inc_ref(v_toFunctor_2319_);
v___f_2328_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2328_, 0, v_toFunctor_2319_);
v___f_2329_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2329_, 0, v_toFunctor_2319_);
v___x_2330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2330_, 0, v___f_2328_);
lean_ctor_set(v___x_2330_, 1, v___f_2329_);
v___f_2331_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2331_, 0, v_toSeqRight_2322_);
v___f_2332_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2332_, 0, v_toSeqLeft_2321_);
v___f_2333_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2333_, 0, v_toSeq_2320_);
if (v_isShared_2325_ == 0)
{
lean_ctor_set(v___x_2324_, 4, v___f_2331_);
lean_ctor_set(v___x_2324_, 3, v___f_2332_);
lean_ctor_set(v___x_2324_, 2, v___f_2333_);
lean_ctor_set(v___x_2324_, 1, v___f_2326_);
lean_ctor_set(v___x_2324_, 0, v___x_2330_);
v___x_2335_ = v___x_2324_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v___x_2330_);
lean_ctor_set(v_reuseFailAlloc_2375_, 1, v___f_2326_);
lean_ctor_set(v_reuseFailAlloc_2375_, 2, v___f_2333_);
lean_ctor_set(v_reuseFailAlloc_2375_, 3, v___f_2332_);
lean_ctor_set(v_reuseFailAlloc_2375_, 4, v___f_2331_);
v___x_2335_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
lean_object* v___x_2337_; 
if (v_isShared_2318_ == 0)
{
lean_ctor_set(v___x_2317_, 1, v___f_2327_);
lean_ctor_set(v___x_2317_, 0, v___x_2335_);
v___x_2337_ = v___x_2317_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2374_; 
v_reuseFailAlloc_2374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2374_, 0, v___x_2335_);
lean_ctor_set(v_reuseFailAlloc_2374_, 1, v___f_2327_);
v___x_2337_ = v_reuseFailAlloc_2374_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; lean_object* v_toApplicative_2339_; lean_object* v___x_2341_; uint8_t v_isShared_2342_; uint8_t v_isSharedCheck_2372_; 
v___x_2338_ = l_StateRefT_x27_instMonad___redArg(v___x_2337_);
v_toApplicative_2339_ = lean_ctor_get(v___x_2338_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2338_);
if (v_isSharedCheck_2372_ == 0)
{
lean_object* v_unused_2373_; 
v_unused_2373_ = lean_ctor_get(v___x_2338_, 1);
lean_dec(v_unused_2373_);
v___x_2341_ = v___x_2338_;
v_isShared_2342_ = v_isSharedCheck_2372_;
goto v_resetjp_2340_;
}
else
{
lean_inc(v_toApplicative_2339_);
lean_dec(v___x_2338_);
v___x_2341_ = lean_box(0);
v_isShared_2342_ = v_isSharedCheck_2372_;
goto v_resetjp_2340_;
}
v_resetjp_2340_:
{
lean_object* v_toFunctor_2343_; lean_object* v_toSeq_2344_; lean_object* v_toSeqLeft_2345_; lean_object* v_toSeqRight_2346_; lean_object* v___x_2348_; uint8_t v_isShared_2349_; uint8_t v_isSharedCheck_2370_; 
v_toFunctor_2343_ = lean_ctor_get(v_toApplicative_2339_, 0);
v_toSeq_2344_ = lean_ctor_get(v_toApplicative_2339_, 2);
v_toSeqLeft_2345_ = lean_ctor_get(v_toApplicative_2339_, 3);
v_toSeqRight_2346_ = lean_ctor_get(v_toApplicative_2339_, 4);
v_isSharedCheck_2370_ = !lean_is_exclusive(v_toApplicative_2339_);
if (v_isSharedCheck_2370_ == 0)
{
lean_object* v_unused_2371_; 
v_unused_2371_ = lean_ctor_get(v_toApplicative_2339_, 1);
lean_dec(v_unused_2371_);
v___x_2348_ = v_toApplicative_2339_;
v_isShared_2349_ = v_isSharedCheck_2370_;
goto v_resetjp_2347_;
}
else
{
lean_inc(v_toSeqRight_2346_);
lean_inc(v_toSeqLeft_2345_);
lean_inc(v_toSeq_2344_);
lean_inc(v_toFunctor_2343_);
lean_dec(v_toApplicative_2339_);
v___x_2348_ = lean_box(0);
v_isShared_2349_ = v_isSharedCheck_2370_;
goto v_resetjp_2347_;
}
v_resetjp_2347_:
{
lean_object* v___f_2350_; lean_object* v___f_2351_; lean_object* v___f_2352_; lean_object* v___f_2353_; lean_object* v___x_2354_; lean_object* v___f_2355_; lean_object* v___f_2356_; lean_object* v___f_2357_; lean_object* v___x_2359_; 
v___f_2350_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__3));
v___f_2351_ = ((lean_object*)(l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0_spec__1___closed__4));
lean_inc_ref(v_toFunctor_2343_);
v___f_2352_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_2352_, 0, v_toFunctor_2343_);
v___f_2353_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2353_, 0, v_toFunctor_2343_);
v___x_2354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2354_, 0, v___f_2352_);
lean_ctor_set(v___x_2354_, 1, v___f_2353_);
v___f_2355_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_2355_, 0, v_toSeqRight_2346_);
v___f_2356_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_2356_, 0, v_toSeqLeft_2345_);
v___f_2357_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_2357_, 0, v_toSeq_2344_);
if (v_isShared_2349_ == 0)
{
lean_ctor_set(v___x_2348_, 4, v___f_2355_);
lean_ctor_set(v___x_2348_, 3, v___f_2356_);
lean_ctor_set(v___x_2348_, 2, v___f_2357_);
lean_ctor_set(v___x_2348_, 1, v___f_2350_);
lean_ctor_set(v___x_2348_, 0, v___x_2354_);
v___x_2359_ = v___x_2348_;
goto v_reusejp_2358_;
}
else
{
lean_object* v_reuseFailAlloc_2369_; 
v_reuseFailAlloc_2369_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2369_, 0, v___x_2354_);
lean_ctor_set(v_reuseFailAlloc_2369_, 1, v___f_2350_);
lean_ctor_set(v_reuseFailAlloc_2369_, 2, v___f_2357_);
lean_ctor_set(v_reuseFailAlloc_2369_, 3, v___f_2356_);
lean_ctor_set(v_reuseFailAlloc_2369_, 4, v___f_2355_);
v___x_2359_ = v_reuseFailAlloc_2369_;
goto v_reusejp_2358_;
}
v_reusejp_2358_:
{
lean_object* v___x_2361_; 
if (v_isShared_2342_ == 0)
{
lean_ctor_set(v___x_2341_, 1, v___f_2351_);
lean_ctor_set(v___x_2341_, 0, v___x_2359_);
v___x_2361_ = v___x_2341_;
goto v_reusejp_2360_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___x_2359_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v___f_2351_);
v___x_2361_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2360_;
}
v_reusejp_2360_:
{
lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_9370__overap_2366_; lean_object* v___x_2367_; 
v___x_2362_ = l_ReaderT_instMonad___redArg(v___x_2361_);
v___x_2363_ = l_StateRefT_x27_instMonad___redArg(v___x_2362_);
v___x_2364_ = lean_box(0);
v___x_2365_ = l_instInhabitedOfMonad___redArg(v___x_2363_, v___x_2364_);
v___x_9370__overap_2366_ = lean_panic_fn_borrowed(v___x_2365_, v_msg_2305_);
lean_dec(v___x_2365_);
lean_inc(v___y_2311_);
lean_inc_ref(v___y_2310_);
lean_inc(v___y_2309_);
lean_inc_ref(v___y_2308_);
lean_inc(v___y_2307_);
lean_inc(v___y_2306_);
v___x_2367_ = lean_apply_7(v___x_9370__overap_2366_, v___y_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_, v___y_2311_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2367_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2367_);
lean_dec_ref(v___x_2367_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9___boxed(lean_object* v_msg_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_){
_start:
{
lean_object* v_res_2388_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(v_msg_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_);
v_res_2388_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2388_, 0, _res.v0);
}
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec(v___y_2381_);
return v_res_2388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(lean_object* v_f_2389_, lean_object* v_e_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_){
_start:
{
lean_object* v_ty_2399_; lean_object* v_body_2400_; uint8_t v___x_2405_; 
v___x_2405_ = l_Lean_Expr_hasFVar(v_e_2390_);
if (v___x_2405_ == 0)
{
lean_object* v___x_2406_; uint8_t v_tag_2407_; 
lean_dec_ref(v_e_2390_);
lean_dec_ref(v_f_2389_);
v___x_2406_ = lean_box(0);
v_tag_2407_ = 0;
struct lean_results_1 _res = {v___x_2406_, v_tag_2407_};
return _res;
}
else
{
switch(lean_ptr_tag(v_e_2390_))
{
case 1:
{
lean_object* v_fvarId_2408_; lean_object* v___x_2409_; 
v_fvarId_2408_ = lean_ctor_get(v_e_2390_, 0);
lean_inc(v_fvarId_2408_);
lean_dec_ref_known(v_e_2390_, 1);
lean_inc(v___y_2396_);
lean_inc_ref(v___y_2395_);
lean_inc(v___y_2394_);
lean_inc_ref(v___y_2393_);
lean_inc(v___y_2392_);
lean_inc(v___y_2391_);
v___x_2409_ = lean_apply_8(v_f_2389_, v_fvarId_2408_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2409_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2409_);
lean_dec_ref(v___x_2409_);
return _res;
}
case 2:
{
lean_object* v___x_2410_; 
lean_dec_ref_known(v_e_2390_, 1);
lean_dec_ref(v_f_2389_);
v___x_2410_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(v___x_2410_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
}
case 5:
{
lean_object* v_fn_2413_; lean_object* v_arg_2414_; lean_object* v___y_2415_; uint8_t v___y_2416_; 
v_fn_2413_ = lean_ctor_get(v_e_2390_, 0);
lean_inc_ref(v_fn_2413_);
v_arg_2414_ = lean_ctor_get(v_e_2390_, 1);
lean_inc_ref(v_arg_2414_);
lean_dec_ref_known(v_e_2390_, 2);
lean_inc_ref(v_f_2389_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2389_, v_fn_2413_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
if (v___y_2416_ == 0)
{
lean_dec(v___y_2415_);
v_e_2390_ = v_arg_2414_;
goto _start;
}
else
{
lean_dec_ref(v_arg_2414_);
lean_dec_ref(v_f_2389_);
struct lean_results_1 _res = {v___y_2415_, v___y_2416_};
return _res;
}
}
case 6:
{
lean_object* v_binderType_2419_; lean_object* v_body_2420_; 
v_binderType_2419_ = lean_ctor_get(v_e_2390_, 1);
lean_inc_ref(v_binderType_2419_);
v_body_2420_ = lean_ctor_get(v_e_2390_, 2);
lean_inc_ref(v_body_2420_);
lean_dec_ref_known(v_e_2390_, 3);
v_ty_2399_ = v_binderType_2419_;
v_body_2400_ = v_body_2420_;
goto v___jp_2398_;
}
case 7:
{
lean_object* v_binderType_2421_; lean_object* v_body_2422_; 
v_binderType_2421_ = lean_ctor_get(v_e_2390_, 1);
lean_inc_ref(v_binderType_2421_);
v_body_2422_ = lean_ctor_get(v_e_2390_, 2);
lean_inc_ref(v_body_2422_);
lean_dec_ref_known(v_e_2390_, 3);
v_ty_2399_ = v_binderType_2421_;
v_body_2400_ = v_body_2422_;
goto v___jp_2398_;
}
case 8:
{
lean_object* v___x_2423_; 
lean_dec_ref_known(v_e_2390_, 4);
lean_dec_ref(v_f_2389_);
v___x_2423_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(v___x_2423_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
}
case 11:
{
lean_object* v___x_2426_; 
lean_dec_ref_known(v_e_2390_, 3);
lean_dec_ref(v_f_2389_);
v___x_2426_ = lean_obj_once(&l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3, &l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3_once, _init_l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_Param_forFVarM___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goAlt_spec__0_spec__0___closed__3);
return l_panic___at___00Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4_spec__9(v___x_2426_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
}
default: 
{
lean_object* v___x_2429_; uint8_t v_tag_2430_; 
lean_dec_ref(v_e_2390_);
lean_dec_ref(v_f_2389_);
v___x_2429_ = lean_box(0);
v_tag_2430_ = 0;
struct lean_results_1 _res = {v___x_2429_, v_tag_2430_};
return _res;
}
}
}
v___jp_2398_:
{
lean_object* v___y_2401_; uint8_t v___y_2402_; 
lean_inc_ref(v_f_2389_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2389_, v_ty_2399_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
if (v___y_2402_ == 0)
{
lean_dec(v___y_2401_);
v_e_2390_ = v_body_2400_;
goto _start;
}
else
{
lean_dec_ref(v_body_2400_);
lean_dec_ref(v_f_2389_);
struct lean_results_1 _res = {v___y_2401_, v___y_2402_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4___boxed(lean_object* v_f_2431_, lean_object* v_e_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_){
_start:
{
lean_object* v_res_2440_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2431_, v_e_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_, v___y_2438_);
v_res_2440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2440_, 0, _res.v0);
}
lean_dec(v___y_2438_);
lean_dec_ref(v___y_2437_);
lean_dec(v___y_2436_);
lean_dec_ref(v___y_2435_);
lean_dec(v___y_2434_);
lean_dec(v___y_2433_);
return v_res_2440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(lean_object* v_f_2441_, lean_object* v_arg_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_){
_start:
{
switch(lean_obj_tag(v_arg_2442_))
{
case 0:
{
lean_object* v___x_2450_; uint8_t v_tag_2451_; 
lean_dec_ref(v_f_2441_);
v___x_2450_ = lean_box(0);
v_tag_2451_ = 0;
struct lean_results_1 _res = {v___x_2450_, v_tag_2451_};
return _res;
}
case 1:
{
lean_object* v_fvarId_2452_; lean_object* v___x_2453_; 
v_fvarId_2452_ = lean_ctor_get(v_arg_2442_, 0);
lean_inc(v_fvarId_2452_);
lean_dec_ref_known(v_arg_2442_, 1);
lean_inc(v___y_2448_);
lean_inc_ref(v___y_2447_);
lean_inc(v___y_2446_);
lean_inc_ref(v___y_2445_);
lean_inc(v___y_2444_);
lean_inc(v___y_2443_);
v___x_2453_ = lean_apply_8(v_f_2441_, v_fvarId_2452_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2453_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2453_);
lean_dec_ref(v___x_2453_);
return _res;
}
case 2:
{
lean_object* v_expr_2454_; 
v_expr_2454_ = lean_ctor_get(v_arg_2442_, 0);
lean_inc_ref(v_expr_2454_);
lean_dec_ref_known(v_arg_2442_, 1);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2441_, v_expr_2454_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg___boxed(lean_object* v_f_2457_, lean_object* v_arg_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
lean_object* v_res_2466_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v_f_2457_, v_arg_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_);
v_res_2466_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2466_, 0, _res.v0);
}
lean_dec(v___y_2464_);
lean_dec_ref(v___y_2463_);
lean_dec(v___y_2462_);
lean_dec_ref(v___y_2461_);
lean_dec(v___y_2460_);
lean_dec(v___y_2459_);
return v_res_2466_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(uint8_t v_pu_2467_, lean_object* v_f_2468_, lean_object* v_as_2469_, size_t v_i_2470_, size_t v_stop_2471_, lean_object* v_b_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_){
_start:
{
uint8_t v___x_2480_; 
v___x_2480_ = lean_usize_dec_eq(v_i_2470_, v_stop_2471_);
if (v___x_2480_ == 0)
{
lean_object* v___x_2481_; lean_object* v___y_2482_; uint8_t v___y_2483_; 
v___x_2481_ = lean_array_uget_borrowed(v_as_2469_, v_i_2470_);
lean_inc(v___x_2481_);
lean_inc_ref(v_f_2468_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v_f_2468_, v___x_2481_, v___y_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_);
v___y_2482_ = _res.v0;
v___y_2483_ = _res.v1;
}
if (v___y_2483_ == 0)
{
size_t v___x_2484_; size_t v___x_2485_; 
v___x_2484_ = ((size_t)1ULL);
v___x_2485_ = lean_usize_add(v_i_2470_, v___x_2484_);
v_i_2470_ = v___x_2485_;
v_b_2472_ = v___y_2482_;
goto _start;
}
else
{
lean_dec_ref(v_f_2468_);
struct lean_results_1 _res = {v___y_2482_, v___y_2483_};
return _res;
}
}
else
{
uint8_t v_tag_2488_; 
lean_dec_ref(v_f_2468_);
v_tag_2488_ = 0;
struct lean_results_1 _res = {v_b_2472_, v_tag_2488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5___boxed(lean_object* v_pu_2489_, lean_object* v_f_2490_, lean_object* v_as_2491_, lean_object* v_i_2492_, lean_object* v_stop_2493_, lean_object* v_b_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_){
_start:
{
uint8_t v_pu_boxed_2502_; size_t v_i_boxed_2503_; size_t v_stop_boxed_2504_; lean_object* v_res_2505_; 
v_pu_boxed_2502_ = lean_unbox(v_pu_2489_);
v_i_boxed_2503_ = lean_unbox_usize(v_i_2492_);
lean_dec(v_i_2492_);
v_stop_boxed_2504_ = lean_unbox_usize(v_stop_2493_);
lean_dec(v_stop_2493_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_boxed_2502_, v_f_2490_, v_as_2491_, v_i_boxed_2503_, v_stop_boxed_2504_, v_b_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
v_res_2505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2505_, 0, _res.v0);
}
lean_dec(v___y_2500_);
lean_dec_ref(v___y_2499_);
lean_dec(v___y_2498_);
lean_dec_ref(v___y_2497_);
lean_dec(v___y_2496_);
lean_dec(v___y_2495_);
lean_dec_ref(v_as_2491_);
return v_res_2505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3(uint8_t v_pu_2506_, lean_object* v_f_2507_, lean_object* v_e_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v_args_2517_; 
switch(lean_obj_tag(v_e_2508_))
{
case 2:
{
lean_object* v_struct_2527_; lean_object* v___x_2528_; 
v_struct_2527_ = lean_ctor_get(v_e_2508_, 2);
lean_inc(v_struct_2527_);
lean_dec_ref_known(v_e_2508_, 3);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2528_ = lean_apply_8(v_f_2507_, v_struct_2527_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2528_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2528_);
lean_dec_ref(v___x_2528_);
return _res;
}
case 3:
{
lean_object* v_args_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; uint8_t v___x_2533_; 
v_args_2529_ = lean_ctor_get(v_e_2508_, 2);
lean_inc_ref(v_args_2529_);
lean_dec_ref_known(v_e_2508_, 3);
v___x_2530_ = lean_unsigned_to_nat(0u);
v___x_2531_ = lean_array_get_size(v_args_2529_);
v___x_2532_ = lean_box(0);
v___x_2533_ = lean_nat_dec_lt(v___x_2530_, v___x_2531_);
if (v___x_2533_ == 0)
{
uint8_t v_tag_2534_; 
lean_dec_ref(v_args_2529_);
lean_dec_ref(v_f_2507_);
v_tag_2534_ = 0;
struct lean_results_1 _res = {v___x_2532_, v_tag_2534_};
return _res;
}
else
{
size_t v___x_2535_; size_t v___x_2536_; lean_object* v___y_2537_; uint8_t v___y_2538_; 
v___x_2535_ = ((size_t)0ULL);
v___x_2536_ = lean_usize_of_nat(v___x_2531_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2506_, v_f_2507_, v_args_2529_, v___x_2535_, v___x_2536_, v___x_2532_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
lean_dec_ref(v_args_2529_);
struct lean_results_1 _res = {v___y_2537_, v___y_2538_};
return _res;
}
}
case 4:
{
lean_object* v_fvarId_2539_; lean_object* v_args_2540_; lean_object* v___x_2541_; 
v_fvarId_2539_ = lean_ctor_get(v_e_2508_, 0);
lean_inc(v_fvarId_2539_);
v_args_2540_ = lean_ctor_get(v_e_2508_, 1);
lean_inc_ref(v_args_2540_);
lean_dec_ref_known(v_e_2508_, 2);
lean_inc_ref(v_f_2507_);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2541_ = lean_apply_8(v_f_2507_, v_fvarId_2539_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
if (lean_ptr_tag(v___x_2541_) == 0)
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; uint8_t v___x_2545_; 
lean_dec_ref_known(v___x_2541_, 1);
v___x_2542_ = lean_unsigned_to_nat(0u);
v___x_2543_ = lean_array_get_size(v_args_2540_);
v___x_2544_ = lean_box(0);
v___x_2545_ = lean_nat_dec_lt(v___x_2542_, v___x_2543_);
if (v___x_2545_ == 0)
{
uint8_t v_tag_2546_; 
lean_dec_ref(v_args_2540_);
lean_dec_ref(v_f_2507_);
v_tag_2546_ = 0;
struct lean_results_1 _res = {v___x_2544_, v_tag_2546_};
return _res;
}
else
{
size_t v___x_2547_; size_t v___x_2548_; lean_object* v___y_2549_; uint8_t v___y_2550_; 
v___x_2547_ = ((size_t)0ULL);
v___x_2548_ = lean_usize_of_nat(v___x_2543_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2506_, v_f_2507_, v_args_2540_, v___x_2547_, v___x_2548_, v___x_2544_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
lean_dec_ref(v_args_2540_);
struct lean_results_1 _res = {v___y_2549_, v___y_2550_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2540_);
lean_dec_ref(v_f_2507_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2541_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2541_);
lean_dec_ref(v___x_2541_);
return _res;
}
}
case 5:
{
lean_object* v_args_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; uint8_t v___x_2555_; 
v_args_2551_ = lean_ctor_get(v_e_2508_, 1);
lean_inc_ref(v_args_2551_);
lean_dec_ref_known(v_e_2508_, 2);
v___x_2552_ = lean_unsigned_to_nat(0u);
v___x_2553_ = lean_array_get_size(v_args_2551_);
v___x_2554_ = lean_box(0);
v___x_2555_ = lean_nat_dec_lt(v___x_2552_, v___x_2553_);
if (v___x_2555_ == 0)
{
uint8_t v_tag_2556_; 
lean_dec_ref(v_args_2551_);
lean_dec_ref(v_f_2507_);
v_tag_2556_ = 0;
struct lean_results_1 _res = {v___x_2554_, v_tag_2556_};
return _res;
}
else
{
size_t v___x_2557_; size_t v___x_2558_; lean_object* v___y_2559_; uint8_t v___y_2560_; 
v___x_2557_ = ((size_t)0ULL);
v___x_2558_ = lean_usize_of_nat(v___x_2553_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2506_, v_f_2507_, v_args_2551_, v___x_2557_, v___x_2558_, v___x_2554_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v___y_2559_ = _res.v0;
v___y_2560_ = _res.v1;
}
lean_dec_ref(v_args_2551_);
struct lean_results_1 _res = {v___y_2559_, v___y_2560_};
return _res;
}
}
case 6:
{
lean_object* v_var_2561_; lean_object* v___x_2562_; 
v_var_2561_ = lean_ctor_get(v_e_2508_, 1);
lean_inc(v_var_2561_);
lean_dec_ref_known(v_e_2508_, 2);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2562_ = lean_apply_8(v_f_2507_, v_var_2561_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2562_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2562_);
lean_dec_ref(v___x_2562_);
return _res;
}
case 7:
{
lean_object* v_var_2563_; lean_object* v___x_2564_; 
v_var_2563_ = lean_ctor_get(v_e_2508_, 1);
lean_inc(v_var_2563_);
lean_dec_ref_known(v_e_2508_, 2);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2564_ = lean_apply_8(v_f_2507_, v_var_2563_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2564_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2564_);
lean_dec_ref(v___x_2564_);
return _res;
}
case 8:
{
lean_object* v_var_2565_; lean_object* v___x_2566_; 
v_var_2565_ = lean_ctor_get(v_e_2508_, 2);
lean_inc(v_var_2565_);
lean_dec_ref_known(v_e_2508_, 3);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2566_ = lean_apply_8(v_f_2507_, v_var_2565_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2566_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2566_);
lean_dec_ref(v___x_2566_);
return _res;
}
case 9:
{
lean_object* v_args_2567_; 
v_args_2567_ = lean_ctor_get(v_e_2508_, 1);
lean_inc_ref(v_args_2567_);
lean_dec_ref_known(v_e_2508_, 2);
v_args_2517_ = v_args_2567_;
goto v___jp_2516_;
}
case 10:
{
lean_object* v_args_2568_; 
v_args_2568_ = lean_ctor_get(v_e_2508_, 1);
lean_inc_ref(v_args_2568_);
lean_dec_ref_known(v_e_2508_, 2);
v_args_2517_ = v_args_2568_;
goto v___jp_2516_;
}
case 11:
{
lean_object* v_var_2569_; lean_object* v___x_2570_; 
v_var_2569_ = lean_ctor_get(v_e_2508_, 1);
lean_inc(v_var_2569_);
lean_dec_ref_known(v_e_2508_, 2);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2570_ = lean_apply_8(v_f_2507_, v_var_2569_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2570_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2570_);
lean_dec_ref(v___x_2570_);
return _res;
}
case 12:
{
lean_object* v_var_2571_; lean_object* v_args_2572_; lean_object* v___x_2573_; 
v_var_2571_ = lean_ctor_get(v_e_2508_, 0);
lean_inc(v_var_2571_);
v_args_2572_ = lean_ctor_get(v_e_2508_, 2);
lean_inc_ref(v_args_2572_);
lean_dec_ref_known(v_e_2508_, 3);
lean_inc_ref(v_f_2507_);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2573_ = lean_apply_8(v_f_2507_, v_var_2571_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
if (lean_ptr_tag(v___x_2573_) == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; uint8_t v___x_2577_; 
lean_dec_ref_known(v___x_2573_, 1);
v___x_2574_ = lean_unsigned_to_nat(0u);
v___x_2575_ = lean_array_get_size(v_args_2572_);
v___x_2576_ = lean_box(0);
v___x_2577_ = lean_nat_dec_lt(v___x_2574_, v___x_2575_);
if (v___x_2577_ == 0)
{
uint8_t v_tag_2578_; 
lean_dec_ref(v_args_2572_);
lean_dec_ref(v_f_2507_);
v_tag_2578_ = 0;
struct lean_results_1 _res = {v___x_2576_, v_tag_2578_};
return _res;
}
else
{
size_t v___x_2579_; size_t v___x_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
v___x_2579_ = ((size_t)0ULL);
v___x_2580_ = lean_usize_of_nat(v___x_2575_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2506_, v_f_2507_, v_args_2572_, v___x_2579_, v___x_2580_, v___x_2576_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
lean_dec_ref(v_args_2572_);
struct lean_results_1 _res = {v___y_2581_, v___y_2582_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2572_);
lean_dec_ref(v_f_2507_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2573_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2573_);
lean_dec_ref(v___x_2573_);
return _res;
}
}
case 13:
{
lean_object* v_fvarId_2583_; lean_object* v___x_2584_; 
v_fvarId_2583_ = lean_ctor_get(v_e_2508_, 1);
lean_inc(v_fvarId_2583_);
lean_dec_ref_known(v_e_2508_, 2);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2584_ = lean_apply_8(v_f_2507_, v_fvarId_2583_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2584_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2584_);
lean_dec_ref(v___x_2584_);
return _res;
}
case 14:
{
lean_object* v_fvarId_2585_; lean_object* v___x_2586_; 
v_fvarId_2585_ = lean_ctor_get(v_e_2508_, 0);
lean_inc(v_fvarId_2585_);
lean_dec_ref_known(v_e_2508_, 1);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2586_ = lean_apply_8(v_f_2507_, v_fvarId_2585_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2586_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2586_);
lean_dec_ref(v___x_2586_);
return _res;
}
case 15:
{
lean_object* v_fvarId_2587_; lean_object* v___x_2588_; 
v_fvarId_2587_ = lean_ctor_get(v_e_2508_, 0);
lean_inc(v_fvarId_2587_);
lean_dec_ref_known(v_e_2508_, 1);
lean_inc(v___y_2514_);
lean_inc_ref(v___y_2513_);
lean_inc(v___y_2512_);
lean_inc_ref(v___y_2511_);
lean_inc(v___y_2510_);
lean_inc(v___y_2509_);
v___x_2588_ = lean_apply_8(v_f_2507_, v_fvarId_2587_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2588_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2588_);
lean_dec_ref(v___x_2588_);
return _res;
}
default: 
{
lean_object* v___x_2589_; uint8_t v_tag_2590_; 
lean_dec(v_e_2508_);
lean_dec_ref(v_f_2507_);
v___x_2589_ = lean_box(0);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v___x_2589_, v_tag_2590_};
return _res;
}
}
v___jp_2516_:
{
lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; uint8_t v___x_2521_; 
v___x_2518_ = lean_unsigned_to_nat(0u);
v___x_2519_ = lean_array_get_size(v_args_2517_);
v___x_2520_ = lean_box(0);
v___x_2521_ = lean_nat_dec_lt(v___x_2518_, v___x_2519_);
if (v___x_2521_ == 0)
{
uint8_t v_tag_2522_; 
lean_dec_ref(v_args_2517_);
lean_dec_ref(v_f_2507_);
v_tag_2522_ = 0;
struct lean_results_1 _res = {v___x_2520_, v_tag_2522_};
return _res;
}
else
{
size_t v___x_2523_; size_t v___x_2524_; lean_object* v___y_2525_; uint8_t v___y_2526_; 
v___x_2523_ = ((size_t)0ULL);
v___x_2524_ = lean_usize_of_nat(v___x_2519_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2506_, v_f_2507_, v_args_2517_, v___x_2523_, v___x_2524_, v___x_2520_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_);
v___y_2525_ = _res.v0;
v___y_2526_ = _res.v1;
}
lean_dec_ref(v_args_2517_);
struct lean_results_1 _res = {v___y_2525_, v___y_2526_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3___boxed(lean_object* v_pu_2591_, lean_object* v_f_2592_, lean_object* v_e_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_){
_start:
{
uint8_t v_pu_boxed_2601_; lean_object* v_res_2602_; 
v_pu_boxed_2601_ = lean_unbox(v_pu_2591_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3(v_pu_boxed_2601_, v_f_2592_, v_e_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_, v___y_2598_, v___y_2599_);
v_res_2602_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2602_, 0, _res.v0);
}
lean_dec(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2595_);
lean_dec(v___y_2594_);
return v_res_2602_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(uint8_t v_pu_2603_, lean_object* v_f_2604_, lean_object* v_decl_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_){
_start:
{
lean_object* v_type_2613_; lean_object* v_value_2614_; lean_object* v___y_2615_; uint8_t v___y_2616_; 
v_type_2613_ = lean_ctor_get(v_decl_2605_, 2);
lean_inc_ref(v_type_2613_);
v_value_2614_ = lean_ctor_get(v_decl_2605_, 3);
lean_inc(v_value_2614_);
lean_dec_ref(v_decl_2605_);
lean_inc_ref(v_f_2604_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2604_, v_type_2613_, v___y_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_);
v___y_2615_ = _res.v0;
v___y_2616_ = _res.v1;
}
if (v___y_2616_ == 0)
{
lean_dec(v___y_2615_);
return l_Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3(v_pu_2603_, v_f_2604_, v_value_2614_, v___y_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_);
}
else
{
lean_dec(v_value_2614_);
lean_dec_ref(v_f_2604_);
struct lean_results_1 _res = {v___y_2615_, v___y_2616_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2___boxed(lean_object* v_pu_2619_, lean_object* v_f_2620_, lean_object* v_decl_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
uint8_t v_pu_boxed_2629_; lean_object* v_res_2630_; 
v_pu_boxed_2629_ = lean_unbox(v_pu_2619_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(v_pu_boxed_2629_, v_f_2620_, v_decl_2621_, v___y_2622_, v___y_2623_, v___y_2624_, v___y_2625_, v___y_2626_, v___y_2627_);
v_res_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2630_, 0, _res.v0);
}
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v___y_2623_);
lean_dec(v___y_2622_);
return v_res_2630_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg(lean_object* v_f_2631_, lean_object* v_param_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_){
_start:
{
lean_object* v_type_2640_; 
v_type_2640_ = lean_ctor_get(v_param_2632_, 2);
lean_inc_ref(v_type_2640_);
lean_dec_ref(v_param_2632_);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2631_, v_type_2640_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg___boxed(lean_object* v_f_2643_, lean_object* v_param_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_){
_start:
{
lean_object* v_res_2652_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg(v_f_2643_, v_param_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v_res_2652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2652_, 0, _res.v0);
}
lean_dec(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2648_);
lean_dec_ref(v___y_2647_);
lean_dec(v___y_2646_);
lean_dec(v___y_2645_);
return v_res_2652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7(uint8_t v_pu_2653_, lean_object* v_f_2654_, lean_object* v_as_2655_, size_t v_i_2656_, size_t v_stop_2657_, lean_object* v_b_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_){
_start:
{
uint8_t v___x_2666_; 
v___x_2666_ = lean_usize_dec_eq(v_i_2656_, v_stop_2657_);
if (v___x_2666_ == 0)
{
lean_object* v___x_2667_; lean_object* v___y_2668_; uint8_t v___y_2669_; 
v___x_2667_ = lean_array_uget_borrowed(v_as_2655_, v_i_2656_);
lean_inc(v___x_2667_);
lean_inc_ref(v_f_2654_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg(v_f_2654_, v___x_2667_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_);
v___y_2668_ = _res.v0;
v___y_2669_ = _res.v1;
}
if (v___y_2669_ == 0)
{
size_t v___x_2670_; size_t v___x_2671_; 
v___x_2670_ = ((size_t)1ULL);
v___x_2671_ = lean_usize_add(v_i_2656_, v___x_2670_);
v_i_2656_ = v___x_2671_;
v_b_2658_ = v___y_2668_;
goto _start;
}
else
{
lean_dec_ref(v_f_2654_);
struct lean_results_1 _res = {v___y_2668_, v___y_2669_};
return _res;
}
}
else
{
uint8_t v_tag_2674_; 
lean_dec_ref(v_f_2654_);
v_tag_2674_ = 0;
struct lean_results_1 _res = {v_b_2658_, v_tag_2674_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7___boxed(lean_object* v_pu_2675_, lean_object* v_f_2676_, lean_object* v_as_2677_, lean_object* v_i_2678_, lean_object* v_stop_2679_, lean_object* v_b_2680_, lean_object* v___y_2681_, lean_object* v___y_2682_, lean_object* v___y_2683_, lean_object* v___y_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_){
_start:
{
uint8_t v_pu_boxed_2688_; size_t v_i_boxed_2689_; size_t v_stop_boxed_2690_; lean_object* v_res_2691_; 
v_pu_boxed_2688_ = lean_unbox(v_pu_2675_);
v_i_boxed_2689_ = lean_unbox_usize(v_i_2678_);
lean_dec(v_i_2678_);
v_stop_boxed_2690_ = lean_unbox_usize(v_stop_2679_);
lean_dec(v_stop_2679_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7(v_pu_boxed_2688_, v_f_2676_, v_as_2677_, v_i_boxed_2689_, v_stop_boxed_2690_, v_b_2680_, v___y_2681_, v___y_2682_, v___y_2683_, v___y_2684_, v___y_2685_, v___y_2686_);
v_res_2691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2691_, 0, _res.v0);
}
lean_dec(v___y_2686_);
lean_dec_ref(v___y_2685_);
lean_dec(v___y_2684_);
lean_dec_ref(v___y_2683_);
lean_dec(v___y_2682_);
lean_dec(v___y_2681_);
lean_dec_ref(v_as_2677_);
return v_res_2691_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0___boxed(lean_object* v_pu_2692_, lean_object* v_f_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_){
_start:
{
uint8_t v_pu_boxed_2702_; lean_object* v_res_2703_; 
v_pu_boxed_2702_ = lean_unbox(v_pu_2692_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0(v_pu_boxed_2702_, v_f_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_);
v_res_2703_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2703_, 0, _res.v0);
}
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec(v___y_2695_);
return v_res_2703_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10(uint8_t v_pu_2704_, lean_object* v_f_2705_, lean_object* v_as_2706_, size_t v_i_2707_, size_t v_stop_2708_, lean_object* v_b_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_){
_start:
{
uint8_t v___x_2717_; 
v___x_2717_ = lean_usize_dec_eq(v_i_2707_, v_stop_2708_);
if (v___x_2717_ == 0)
{
lean_object* v___x_2718_; lean_object* v___f_2719_; lean_object* v___x_2720_; lean_object* v___y_2721_; uint8_t v___y_2722_; 
v___x_2718_ = lean_box(v_pu_2704_);
lean_inc_ref(v_f_2705_);
v___f_2719_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0___boxed), 10, 2);
lean_closure_set(v___f_2719_, 0, v___x_2718_);
lean_closure_set(v___f_2719_, 1, v_f_2705_);
v___x_2720_ = lean_array_uget_borrowed(v_as_2706_, v_i_2707_);
lean_inc(v___x_2720_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg(v___x_2720_, v___f_2719_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
v___y_2721_ = _res.v0;
v___y_2722_ = _res.v1;
}
if (v___y_2722_ == 0)
{
size_t v___x_2723_; size_t v___x_2724_; 
v___x_2723_ = ((size_t)1ULL);
v___x_2724_ = lean_usize_add(v_i_2707_, v___x_2723_);
v_i_2707_ = v___x_2724_;
v_b_2709_ = v___y_2721_;
goto _start;
}
else
{
lean_dec_ref(v_f_2705_);
struct lean_results_1 _res = {v___y_2721_, v___y_2722_};
return _res;
}
}
else
{
uint8_t v_tag_2727_; 
lean_dec_ref(v_f_2705_);
v_tag_2727_ = 0;
struct lean_results_1 _res = {v_b_2709_, v_tag_2727_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(uint8_t v_pu_2728_, lean_object* v_f_2729_, lean_object* v_c_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_){
_start:
{
switch(lean_ptr_tag(v_c_2730_))
{
case 0:
{
lean_object* v_decl_2738_; lean_object* v_k_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v_decl_2738_ = lean_ctor_get(v_c_2730_, 0);
lean_inc_ref(v_decl_2738_);
v_k_2739_ = lean_ctor_get(v_c_2730_, 1);
lean_inc_ref(v_k_2739_);
lean_dec_ref_known(v_c_2730_, 2);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(v_pu_2728_, v_f_2729_, v_decl_2738_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
lean_dec(v___y_2740_);
v_c_2730_ = v_k_2739_;
goto _start;
}
else
{
lean_dec_ref(v_k_2739_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2740_, v___y_2741_};
return _res;
}
}
case 3:
{
lean_object* v_fvarId_2744_; lean_object* v_args_2745_; lean_object* v___x_2746_; 
v_fvarId_2744_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2744_);
v_args_2745_ = lean_ctor_get(v_c_2730_, 1);
lean_inc_ref(v_args_2745_);
lean_dec_ref_known(v_c_2730_, 2);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2746_ = lean_apply_8(v_f_2729_, v_fvarId_2744_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2746_) == 0)
{
lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; uint8_t v___x_2750_; 
lean_dec_ref_known(v___x_2746_, 1);
v___x_2747_ = lean_unsigned_to_nat(0u);
v___x_2748_ = lean_array_get_size(v_args_2745_);
v___x_2749_ = lean_box(0);
v___x_2750_ = lean_nat_dec_lt(v___x_2747_, v___x_2748_);
if (v___x_2750_ == 0)
{
uint8_t v_tag_2751_; 
lean_dec_ref(v_args_2745_);
lean_dec_ref(v_f_2729_);
v_tag_2751_ = 0;
struct lean_results_1 _res = {v___x_2749_, v_tag_2751_};
return _res;
}
else
{
size_t v___x_2752_; size_t v___x_2753_; lean_object* v___y_2754_; uint8_t v___y_2755_; 
v___x_2752_ = ((size_t)0ULL);
v___x_2753_ = lean_usize_of_nat(v___x_2748_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2728_, v_f_2729_, v_args_2745_, v___x_2752_, v___x_2753_, v___x_2749_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2754_ = _res.v0;
v___y_2755_ = _res.v1;
}
lean_dec_ref(v_args_2745_);
struct lean_results_1 _res = {v___y_2754_, v___y_2755_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2745_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2746_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2746_);
lean_dec_ref(v___x_2746_);
return _res;
}
}
case 4:
{
lean_object* v_cases_2756_; lean_object* v_resultType_2757_; lean_object* v_discr_2758_; lean_object* v_alts_2759_; lean_object* v___y_2760_; uint8_t v___y_2761_; 
v_cases_2756_ = lean_ctor_get(v_c_2730_, 0);
lean_inc_ref(v_cases_2756_);
lean_dec_ref_known(v_c_2730_, 1);
v_resultType_2757_ = lean_ctor_get(v_cases_2756_, 1);
lean_inc_ref(v_resultType_2757_);
v_discr_2758_ = lean_ctor_get(v_cases_2756_, 2);
lean_inc(v_discr_2758_);
v_alts_2759_ = lean_ctor_get(v_cases_2756_, 3);
lean_inc_ref(v_alts_2759_);
lean_dec_ref(v_cases_2756_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2729_, v_resultType_2757_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2760_ = _res.v0;
v___y_2761_ = _res.v1;
}
if (v___y_2761_ == 0)
{
lean_object* v___x_2762_; 
lean_dec(v___y_2760_);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2762_ = lean_apply_8(v_f_2729_, v_discr_2758_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2762_) == 0)
{
lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; uint8_t v___x_2766_; 
lean_dec_ref_known(v___x_2762_, 1);
v___x_2763_ = lean_unsigned_to_nat(0u);
v___x_2764_ = lean_array_get_size(v_alts_2759_);
v___x_2765_ = lean_box(0);
v___x_2766_ = lean_nat_dec_lt(v___x_2763_, v___x_2764_);
if (v___x_2766_ == 0)
{
uint8_t v_tag_2767_; 
lean_dec_ref(v_alts_2759_);
lean_dec_ref(v_f_2729_);
v_tag_2767_ = 0;
struct lean_results_1 _res = {v___x_2765_, v_tag_2767_};
return _res;
}
else
{
size_t v___x_2768_; size_t v___x_2769_; lean_object* v___y_2770_; uint8_t v___y_2771_; 
v___x_2768_ = ((size_t)0ULL);
v___x_2769_ = lean_usize_of_nat(v___x_2764_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10(v_pu_2728_, v_f_2729_, v_alts_2759_, v___x_2768_, v___x_2769_, v___x_2765_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2770_ = _res.v0;
v___y_2771_ = _res.v1;
}
lean_dec_ref(v_alts_2759_);
struct lean_results_1 _res = {v___y_2770_, v___y_2771_};
return _res;
}
}
else
{
lean_dec_ref(v_alts_2759_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2762_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2762_);
lean_dec_ref(v___x_2762_);
return _res;
}
}
else
{
lean_dec_ref(v_alts_2759_);
lean_dec(v_discr_2758_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2760_, v___y_2761_};
return _res;
}
}
case 5:
{
lean_object* v_fvarId_2772_; lean_object* v___x_2773_; 
v_fvarId_2772_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2772_);
lean_dec_ref_known(v_c_2730_, 1);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2773_ = lean_apply_8(v_f_2729_, v_fvarId_2772_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2773_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2773_);
lean_dec_ref(v___x_2773_);
return _res;
}
case 6:
{
lean_object* v_type_2774_; 
v_type_2774_ = lean_ctor_get(v_c_2730_, 0);
lean_inc_ref(v_type_2774_);
lean_dec_ref_known(v_c_2730_, 1);
return l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2729_, v_type_2774_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
}
case 7:
{
lean_object* v_fvarId_2777_; lean_object* v_y_2778_; lean_object* v_k_2779_; lean_object* v___x_2780_; 
v_fvarId_2777_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2777_);
v_y_2778_ = lean_ctor_get(v_c_2730_, 2);
lean_inc(v_y_2778_);
v_k_2779_ = lean_ctor_get(v_c_2730_, 3);
lean_inc_ref(v_k_2779_);
lean_dec_ref_known(v_c_2730_, 4);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2780_ = lean_apply_8(v_f_2729_, v_fvarId_2777_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2780_) == 0)
{
lean_object* v___y_2781_; uint8_t v___y_2782_; 
lean_dec_ref_known(v___x_2780_, 1);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v_f_2729_, v_y_2778_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
if (v___y_2782_ == 0)
{
lean_dec(v___y_2781_);
v_c_2730_ = v_k_2779_;
goto _start;
}
else
{
lean_dec_ref(v_k_2779_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2781_, v___y_2782_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2779_);
lean_dec(v_y_2778_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2780_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2780_);
lean_dec_ref(v___x_2780_);
return _res;
}
}
case 8:
{
lean_object* v_fvarId_2785_; lean_object* v_y_2786_; lean_object* v_k_2787_; lean_object* v___x_2788_; 
v_fvarId_2785_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2785_);
v_y_2786_ = lean_ctor_get(v_c_2730_, 2);
lean_inc(v_y_2786_);
v_k_2787_ = lean_ctor_get(v_c_2730_, 3);
lean_inc_ref(v_k_2787_);
lean_dec_ref_known(v_c_2730_, 4);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2788_ = lean_apply_8(v_f_2729_, v_fvarId_2785_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2788_) == 0)
{
lean_object* v___x_2789_; 
lean_dec_ref_known(v___x_2788_, 1);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2789_ = lean_apply_8(v_f_2729_, v_y_2786_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2789_) == 0)
{
lean_dec_ref_known(v___x_2789_, 1);
v_c_2730_ = v_k_2787_;
goto _start;
}
else
{
lean_dec_ref(v_k_2787_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2789_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2789_);
lean_dec_ref(v___x_2789_);
return _res;
}
}
else
{
lean_dec_ref(v_k_2787_);
lean_dec(v_y_2786_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2788_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2788_);
lean_dec_ref(v___x_2788_);
return _res;
}
}
case 9:
{
lean_object* v_fvarId_2792_; lean_object* v_y_2793_; lean_object* v_ty_2794_; lean_object* v_k_2795_; lean_object* v___x_2796_; 
v_fvarId_2792_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2792_);
v_y_2793_ = lean_ctor_get(v_c_2730_, 3);
lean_inc(v_y_2793_);
v_ty_2794_ = lean_ctor_get(v_c_2730_, 4);
lean_inc_ref(v_ty_2794_);
v_k_2795_ = lean_ctor_get(v_c_2730_, 5);
lean_inc_ref(v_k_2795_);
lean_dec_ref_known(v_c_2730_, 6);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2796_ = lean_apply_8(v_f_2729_, v_fvarId_2792_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2796_) == 0)
{
lean_object* v___x_2797_; 
lean_dec_ref_known(v___x_2796_, 1);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2797_ = lean_apply_8(v_f_2729_, v_y_2793_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2797_) == 0)
{
lean_object* v___y_2798_; uint8_t v___y_2799_; 
lean_dec_ref_known(v___x_2797_, 1);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2729_, v_ty_2794_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_dec(v___y_2798_);
v_c_2730_ = v_k_2795_;
goto _start;
}
else
{
lean_dec_ref(v_k_2795_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2798_, v___y_2799_};
return _res;
}
}
else
{
lean_dec_ref(v_k_2795_);
lean_dec_ref(v_ty_2794_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2797_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2797_);
lean_dec_ref(v___x_2797_);
return _res;
}
}
else
{
lean_dec_ref(v_k_2795_);
lean_dec_ref(v_ty_2794_);
lean_dec(v_y_2793_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2796_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2796_);
lean_dec_ref(v___x_2796_);
return _res;
}
}
case 10:
{
lean_object* v_fvarId_2802_; lean_object* v_k_2803_; lean_object* v___x_2804_; 
v_fvarId_2802_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2802_);
v_k_2803_ = lean_ctor_get(v_c_2730_, 2);
lean_inc_ref(v_k_2803_);
lean_dec_ref_known(v_c_2730_, 3);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2804_ = lean_apply_8(v_f_2729_, v_fvarId_2802_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2804_) == 0)
{
lean_dec_ref_known(v___x_2804_, 1);
v_c_2730_ = v_k_2803_;
goto _start;
}
else
{
lean_dec_ref(v_k_2803_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2804_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2804_);
lean_dec_ref(v___x_2804_);
return _res;
}
}
case 11:
{
lean_object* v_fvarId_2807_; lean_object* v_k_2808_; lean_object* v___x_2809_; 
v_fvarId_2807_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2807_);
v_k_2808_ = lean_ctor_get(v_c_2730_, 2);
lean_inc_ref(v_k_2808_);
lean_dec_ref_known(v_c_2730_, 3);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2809_ = lean_apply_8(v_f_2729_, v_fvarId_2807_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2809_) == 0)
{
lean_dec_ref_known(v___x_2809_, 1);
v_c_2730_ = v_k_2808_;
goto _start;
}
else
{
lean_dec_ref(v_k_2808_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2809_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2809_);
lean_dec_ref(v___x_2809_);
return _res;
}
}
case 12:
{
lean_object* v_fvarId_2812_; lean_object* v_k_2813_; lean_object* v___x_2814_; 
v_fvarId_2812_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2812_);
v_k_2813_ = lean_ctor_get(v_c_2730_, 3);
lean_inc_ref(v_k_2813_);
lean_dec_ref_known(v_c_2730_, 4);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2814_ = lean_apply_8(v_f_2729_, v_fvarId_2812_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2814_) == 0)
{
lean_dec_ref_known(v___x_2814_, 1);
v_c_2730_ = v_k_2813_;
goto _start;
}
else
{
lean_dec_ref(v_k_2813_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2814_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2814_);
lean_dec_ref(v___x_2814_);
return _res;
}
}
case 13:
{
lean_object* v_fvarId_2817_; lean_object* v_k_2818_; lean_object* v___x_2819_; 
v_fvarId_2817_ = lean_ctor_get(v_c_2730_, 0);
lean_inc(v_fvarId_2817_);
v_k_2818_ = lean_ctor_get(v_c_2730_, 1);
lean_inc_ref(v_k_2818_);
lean_dec_ref_known(v_c_2730_, 2);
lean_inc_ref(v_f_2729_);
lean_inc(v___y_2736_);
lean_inc_ref(v___y_2735_);
lean_inc(v___y_2734_);
lean_inc_ref(v___y_2733_);
lean_inc(v___y_2732_);
lean_inc(v___y_2731_);
v___x_2819_ = lean_apply_8(v_f_2729_, v_fvarId_2817_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_, lean_box(0));
if (lean_ptr_tag(v___x_2819_) == 0)
{
lean_dec_ref_known(v___x_2819_, 1);
v_c_2730_ = v_k_2818_;
goto _start;
}
else
{
lean_dec_ref(v_k_2818_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2819_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2819_);
lean_dec_ref(v___x_2819_);
return _res;
}
}
case 14:
{
lean_object* v_args_2822_; lean_object* v_k_2823_; lean_object* v___x_2824_; lean_object* v___x_2825_; uint8_t v___x_2826_; 
v_args_2822_ = lean_ctor_get(v_c_2730_, 2);
lean_inc_ref(v_args_2822_);
v_k_2823_ = lean_ctor_get(v_c_2730_, 3);
lean_inc_ref(v_k_2823_);
lean_dec_ref_known(v_c_2730_, 4);
v___x_2824_ = lean_unsigned_to_nat(0u);
v___x_2825_ = lean_array_get_size(v_args_2822_);
v___x_2826_ = lean_nat_dec_lt(v___x_2824_, v___x_2825_);
if (v___x_2826_ == 0)
{
lean_dec_ref(v_args_2822_);
v_c_2730_ = v_k_2823_;
goto _start;
}
else
{
lean_object* v___x_2829_; size_t v___x_2830_; size_t v___x_2831_; lean_object* v___y_2832_; uint8_t v___y_2833_; 
v___x_2829_ = lean_box(0);
v___x_2830_ = ((size_t)0ULL);
v___x_2831_ = lean_usize_of_nat(v___x_2825_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2728_, v_f_2729_, v_args_2822_, v___x_2830_, v___x_2831_, v___x_2829_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2832_ = _res.v0;
v___y_2833_ = _res.v1;
}
lean_dec_ref(v_args_2822_);
if (v___y_2833_ == 0)
{
lean_dec(v___y_2832_);
v_c_2730_ = v_k_2823_;
goto _start;
}
else
{
lean_dec_ref(v_k_2823_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2832_, v___y_2833_};
return _res;
}
}
}
case 15:
{
lean_object* v_args_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; 
v_args_2836_ = lean_ctor_get(v_c_2730_, 0);
lean_inc_ref(v_args_2836_);
lean_dec_ref_known(v_c_2730_, 1);
v___x_2837_ = lean_unsigned_to_nat(0u);
v___x_2838_ = lean_array_get_size(v_args_2836_);
v___x_2839_ = lean_box(0);
v___x_2840_ = lean_nat_dec_lt(v___x_2837_, v___x_2838_);
if (v___x_2840_ == 0)
{
uint8_t v_tag_2841_; 
lean_dec_ref(v_args_2836_);
lean_dec_ref(v_f_2729_);
v_tag_2841_ = 0;
struct lean_results_1 _res = {v___x_2839_, v_tag_2841_};
return _res;
}
else
{
size_t v___x_2842_; size_t v___x_2843_; lean_object* v___y_2844_; uint8_t v___y_2845_; 
v___x_2842_ = ((size_t)0ULL);
v___x_2843_ = lean_usize_of_nat(v___x_2838_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_LetValue_forFVarM___at___00Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2_spec__3_spec__5(v_pu_2728_, v_f_2729_, v_args_2836_, v___x_2842_, v___x_2843_, v___x_2839_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2844_ = _res.v0;
v___y_2845_ = _res.v1;
}
lean_dec_ref(v_args_2836_);
struct lean_results_1 _res = {v___y_2844_, v___y_2845_};
return _res;
}
}
default: 
{
lean_object* v_decl_2846_; lean_object* v_k_2847_; lean_object* v_params_2848_; lean_object* v_type_2849_; lean_object* v_value_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; uint8_t v___x_2853_; 
v_decl_2846_ = lean_ctor_get(v_c_2730_, 0);
lean_inc_ref(v_decl_2846_);
v_k_2847_ = lean_ctor_get(v_c_2730_, 1);
lean_inc_ref(v_k_2847_);
lean_dec_ref(v_c_2730_);
v_params_2848_ = lean_ctor_get(v_decl_2846_, 2);
lean_inc_ref(v_params_2848_);
v_type_2849_ = lean_ctor_get(v_decl_2846_, 3);
lean_inc_ref(v_type_2849_);
v_value_2850_ = lean_ctor_get(v_decl_2846_, 4);
lean_inc_ref(v_value_2850_);
lean_dec_ref(v_decl_2846_);
v___x_2851_ = lean_unsigned_to_nat(0u);
v___x_2852_ = lean_array_get_size(v_params_2848_);
v___x_2853_ = lean_nat_dec_lt(v___x_2851_, v___x_2852_);
if (v___x_2853_ == 0)
{
lean_object* v___y_2854_; uint8_t v___y_2855_; 
lean_dec_ref(v_params_2848_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2729_, v_type_2849_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2854_ = _res.v0;
v___y_2855_ = _res.v1;
}
if (v___y_2855_ == 0)
{
lean_object* v___y_2856_; uint8_t v___y_2857_; 
lean_dec(v___y_2854_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_2728_, v_f_2729_, v_value_2850_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
if (v___y_2857_ == 0)
{
lean_dec(v___y_2856_);
v_c_2730_ = v_k_2847_;
goto _start;
}
else
{
lean_dec_ref(v_k_2847_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2856_, v___y_2857_};
return _res;
}
}
else
{
lean_dec_ref(v_value_2850_);
lean_dec_ref(v_k_2847_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2854_, v___y_2855_};
return _res;
}
}
else
{
lean_object* v___x_2860_; size_t v___x_2861_; size_t v___x_2862_; lean_object* v___y_2863_; uint8_t v___y_2864_; 
v___x_2860_ = lean_box(0);
v___x_2861_ = ((size_t)0ULL);
v___x_2862_ = lean_usize_of_nat(v___x_2852_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7(v_pu_2728_, v_f_2729_, v_params_2848_, v___x_2861_, v___x_2862_, v___x_2860_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
lean_dec_ref(v_params_2848_);
if (v___y_2864_ == 0)
{
lean_object* v___y_2865_; uint8_t v___y_2866_; 
lean_dec(v___y_2863_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2729_, v_type_2849_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
lean_object* v___y_2867_; uint8_t v___y_2868_; 
lean_dec(v___y_2865_);
lean_inc_ref(v_f_2729_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_2728_, v_f_2729_, v_value_2850_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v___y_2867_ = _res.v0;
v___y_2868_ = _res.v1;
}
if (v___y_2868_ == 0)
{
lean_dec(v___y_2867_);
v_c_2730_ = v_k_2847_;
goto _start;
}
else
{
lean_dec_ref(v_k_2847_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2867_, v___y_2868_};
return _res;
}
}
else
{
lean_dec_ref(v_value_2850_);
lean_dec_ref(v_k_2847_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2865_, v___y_2866_};
return _res;
}
}
else
{
lean_dec_ref(v_value_2850_);
lean_dec_ref(v_type_2849_);
lean_dec_ref(v_k_2847_);
lean_dec_ref(v_f_2729_);
struct lean_results_1 _res = {v___y_2863_, v___y_2864_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___lam__0(uint8_t v_pu_2871_, lean_object* v_f_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_){
_start:
{
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_2871_, v_f_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10___boxed(lean_object* v_pu_2883_, lean_object* v_f_2884_, lean_object* v_as_2885_, lean_object* v_i_2886_, lean_object* v_stop_2887_, lean_object* v_b_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_){
_start:
{
uint8_t v_pu_boxed_2896_; size_t v_i_boxed_2897_; size_t v_stop_boxed_2898_; lean_object* v_res_2899_; 
v_pu_boxed_2896_ = lean_unbox(v_pu_2883_);
v_i_boxed_2897_ = lean_unbox_usize(v_i_2886_);
lean_dec(v_i_2886_);
v_stop_boxed_2898_ = lean_unbox_usize(v_stop_2887_);
lean_dec(v_stop_2887_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__10(v_pu_boxed_2896_, v_f_2884_, v_as_2885_, v_i_boxed_2897_, v_stop_boxed_2898_, v_b_2888_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_);
v_res_2899_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2899_, 0, _res.v0);
}
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec(v___y_2889_);
lean_dec_ref(v_as_2885_);
return v_res_2899_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6___boxed(lean_object* v_pu_2900_, lean_object* v_f_2901_, lean_object* v_c_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_){
_start:
{
uint8_t v_pu_boxed_2910_; lean_object* v_res_2911_; 
v_pu_boxed_2910_ = lean_unbox(v_pu_2900_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_boxed_2910_, v_f_2901_, v_c_2902_, v___y_2903_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, v___y_2908_);
v_res_2911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2911_, 0, _res.v0);
}
lean_dec(v___y_2908_);
lean_dec_ref(v___y_2907_);
lean_dec(v___y_2906_);
lean_dec_ref(v___y_2905_);
lean_dec(v___y_2904_);
lean_dec(v___y_2903_);
return v_res_2911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(uint8_t v_pu_2912_, lean_object* v_f_2913_, lean_object* v_decl_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_, lean_object* v___y_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
lean_object* v_params_2922_; lean_object* v_type_2923_; lean_object* v_value_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; uint8_t v___x_2927_; 
v_params_2922_ = lean_ctor_get(v_decl_2914_, 2);
lean_inc_ref(v_params_2922_);
v_type_2923_ = lean_ctor_get(v_decl_2914_, 3);
lean_inc_ref(v_type_2923_);
v_value_2924_ = lean_ctor_get(v_decl_2914_, 4);
lean_inc_ref(v_value_2924_);
lean_dec_ref(v_decl_2914_);
v___x_2925_ = lean_unsigned_to_nat(0u);
v___x_2926_ = lean_array_get_size(v_params_2922_);
v___x_2927_ = lean_nat_dec_lt(v___x_2925_, v___x_2926_);
if (v___x_2927_ == 0)
{
lean_object* v___y_2928_; uint8_t v___y_2929_; 
lean_dec_ref(v_params_2922_);
lean_inc_ref(v_f_2913_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2913_, v_type_2923_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
if (v___y_2929_ == 0)
{
lean_dec(v___y_2928_);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_2912_, v_f_2913_, v_value_2924_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
}
else
{
lean_dec_ref(v_value_2924_);
lean_dec_ref(v_f_2913_);
struct lean_results_1 _res = {v___y_2928_, v___y_2929_};
return _res;
}
}
else
{
lean_object* v___x_2932_; size_t v___x_2933_; size_t v___x_2934_; lean_object* v___y_2935_; uint8_t v___y_2936_; 
v___x_2932_ = lean_box(0);
v___x_2933_ = ((size_t)0ULL);
v___x_2934_ = lean_usize_of_nat(v___x_2926_);
lean_inc_ref(v_f_2913_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__7(v_pu_2912_, v_f_2913_, v_params_2922_, v___x_2933_, v___x_2934_, v___x_2932_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2935_ = _res.v0;
v___y_2936_ = _res.v1;
}
lean_dec_ref(v_params_2922_);
if (v___y_2936_ == 0)
{
lean_object* v___y_2937_; uint8_t v___y_2938_; 
lean_dec(v___y_2935_);
lean_inc_ref(v_f_2913_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v_f_2913_, v_type_2923_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
v___y_2937_ = _res.v0;
v___y_2938_ = _res.v1;
}
if (v___y_2938_ == 0)
{
lean_dec(v___y_2937_);
return l_Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6(v_pu_2912_, v_f_2913_, v_value_2924_, v___y_2915_, v___y_2916_, v___y_2917_, v___y_2918_, v___y_2919_, v___y_2920_);
}
else
{
lean_dec_ref(v_value_2924_);
lean_dec_ref(v_f_2913_);
struct lean_results_1 _res = {v___y_2937_, v___y_2938_};
return _res;
}
}
else
{
lean_dec_ref(v_value_2924_);
lean_dec_ref(v_type_2923_);
lean_dec_ref(v_f_2913_);
struct lean_results_1 _res = {v___y_2935_, v___y_2936_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3___boxed(lean_object* v_pu_2941_, lean_object* v_f_2942_, lean_object* v_decl_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
uint8_t v_pu_boxed_2951_; lean_object* v_res_2952_; 
v_pu_boxed_2951_ = lean_unbox(v_pu_2941_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(v_pu_boxed_2951_, v_f_2942_, v_decl_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_, v___y_2949_);
v_res_2952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2952_, 0, _res.v0);
}
lean_dec(v___y_2949_);
lean_dec_ref(v___y_2948_);
lean_dec(v___y_2947_);
lean_dec_ref(v___y_2946_);
lean_dec(v___y_2945_);
lean_dec(v___y_2944_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0_spec__1(lean_object* v_msg_2953_){
_start:
{
lean_object* v___x_2954_; lean_object* v___x_2955_; 
v___x_2954_ = lean_box(0);
v___x_2955_ = lean_panic_fn_borrowed(v___x_2954_, v_msg_2953_);
return v___x_2955_;
}
}
static lean_object* _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2959_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__2));
v___x_2960_ = lean_unsigned_to_nat(11u);
v___x_2961_ = lean_unsigned_to_nat(163u);
v___x_2962_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__1));
v___x_2963_ = ((lean_object*)(l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__0));
v___x_2964_ = l_mkPanicMessageWithDecl(v___x_2963_, v___x_2962_, v___x_2961_, v___x_2960_, v___x_2959_);
return v___x_2964_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0(lean_object* v_a_2965_, lean_object* v_x_2966_){
_start:
{
if (!lean_is_scalar(v_x_2966_))
{
lean_object* v_key_2969_; lean_object* v_value_2970_; lean_object* v_tail_2971_; uint8_t v___x_2972_; 
v_key_2969_ = lean_ctor_get(v_x_2966_, 0);
v_value_2970_ = lean_ctor_get(v_x_2966_, 1);
v_tail_2971_ = lean_ctor_get(v_x_2966_, 2);
v___x_2972_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_key_2969_, v_a_2965_);
if (v___x_2972_ == 0)
{
v_x_2966_ = v_tail_2971_;
goto _start;
}
else
{
lean_inc(v_value_2970_);
return v_value_2970_;
}
}
else
{
lean_object* v___x_2967_; lean_object* v___x_2968_; 
v___x_2967_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3);
v___x_2968_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0_spec__1(v___x_2967_);
return v___x_2968_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___boxed(lean_object* v_a_2974_, lean_object* v_x_2975_){
_start:
{
lean_object* v_res_2976_; 
v_res_2976_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0(v_a_2974_, v_x_2975_);
lean_dec(v_x_2975_);
lean_dec(v_a_2974_);
return v_res_2976_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(lean_object* v_m_2977_, lean_object* v_a_2978_){
_start:
{
lean_object* v_buckets_2979_; lean_object* v___x_2980_; uint64_t v___x_2981_; uint64_t v___x_2982_; uint64_t v___x_2983_; uint64_t v_fold_2984_; uint64_t v___x_2985_; uint64_t v___x_2986_; uint64_t v___x_2987_; size_t v___x_2988_; size_t v___x_2989_; size_t v___x_2990_; size_t v___x_2991_; size_t v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; 
v_buckets_2979_ = lean_ctor_get(v_m_2977_, 1);
v___x_2980_ = lean_array_get_size(v_buckets_2979_);
v___x_2981_ = l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision_hash(v_a_2978_);
v___x_2982_ = 32ULL;
v___x_2983_ = lean_uint64_shift_right(v___x_2981_, v___x_2982_);
v_fold_2984_ = lean_uint64_xor(v___x_2981_, v___x_2983_);
v___x_2985_ = 16ULL;
v___x_2986_ = lean_uint64_shift_right(v_fold_2984_, v___x_2985_);
v___x_2987_ = lean_uint64_xor(v_fold_2984_, v___x_2986_);
v___x_2988_ = lean_uint64_to_usize(v___x_2987_);
v___x_2989_ = lean_usize_of_nat(v___x_2980_);
v___x_2990_ = ((size_t)1ULL);
v___x_2991_ = lean_usize_sub(v___x_2989_, v___x_2990_);
v___x_2992_ = lean_usize_land(v___x_2988_, v___x_2991_);
v___x_2993_ = lean_array_uget_borrowed(v_buckets_2979_, v___x_2992_);
v___x_2994_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0(v_a_2978_, v___x_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0___boxed(lean_object* v_m_2995_, lean_object* v_a_2996_){
_start:
{
lean_object* v_res_2997_; 
v_res_2997_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(v_m_2995_, v_a_2996_);
lean_dec(v_a_2996_);
lean_dec_ref(v_m_2995_);
return v_res_2997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5(lean_object* v_as_2999_, size_t v_i_3000_, size_t v_stop_3001_, lean_object* v_b_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_){
_start:
{
uint8_t v___x_3010_; 
v___x_3010_ = lean_usize_dec_eq(v_i_3000_, v_stop_3001_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___y_3013_; uint8_t v___y_3014_; 
v___x_3011_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___closed__0));
v___x_3012_ = lean_array_uget_borrowed(v_as_2999_, v_i_3000_);
lean_inc(v___x_3012_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v___x_3011_, v___x_3012_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_);
v___y_3013_ = _res.v0;
v___y_3014_ = _res.v1;
}
if (v___y_3014_ == 0)
{
size_t v___x_3015_; size_t v___x_3016_; 
v___x_3015_ = ((size_t)1ULL);
v___x_3016_ = lean_usize_add(v_i_3000_, v___x_3015_);
v_i_3000_ = v___x_3016_;
v_b_3002_ = v___y_3013_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3013_, v___y_3014_};
return _res;
}
}
else
{
uint8_t v_tag_3019_; 
v_tag_3019_ = 0;
struct lean_results_1 _res = {v_b_3002_, v_tag_3019_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___boxed(lean_object* v_as_3020_, lean_object* v_i_3021_, lean_object* v_stop_3022_, lean_object* v_b_3023_, lean_object* v___y_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_){
_start:
{
size_t v_i_boxed_3031_; size_t v_stop_boxed_3032_; lean_object* v_res_3033_; 
v_i_boxed_3031_ = lean_unbox_usize(v_i_3021_);
lean_dec(v_i_3021_);
v_stop_boxed_3032_ = lean_unbox_usize(v_stop_3022_);
lean_dec(v_stop_3022_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5(v_as_3020_, v_i_boxed_3031_, v_stop_boxed_3032_, v_b_3023_, v___y_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_, v___y_3029_);
v_res_3033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3033_, 0, _res.v0);
}
lean_dec(v___y_3029_);
lean_dec_ref(v___y_3028_);
lean_dec(v___y_3027_);
lean_dec_ref(v___y_3026_);
lean_dec(v___y_3025_);
lean_dec(v___y_3024_);
lean_dec_ref(v_as_3020_);
return v_res_3033_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_dontFloat(lean_object* v_decl_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_){
_start:
{
lean_object* v___y_3061_; uint8_t v___x_3062_; lean_object* v___x_3063_; 
v___x_3062_ = 0;
v___x_3063_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5___closed__0));
switch(lean_ptr_tag(v_decl_3034_))
{
case 0:
{
lean_object* v_decl_3064_; lean_object* v___x_3065_; 
v_decl_3064_ = lean_ctor_get(v_decl_3034_, 0);
lean_inc_ref(v_decl_3064_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(v___x_3062_, v___x_3063_, v_decl_3064_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3065_, 0, _res.v0);
}
v___y_3061_ = v___x_3065_;
goto v___jp_3060_;
}
case 1:
{
lean_object* v_decl_3066_; lean_object* v___x_3067_; 
v_decl_3066_ = lean_ctor_get(v_decl_3034_, 0);
lean_inc_ref(v_decl_3066_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(v___x_3062_, v___x_3063_, v_decl_3066_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3067_, 0, _res.v0);
}
v___y_3061_ = v___x_3067_;
goto v___jp_3060_;
}
case 2:
{
lean_object* v_decl_3068_; lean_object* v___x_3069_; 
v_decl_3068_ = lean_ctor_get(v_decl_3034_, 0);
lean_inc_ref(v_decl_3068_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(v___x_3062_, v___x_3063_, v_decl_3068_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3069_, 0, _res.v0);
}
v___y_3061_ = v___x_3069_;
goto v___jp_3060_;
}
case 3:
{
lean_object* v_fvarId_3070_; lean_object* v_y_3071_; lean_object* v___y_3072_; uint8_t v___y_3073_; lean_object* v___x_3074_; 
v_fvarId_3070_ = lean_ctor_get(v_decl_3034_, 0);
v_y_3071_ = lean_ctor_get(v_decl_3034_, 2);
lean_inc(v_fvarId_3070_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvarId_3070_, v_a_3035_);
v___y_3072_ = _res.v0;
v___y_3073_ = _res.v1;
}
lean_dec(v___y_3072_);
lean_inc(v_y_3071_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v___x_3063_, v_y_3071_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3074_, 0, _res.v0);
}
v___y_3061_ = v___x_3074_;
goto v___jp_3060_;
}
case 4:
{
lean_object* v_fvarId_3075_; lean_object* v_y_3076_; lean_object* v___y_3077_; uint8_t v___y_3078_; lean_object* v___x_3079_; 
v_fvarId_3075_ = lean_ctor_get(v_decl_3034_, 0);
v_y_3076_ = lean_ctor_get(v_decl_3034_, 2);
lean_inc(v_fvarId_3075_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvarId_3075_, v_a_3035_);
v___y_3077_ = _res.v0;
v___y_3078_ = _res.v1;
}
lean_dec(v___y_3077_);
lean_inc(v_y_3076_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_y_3076_, v_a_3035_);
v___x_3079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3079_, 0, _res.v0);
}
v___y_3061_ = v___x_3079_;
goto v___jp_3060_;
}
case 5:
{
lean_object* v_fvarId_3080_; lean_object* v_y_3081_; lean_object* v_ty_3082_; lean_object* v___y_3083_; uint8_t v___y_3084_; lean_object* v___y_3085_; uint8_t v___y_3086_; lean_object* v___x_3087_; 
v_fvarId_3080_ = lean_ctor_get(v_decl_3034_, 0);
v_y_3081_ = lean_ctor_get(v_decl_3034_, 3);
v_ty_3082_ = lean_ctor_get(v_decl_3034_, 4);
lean_inc(v_fvarId_3080_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvarId_3080_, v_a_3035_);
v___y_3083_ = _res.v0;
v___y_3084_ = _res.v1;
}
lean_dec(v___y_3083_);
lean_inc(v_y_3081_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_y_3081_, v_a_3035_);
v___y_3085_ = _res.v0;
v___y_3086_ = _res.v1;
}
lean_dec(v___y_3085_);
lean_inc_ref(v_ty_3082_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v___x_3063_, v_ty_3082_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3087_, 0, _res.v0);
}
v___y_3061_ = v___x_3087_;
goto v___jp_3060_;
}
case 10:
{
lean_object* v_args_3088_; lean_object* v___x_3089_; lean_object* v___x_3090_; uint8_t v___x_3091_; 
v_args_3088_ = lean_ctor_get(v_decl_3034_, 2);
v___x_3089_ = lean_unsigned_to_nat(0u);
v___x_3090_ = lean_array_get_size(v_args_3088_);
v___x_3091_ = lean_nat_dec_lt(v___x_3089_, v___x_3090_);
if (v___x_3091_ == 0)
{
goto v___jp_3042_;
}
else
{
lean_object* v___x_3092_; size_t v___x_3093_; size_t v___x_3094_; lean_object* v___x_3095_; 
v___x_3092_ = lean_box(0);
v___x_3093_ = ((size_t)0ULL);
v___x_3094_ = lean_usize_of_nat(v___x_3090_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__5(v_args_3088_, v___x_3093_, v___x_3094_, v___x_3092_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v___x_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3095_, 0, _res.v0);
}
v___y_3061_ = v___x_3095_;
goto v___jp_3060_;
}
}
default: 
{
lean_object* v_fvarId_3096_; lean_object* v___x_3097_; 
v_fvarId_3096_ = lean_ctor_get(v_decl_3034_, 0);
lean_inc(v_fvarId_3096_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_dontFloat_goFVar___redArg(v_fvarId_3096_, v_a_3035_);
v___x_3097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3097_, 0, _res.v0);
}
v___y_3061_ = v___x_3097_;
goto v___jp_3060_;
}
}
v___jp_3042_:
{
lean_object* v___x_3043_; lean_object* v_decision_3044_; lean_object* v_newArms_3045_; lean_object* v___x_3047_; uint8_t v_isShared_3048_; uint8_t v_isSharedCheck_3059_; 
v___x_3043_ = lean_st_ref_take(v_a_3035_);
v_decision_3044_ = lean_ctor_get(v___x_3043_, 0);
v_newArms_3045_ = lean_ctor_get(v___x_3043_, 1);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_3043_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3047_ = v___x_3043_;
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
else
{
lean_inc(v_newArms_3045_);
lean_inc(v_decision_3044_);
lean_dec(v___x_3043_);
v___x_3047_ = lean_box(0);
v_isShared_3048_ = v_isSharedCheck_3059_;
goto v_resetjp_3046_;
}
v_resetjp_3046_:
{
lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3055_; 
v___x_3049_ = lean_box(0);
v___x_3050_ = lean_box(2);
v___x_3051_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(v_newArms_3045_, v___x_3050_);
v___x_3052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3052_, 0, v_decl_3034_);
lean_ctor_set(v___x_3052_, 1, v___x_3051_);
v___x_3053_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(v_newArms_3045_, v___x_3050_, v___x_3052_);
if (v_isShared_3048_ == 0)
{
lean_ctor_set(v___x_3047_, 1, v___x_3053_);
v___x_3055_ = v___x_3047_;
goto v_reusejp_3054_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_decision_3044_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v___x_3053_);
v___x_3055_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3054_;
}
v_reusejp_3054_:
{
lean_object* v___x_3056_; uint8_t v_tag_3057_; 
v___x_3056_ = lean_st_ref_put(v_a_3035_, v___x_3055_);
v_tag_3057_ = 0;
struct lean_results_1 _res = {v___x_3049_, v_tag_3057_};
return _res;
}
}
}
v___jp_3060_:
{
if (lean_ptr_tag(v___y_3061_) == 0)
{
lean_dec_ref_known(v___y_3061_, 1);
goto v___jp_3042_;
}
else
{
lean_dec_ref(v_decl_3034_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3061_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3061_);
lean_dec_ref(v___y_3061_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_dontFloat___boxed(lean_object* v_decl_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_){
_start:
{
lean_object* v_res_3106_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_dontFloat(v_decl_3098_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_);
v_res_3106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3106_, 0, _res.v0);
}
lean_dec(v_a_3104_);
lean_dec_ref(v_a_3103_);
lean_dec(v_a_3102_);
lean_dec_ref(v_a_3101_);
lean_dec(v_a_3100_);
lean_dec(v_a_3099_);
return v_res_3106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1(uint8_t v_pu_3107_, lean_object* v_f_3108_, lean_object* v_arg_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
return l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v_f_3108_, v_arg_3109_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___boxed(lean_object* v_pu_3119_, lean_object* v_f_3120_, lean_object* v_arg_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_){
_start:
{
uint8_t v_pu_boxed_3129_; lean_object* v_res_3130_; 
v_pu_boxed_3129_ = lean_unbox(v_pu_3119_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1(v_pu_boxed_3129_, v_f_3120_, v_arg_3121_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_, v___y_3127_);
v_res_3130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3130_, 0, _res.v0);
}
lean_dec(v___y_3127_);
lean_dec_ref(v___y_3126_);
lean_dec(v___y_3125_);
lean_dec_ref(v___y_3124_);
lean_dec(v___y_3123_);
lean_dec(v___y_3122_);
return v_res_3130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5(uint8_t v_pu_3131_, lean_object* v_f_3132_, lean_object* v_param_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_, lean_object* v___y_3138_, lean_object* v___y_3139_){
_start:
{
return l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___redArg(v_f_3132_, v_param_3133_, v___y_3134_, v___y_3135_, v___y_3136_, v___y_3137_, v___y_3138_, v___y_3139_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5___boxed(lean_object* v_pu_3143_, lean_object* v_f_3144_, lean_object* v_param_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_){
_start:
{
uint8_t v_pu_boxed_3153_; lean_object* v_res_3154_; 
v_pu_boxed_3153_ = lean_unbox(v_pu_3143_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Param_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__5(v_pu_boxed_3153_, v_f_3144_, v_param_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_);
v_res_3154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3154_, 0, _res.v0);
}
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec(v___y_3147_);
lean_dec(v___y_3146_);
return v_res_3154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9(uint8_t v_pu_3155_, lean_object* v_alt_3156_, lean_object* v_f_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_){
_start:
{
return l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___redArg(v_alt_3156_, v_f_3157_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_, v___y_3162_, v___y_3163_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9___boxed(lean_object* v_pu_3167_, lean_object* v_alt_3168_, lean_object* v_f_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_){
_start:
{
uint8_t v_pu_boxed_3177_; lean_object* v_res_3178_; 
v_pu_boxed_3177_ = lean_unbox(v_pu_3167_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Alt_forCodeM___at___00Lean_Compiler_LCNF_Code_forFVarM___at___00Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3_spec__6_spec__9(v_pu_boxed_3177_, v_alt_3168_, v_f_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v_res_3178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3178_, 0, _res.v0);
}
lean_dec(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec(v___y_3173_);
lean_dec_ref(v___y_3172_);
lean_dec(v___y_3171_);
lean_dec(v___y_3170_);
return v_res_3178_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(lean_object* v_fvar_3179_, lean_object* v_arm_3180_, lean_object* v_a_3181_){
_start:
{
lean_object* v___x_3183_; lean_object* v_decision_3184_; lean_object* v___x_3185_; 
v___x_3183_ = lean_st_ref_get(v_a_3181_);
v_decision_3184_ = lean_ctor_get(v___x_3183_, 0);
lean_inc_ref(v_decision_3184_);
lean_dec(v___x_3183_);
v___x_3185_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__0___redArg(v_decision_3184_, v_fvar_3179_);
lean_dec_ref(v_decision_3184_);
if (lean_obj_tag(v___x_3185_) == 1)
{
lean_object* v_val_3186_; lean_object* v___x_3187_; uint8_t v___x_3188_; 
v_val_3186_ = lean_ctor_get(v___x_3185_, 0);
lean_inc(v_val_3186_);
lean_dec_ref_known(v___x_3185_, 1);
v___x_3187_ = lean_box(3);
v___x_3188_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_val_3186_, v___x_3187_);
if (v___x_3188_ == 0)
{
uint8_t v___x_3189_; 
v___x_3189_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v_val_3186_, v_arm_3180_);
lean_dec(v_arm_3180_);
lean_dec(v_val_3186_);
if (v___x_3189_ == 0)
{
lean_object* v___x_3190_; lean_object* v_decision_3191_; lean_object* v_newArms_3192_; lean_object* v___x_3194_; uint8_t v_isShared_3195_; uint8_t v_isSharedCheck_3204_; 
v___x_3190_ = lean_st_ref_take(v_a_3181_);
v_decision_3191_ = lean_ctor_get(v___x_3190_, 0);
v_newArms_3192_ = lean_ctor_get(v___x_3190_, 1);
v_isSharedCheck_3204_ = !lean_is_exclusive(v___x_3190_);
if (v_isSharedCheck_3204_ == 0)
{
v___x_3194_ = v___x_3190_;
v_isShared_3195_ = v_isSharedCheck_3204_;
goto v_resetjp_3193_;
}
else
{
lean_inc(v_newArms_3192_);
lean_inc(v_decision_3191_);
lean_dec(v___x_3190_);
v___x_3194_ = lean_box(0);
v_isShared_3195_ = v_isSharedCheck_3204_;
goto v_resetjp_3193_;
}
v_resetjp_3193_:
{
lean_object* v___x_3196_; lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___x_3200_; 
v___x_3196_ = lean_box(0);
v___x_3197_ = lean_box(2);
v___x_3198_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_decision_3191_, v_fvar_3179_, v___x_3197_);
if (v_isShared_3195_ == 0)
{
lean_ctor_set(v___x_3194_, 0, v___x_3198_);
v___x_3200_ = v___x_3194_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3203_; 
v_reuseFailAlloc_3203_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3203_, 0, v___x_3198_);
lean_ctor_set(v_reuseFailAlloc_3203_, 1, v_newArms_3192_);
v___x_3200_ = v_reuseFailAlloc_3203_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
lean_object* v___x_3201_; uint8_t v_tag_3202_; 
v___x_3201_ = lean_st_ref_put(v_a_3181_, v___x_3200_);
v_tag_3202_ = 0;
struct lean_results_1 _res = {v___x_3196_, v_tag_3202_};
return _res;
}
}
}
else
{
lean_object* v___x_3205_; uint8_t v_tag_3206_; 
lean_dec(v_fvar_3179_);
v___x_3205_ = lean_box(0);
v_tag_3206_ = 0;
struct lean_results_1 _res = {v___x_3205_, v_tag_3206_};
return _res;
}
}
else
{
lean_object* v___x_3207_; lean_object* v_decision_3208_; lean_object* v_newArms_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3220_; 
lean_dec(v_val_3186_);
v___x_3207_ = lean_st_ref_take(v_a_3181_);
v_decision_3208_ = lean_ctor_get(v___x_3207_, 0);
v_newArms_3209_ = lean_ctor_get(v___x_3207_, 1);
v_isSharedCheck_3220_ = !lean_is_exclusive(v___x_3207_);
if (v_isSharedCheck_3220_ == 0)
{
v___x_3211_ = v___x_3207_;
v_isShared_3212_ = v_isSharedCheck_3220_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_newArms_3209_);
lean_inc(v_decision_3208_);
lean_dec(v___x_3207_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3220_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3216_; 
v___x_3213_ = lean_box(0);
v___x_3214_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_initialDecisions_goFVar_spec__1___redArg(v_decision_3208_, v_fvar_3179_, v_arm_3180_);
if (v_isShared_3212_ == 0)
{
lean_ctor_set(v___x_3211_, 0, v___x_3214_);
v___x_3216_ = v___x_3211_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3219_; 
v_reuseFailAlloc_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3219_, 0, v___x_3214_);
lean_ctor_set(v_reuseFailAlloc_3219_, 1, v_newArms_3209_);
v___x_3216_ = v_reuseFailAlloc_3219_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
lean_object* v___x_3217_; uint8_t v_tag_3218_; 
v___x_3217_ = lean_st_ref_put(v_a_3181_, v___x_3216_);
v_tag_3218_ = 0;
struct lean_results_1 _res = {v___x_3213_, v_tag_3218_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3221_; uint8_t v_tag_3222_; 
lean_dec(v___x_3185_);
lean_dec(v_arm_3180_);
lean_dec(v_fvar_3179_);
v___x_3221_ = lean_box(0);
v_tag_3222_ = 0;
struct lean_results_1 _res = {v___x_3221_, v_tag_3222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg___boxed(lean_object* v_fvar_3223_, lean_object* v_arm_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_){
_start:
{
lean_object* v_res_3227_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvar_3223_, v_arm_3224_, v_a_3225_);
v_res_3227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3227_, 0, _res.v0);
}
lean_dec(v_a_3225_);
return v_res_3227_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar(lean_object* v_fvar_3228_, lean_object* v_arm_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvar_3228_, v_arm_3229_, v_a_3230_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___boxed(lean_object* v_fvar_3239_, lean_object* v_arm_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_){
_start:
{
lean_object* v_res_3248_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar(v_fvar_3239_, v_arm_3240_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v_res_3248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3248_, 0, _res.v0);
}
lean_dec(v_a_3246_);
lean_dec_ref(v_a_3245_);
lean_dec(v_a_3244_);
lean_dec_ref(v_a_3243_);
lean_dec(v_a_3242_);
lean_dec(v_a_3241_);
return v_res_3248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0(lean_object* v___x_3249_, lean_object* v_x_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_x_3250_, v___x_3249_, v___y_3251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0___boxed(lean_object* v___x_3260_, lean_object* v_x_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_){
_start:
{
lean_object* v_res_3269_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0(v___x_3260_, v_x_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_);
v_res_3269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3269_, 0, _res.v0);
}
lean_dec(v___y_3267_);
lean_dec_ref(v___y_3266_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3264_);
lean_dec(v___y_3263_);
lean_dec(v___y_3262_);
return v_res_3269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0(lean_object* v___x_3270_, lean_object* v_x_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_, lean_object* v___y_3276_, lean_object* v___y_3277_){
_start:
{
return l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_x_3271_, v___x_3270_, v___y_3272_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0___boxed(lean_object* v___x_3281_, lean_object* v_x_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_){
_start:
{
lean_object* v_res_3290_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0(v___x_3281_, v_x_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_);
v_res_3290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3290_, 0, _res.v0);
}
lean_dec(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec(v___y_3283_);
return v_res_3290_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1(lean_object* v___x_3291_, lean_object* v_as_3292_, size_t v_i_3293_, size_t v_stop_3294_, lean_object* v_b_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
uint8_t v___x_3303_; 
v___x_3303_ = lean_usize_dec_eq(v_i_3293_, v_stop_3294_);
if (v___x_3303_ == 0)
{
lean_object* v___f_3304_; lean_object* v___x_3305_; lean_object* v___y_3306_; uint8_t v___y_3307_; 
lean_inc(v___x_3291_);
v___f_3304_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3304_, 0, v___x_3291_);
v___x_3305_ = lean_array_uget_borrowed(v_as_3292_, v_i_3293_);
lean_inc(v___x_3305_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v___f_3304_, v___x_3305_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_);
v___y_3306_ = _res.v0;
v___y_3307_ = _res.v1;
}
if (v___y_3307_ == 0)
{
size_t v___x_3308_; size_t v___x_3309_; 
v___x_3308_ = ((size_t)1ULL);
v___x_3309_ = lean_usize_add(v_i_3293_, v___x_3308_);
v_i_3293_ = v___x_3309_;
v_b_3295_ = v___y_3306_;
goto _start;
}
else
{
lean_dec(v___x_3291_);
struct lean_results_1 _res = {v___y_3306_, v___y_3307_};
return _res;
}
}
else
{
uint8_t v_tag_3312_; 
lean_dec(v___x_3291_);
v_tag_3312_ = 0;
struct lean_results_1 _res = {v_b_3295_, v_tag_3312_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1___boxed(lean_object* v___x_3313_, lean_object* v_as_3314_, lean_object* v_i_3315_, lean_object* v_stop_3316_, lean_object* v_b_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_){
_start:
{
size_t v_i_boxed_3325_; size_t v_stop_boxed_3326_; lean_object* v_res_3327_; 
v_i_boxed_3325_ = lean_unbox_usize(v_i_3315_);
lean_dec(v_i_3315_);
v_stop_boxed_3326_ = lean_unbox_usize(v_stop_3316_);
lean_dec(v_stop_3316_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1(v___x_3313_, v_as_3314_, v_i_boxed_3325_, v_stop_boxed_3326_, v_b_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_);
v_res_3327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3327_, 0, _res.v0);
}
lean_dec(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec(v___y_3318_);
lean_dec_ref(v_as_3314_);
return v_res_3327_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0_spec__1(lean_object* v_msg_3328_){
_start:
{
lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3329_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default));
v___x_3330_ = lean_panic_fn_borrowed(v___x_3329_, v_msg_3328_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0(lean_object* v_a_3331_, lean_object* v_x_3332_){
_start:
{
if (!lean_is_scalar(v_x_3332_))
{
lean_object* v_key_3335_; lean_object* v_value_3336_; lean_object* v_tail_3337_; uint8_t v___x_3338_; 
v_key_3335_ = lean_ctor_get(v_x_3332_, 0);
v_value_3336_ = lean_ctor_get(v_x_3332_, 1);
v_tail_3337_ = lean_ctor_get(v_x_3332_, 2);
v___x_3338_ = l_Lean_instBEqFVarId_beq(v_key_3335_, v_a_3331_);
if (v___x_3338_ == 0)
{
v_x_3332_ = v_tail_3337_;
goto _start;
}
else
{
lean_inc(v_value_3336_);
return v_value_3336_;
}
}
else
{
lean_object* v___x_3333_; lean_object* v___x_3334_; 
v___x_3333_ = lean_obj_once(&l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3, &l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3_once, _init_l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0_spec__0___closed__3);
v___x_3334_ = l_panic___at___00Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0_spec__1(v___x_3333_);
return v___x_3334_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0___boxed(lean_object* v_a_3340_, lean_object* v_x_3341_){
_start:
{
lean_object* v_res_3342_; 
v_res_3342_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0(v_a_3340_, v_x_3341_);
lean_dec(v_x_3341_);
lean_dec(v_a_3340_);
return v_res_3342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0(lean_object* v_m_3343_, lean_object* v_a_3344_){
_start:
{
lean_object* v_buckets_3345_; lean_object* v___x_3346_; uint64_t v___x_3347_; uint64_t v___x_3348_; uint64_t v___x_3349_; uint64_t v_fold_3350_; uint64_t v___x_3351_; uint64_t v___x_3352_; uint64_t v___x_3353_; size_t v___x_3354_; size_t v___x_3355_; size_t v___x_3356_; size_t v___x_3357_; size_t v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
v_buckets_3345_ = lean_ctor_get(v_m_3343_, 1);
v___x_3346_ = lean_array_get_size(v_buckets_3345_);
v___x_3347_ = l_Lean_instHashableFVarId_hash(v_a_3344_);
v___x_3348_ = 32ULL;
v___x_3349_ = lean_uint64_shift_right(v___x_3347_, v___x_3348_);
v_fold_3350_ = lean_uint64_xor(v___x_3347_, v___x_3349_);
v___x_3351_ = 16ULL;
v___x_3352_ = lean_uint64_shift_right(v_fold_3350_, v___x_3351_);
v___x_3353_ = lean_uint64_xor(v_fold_3350_, v___x_3352_);
v___x_3354_ = lean_uint64_to_usize(v___x_3353_);
v___x_3355_ = lean_usize_of_nat(v___x_3346_);
v___x_3356_ = ((size_t)1ULL);
v___x_3357_ = lean_usize_sub(v___x_3355_, v___x_3356_);
v___x_3358_ = lean_usize_land(v___x_3354_, v___x_3357_);
v___x_3359_ = lean_array_uget_borrowed(v_buckets_3345_, v___x_3358_);
v___x_3360_ = l_Std_DHashMap_Internal_AssocList_get_x21___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0_spec__0(v_a_3344_, v___x_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0___boxed(lean_object* v_m_3361_, lean_object* v_a_3362_){
_start:
{
lean_object* v_res_3363_; 
v_res_3363_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0(v_m_3361_, v_a_3362_);
lean_dec(v_a_3362_);
lean_dec_ref(v_m_3361_);
return v_res_3363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_float(lean_object* v_decl_3364_, lean_object* v_a_3365_, lean_object* v_a_3366_, lean_object* v_a_3367_, lean_object* v_a_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_){
_start:
{
lean_object* v___x_3372_; lean_object* v_decision_3373_; lean_object* v___x_3375_; uint8_t v_isShared_3376_; uint8_t v_isSharedCheck_3436_; 
v___x_3372_ = lean_st_ref_get(v_a_3365_);
v_decision_3373_ = lean_ctor_get(v___x_3372_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3372_);
if (v_isSharedCheck_3436_ == 0)
{
lean_object* v_unused_3437_; 
v_unused_3437_ = lean_ctor_get(v___x_3372_, 1);
lean_dec(v_unused_3437_);
v___x_3375_ = v___x_3372_;
v_isShared_3376_ = v_isSharedCheck_3436_;
goto v_resetjp_3374_;
}
else
{
lean_inc(v_decision_3373_);
lean_dec(v___x_3372_);
v___x_3375_ = lean_box(0);
v_isShared_3376_ = v_isSharedCheck_3436_;
goto v_resetjp_3374_;
}
v_resetjp_3374_:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___y_3399_; lean_object* v___f_3400_; uint8_t v___x_3401_; 
v___x_3377_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_decl_3364_);
v___x_3378_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0(v_decision_3373_, v___x_3377_);
lean_dec(v___x_3377_);
lean_dec_ref(v_decision_3373_);
lean_inc(v___x_3378_);
v___f_3400_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_FloatLetIn_float___lam__0___boxed), 9, 1);
lean_closure_set(v___f_3400_, 0, v___x_3378_);
v___x_3401_ = 0;
switch(lean_ptr_tag(v_decl_3364_))
{
case 0:
{
lean_object* v_decl_3402_; lean_object* v___x_3403_; 
v_decl_3402_ = lean_ctor_get(v_decl_3364_, 0);
lean_inc_ref(v_decl_3402_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_LetDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__2(v___x_3401_, v___f_3400_, v_decl_3402_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3403_, 0, _res.v0);
}
v___y_3399_ = v___x_3403_;
goto v___jp_3398_;
}
case 1:
{
lean_object* v_decl_3404_; lean_object* v___x_3405_; 
v_decl_3404_ = lean_ctor_get(v_decl_3364_, 0);
lean_inc_ref(v_decl_3404_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(v___x_3401_, v___f_3400_, v_decl_3404_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3405_, 0, _res.v0);
}
v___y_3399_ = v___x_3405_;
goto v___jp_3398_;
}
case 2:
{
lean_object* v_decl_3406_; lean_object* v___x_3407_; 
v_decl_3406_ = lean_ctor_get(v_decl_3364_, 0);
lean_inc_ref(v_decl_3406_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__3(v___x_3401_, v___f_3400_, v_decl_3406_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3407_, 0, _res.v0);
}
v___y_3399_ = v___x_3407_;
goto v___jp_3398_;
}
case 3:
{
lean_object* v_fvarId_3408_; lean_object* v_y_3409_; lean_object* v___y_3410_; uint8_t v___y_3411_; lean_object* v___x_3412_; 
v_fvarId_3408_ = lean_ctor_get(v_decl_3364_, 0);
v_y_3409_ = lean_ctor_get(v_decl_3364_, 2);
lean_inc(v___x_3378_);
lean_inc(v_fvarId_3408_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvarId_3408_, v___x_3378_, v_a_3365_);
v___y_3410_ = _res.v0;
v___y_3411_ = _res.v1;
}
lean_dec(v___y_3410_);
lean_inc(v_y_3409_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Arg_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__1___redArg(v___f_3400_, v_y_3409_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3412_, 0, _res.v0);
}
v___y_3399_ = v___x_3412_;
goto v___jp_3398_;
}
case 4:
{
lean_object* v_fvarId_3413_; lean_object* v_y_3414_; lean_object* v___y_3415_; uint8_t v___y_3416_; lean_object* v___x_3417_; 
lean_dec_ref(v___f_3400_);
v_fvarId_3413_ = lean_ctor_get(v_decl_3364_, 0);
v_y_3414_ = lean_ctor_get(v_decl_3364_, 2);
lean_inc_n(v___x_3378_, 2);
lean_inc(v_fvarId_3413_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvarId_3413_, v___x_3378_, v_a_3365_);
v___y_3415_ = _res.v0;
v___y_3416_ = _res.v1;
}
lean_dec(v___y_3415_);
lean_inc(v_y_3414_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_y_3414_, v___x_3378_, v_a_3365_);
v___x_3417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3417_, 0, _res.v0);
}
v___y_3399_ = v___x_3417_;
goto v___jp_3398_;
}
case 5:
{
lean_object* v_fvarId_3418_; lean_object* v_y_3419_; lean_object* v_ty_3420_; lean_object* v___y_3421_; uint8_t v___y_3422_; lean_object* v___y_3423_; uint8_t v___y_3424_; lean_object* v___x_3425_; 
v_fvarId_3418_ = lean_ctor_get(v_decl_3364_, 0);
v_y_3419_ = lean_ctor_get(v_decl_3364_, 3);
v_ty_3420_ = lean_ctor_get(v_decl_3364_, 4);
lean_inc_n(v___x_3378_, 2);
lean_inc(v_fvarId_3418_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvarId_3418_, v___x_3378_, v_a_3365_);
v___y_3421_ = _res.v0;
v___y_3422_ = _res.v1;
}
lean_dec(v___y_3421_);
lean_inc(v_y_3419_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_y_3419_, v___x_3378_, v_a_3365_);
v___y_3423_ = _res.v0;
v___y_3424_ = _res.v1;
}
lean_dec(v___y_3423_);
lean_inc_ref(v_ty_3420_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Expr_forFVarM___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__4(v___f_3400_, v_ty_3420_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3425_, 0, _res.v0);
}
v___y_3399_ = v___x_3425_;
goto v___jp_3398_;
}
case 10:
{
lean_object* v_args_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; uint8_t v___x_3429_; 
lean_dec_ref(v___f_3400_);
v_args_3426_ = lean_ctor_get(v_decl_3364_, 2);
v___x_3427_ = lean_unsigned_to_nat(0u);
v___x_3428_ = lean_array_get_size(v_args_3426_);
v___x_3429_ = lean_nat_dec_lt(v___x_3427_, v___x_3428_);
if (v___x_3429_ == 0)
{
goto v___jp_3379_;
}
else
{
lean_object* v___x_3430_; size_t v___x_3431_; size_t v___x_3432_; lean_object* v___x_3433_; 
v___x_3430_ = lean_box(0);
v___x_3431_ = ((size_t)0ULL);
v___x_3432_ = lean_usize_of_nat(v___x_3428_);
lean_inc(v___x_3378_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__1(v___x_3378_, v_args_3426_, v___x_3431_, v___x_3432_, v___x_3430_, v_a_3365_, v_a_3366_, v_a_3367_, v_a_3368_, v_a_3369_, v_a_3370_);
v___x_3433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3433_, 0, _res.v0);
}
v___y_3399_ = v___x_3433_;
goto v___jp_3398_;
}
}
default: 
{
lean_object* v_fvarId_3434_; lean_object* v___x_3435_; 
lean_dec_ref(v___f_3400_);
v_fvarId_3434_ = lean_ctor_get(v_decl_3364_, 0);
lean_inc(v___x_3378_);
lean_inc(v_fvarId_3434_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_float_goFVar___redArg(v_fvarId_3434_, v___x_3378_, v_a_3365_);
v___x_3435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3435_, 0, _res.v0);
}
v___y_3399_ = v___x_3435_;
goto v___jp_3398_;
}
}
v___jp_3379_:
{
lean_object* v___x_3380_; lean_object* v_decision_3381_; lean_object* v_newArms_3382_; lean_object* v___x_3384_; uint8_t v_isShared_3385_; uint8_t v_isSharedCheck_3397_; 
v___x_3380_ = lean_st_ref_take(v_a_3365_);
v_decision_3381_ = lean_ctor_get(v___x_3380_, 0);
v_newArms_3382_ = lean_ctor_get(v___x_3380_, 1);
v_isSharedCheck_3397_ = !lean_is_exclusive(v___x_3380_);
if (v_isSharedCheck_3397_ == 0)
{
v___x_3384_ = v___x_3380_;
v_isShared_3385_ = v_isSharedCheck_3397_;
goto v_resetjp_3383_;
}
else
{
lean_inc(v_newArms_3382_);
lean_inc(v_decision_3381_);
lean_dec(v___x_3380_);
v___x_3384_ = lean_box(0);
v_isShared_3385_ = v_isSharedCheck_3397_;
goto v_resetjp_3383_;
}
v_resetjp_3383_:
{
lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3389_; 
v___x_3386_ = lean_box(0);
v___x_3387_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(v_newArms_3382_, v___x_3378_);
if (v_isShared_3376_ == 0)
{
lean_ctor_set_tag(v___x_3375_, 1);
lean_ctor_set(v___x_3375_, 1, v___x_3387_);
lean_ctor_set(v___x_3375_, 0, v_decl_3364_);
v___x_3389_ = v___x_3375_;
goto v_reusejp_3388_;
}
else
{
lean_object* v_reuseFailAlloc_3396_; 
v_reuseFailAlloc_3396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3396_, 0, v_decl_3364_);
lean_ctor_set(v_reuseFailAlloc_3396_, 1, v___x_3387_);
v___x_3389_ = v_reuseFailAlloc_3396_;
goto v_reusejp_3388_;
}
v_reusejp_3388_:
{
lean_object* v___x_3390_; lean_object* v___x_3392_; 
v___x_3390_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_FloatLetIn_initialNewArms_spec__0___redArg(v_newArms_3382_, v___x_3378_, v___x_3389_);
if (v_isShared_3385_ == 0)
{
lean_ctor_set(v___x_3384_, 1, v___x_3390_);
v___x_3392_ = v___x_3384_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3395_; 
v_reuseFailAlloc_3395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3395_, 0, v_decision_3381_);
lean_ctor_set(v_reuseFailAlloc_3395_, 1, v___x_3390_);
v___x_3392_ = v_reuseFailAlloc_3395_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
lean_object* v___x_3393_; uint8_t v_tag_3394_; 
v___x_3393_ = lean_st_ref_put(v_a_3365_, v___x_3392_);
v_tag_3394_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3394_};
return _res;
}
}
}
}
v___jp_3398_:
{
if (lean_ptr_tag(v___y_3399_) == 0)
{
lean_dec_ref_known(v___y_3399_, 1);
goto v___jp_3379_;
}
else
{
lean_dec(v___x_3378_);
lean_del_object(v___x_3375_);
lean_dec_ref(v_decl_3364_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3399_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3399_);
lean_dec_ref(v___y_3399_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_float___boxed(lean_object* v_decl_3438_, lean_object* v_a_3439_, lean_object* v_a_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_){
_start:
{
lean_object* v_res_3446_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_float(v_decl_3438_, v_a_3439_, v_a_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_);
v_res_3446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3446_, 0, _res.v0);
}
lean_dec(v_a_3444_);
lean_dec_ref(v_a_3443_);
lean_dec(v_a_3442_);
lean_dec_ref(v_a_3441_);
lean_dec(v_a_3440_);
lean_dec(v_a_3439_);
return v_res_3446_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg(lean_object* v_as_x27_3447_, lean_object* v_b_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_){
_start:
{
if (!lean_is_scalar(v_as_x27_3447_))
{
lean_object* v_head_3457_; lean_object* v_tail_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v_decision_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; uint8_t v___x_3465_; 
v_head_3457_ = lean_ctor_get(v_as_x27_3447_, 0);
v_tail_3458_ = lean_ctor_get(v_as_x27_3447_, 1);
v___x_3459_ = lean_box(0);
v___x_3460_ = lean_st_ref_get(v___y_3449_);
v_decision_3461_ = lean_ctor_get(v___x_3460_, 0);
lean_inc_ref(v_decision_3461_);
lean_dec(v___x_3460_);
v___x_3462_ = l_Lean_Compiler_LCNF_CodeDecl_fvarId(v_head_3457_);
v___x_3463_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_float_spec__0(v_decision_3461_, v___x_3462_);
lean_dec(v___x_3462_);
lean_dec_ref(v_decision_3461_);
v___x_3464_ = lean_box(3);
v___x_3465_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v___x_3463_, v___x_3464_);
if (v___x_3465_ == 0)
{
lean_object* v___x_3466_; uint8_t v___x_3467_; 
v___x_3466_ = lean_box(2);
v___x_3467_ = l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision_beq(v___x_3463_, v___x_3466_);
lean_dec(v___x_3463_);
if (v___x_3467_ == 0)
{
lean_object* v___y_3468_; uint8_t v___y_3469_; 
lean_inc(v_head_3457_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_float(v_head_3457_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
v___y_3468_ = _res.v0;
v___y_3469_ = _res.v1;
}
if (v___y_3469_ == 0)
{
lean_dec(v___y_3468_);
v_as_x27_3447_ = v_tail_3458_;
v_b_3448_ = v___x_3459_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3468_, v___y_3469_};
return _res;
}
}
else
{
lean_object* v___y_3472_; uint8_t v___y_3473_; 
lean_inc(v_head_3457_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_dontFloat(v_head_3457_, v___y_3449_, v___y_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_);
v___y_3472_ = _res.v0;
v___y_3473_ = _res.v1;
}
if (v___y_3473_ == 0)
{
lean_dec(v___y_3472_);
v_as_x27_3447_ = v_tail_3458_;
v_b_3448_ = v___x_3459_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3472_, v___y_3473_};
return _res;
}
}
}
else
{
uint8_t v___x_3476_; lean_object* v___y_3477_; uint8_t v___y_3478_; 
lean_dec(v___x_3463_);
v___x_3476_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCodeDecl___redArg(v___x_3476_, v_head_3457_, v___y_3452_);
v___y_3477_ = _res.v0;
v___y_3478_ = _res.v1;
}
if (v___y_3478_ == 0)
{
lean_dec(v___y_3477_);
v_as_x27_3447_ = v_tail_3458_;
v_b_3448_ = v___x_3459_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3477_, v___y_3478_};
return _res;
}
}
}
else
{
uint8_t v_tag_3456_; 
v_tag_3456_ = 0;
struct lean_results_1 _res = {v_b_3448_, v_tag_3456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg___boxed(lean_object* v_as_x27_3481_, lean_object* v_b_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_){
_start:
{
lean_object* v_res_3490_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg(v_as_x27_3481_, v_b_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_);
v_res_3490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3490_, 0, _res.v0);
}
lean_dec(v___y_3488_);
lean_dec_ref(v___y_3487_);
lean_dec(v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec(v___y_3484_);
lean_dec(v___y_3483_);
lean_dec(v_as_x27_3481_);
return v_res_3490_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases(lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_){
_start:
{
lean_object* v___x_3498_; lean_object* v___y_3499_; uint8_t v___y_3500_; 
v___x_3498_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg(v_a_3492_, v___x_3498_, v_a_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_);
v___y_3499_ = _res.v0;
v___y_3500_ = _res.v1;
}
if (v___y_3500_ == 0)
{
uint8_t v_tag_3501_; 
lean_dec(v___y_3499_);
v_tag_3501_ = 0;
struct lean_results_1 _res = {v___x_3498_, v_tag_3501_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3499_, v___y_3500_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases___boxed(lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_, lean_object* v_a_3506_, lean_object* v_a_3507_, lean_object* v_a_3508_){
_start:
{
lean_object* v_res_3509_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases(v_a_3502_, v_a_3503_, v_a_3504_, v_a_3505_, v_a_3506_, v_a_3507_);
v_res_3509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3509_, 0, _res.v0);
}
lean_dec(v_a_3507_);
lean_dec_ref(v_a_3506_);
lean_dec(v_a_3505_);
lean_dec_ref(v_a_3504_);
lean_dec(v_a_3503_);
lean_dec(v_a_3502_);
return v_res_3509_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0(lean_object* v_as_3510_, lean_object* v_as_x27_3511_, lean_object* v_b_3512_, lean_object* v_a_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___redArg(v_as_x27_3511_, v_b_3512_, v___y_3514_, v___y_3515_, v___y_3516_, v___y_3517_, v___y_3518_, v___y_3519_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0___boxed(lean_object* v_as_3523_, lean_object* v_as_x27_3524_, lean_object* v_b_3525_, lean_object* v_a_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_, lean_object* v___y_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_){
_start:
{
lean_object* v_res_3534_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases_spec__0(v_as_3523_, v_as_x27_3524_, v_b_3525_, v_a_3526_, v___y_3527_, v___y_3528_, v___y_3529_, v___y_3530_, v___y_3531_, v___y_3532_);
v_res_3534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3534_, 0, _res.v0);
}
lean_dec(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec(v___y_3530_);
lean_dec_ref(v___y_3529_);
lean_dec(v___y_3528_);
lean_dec(v___y_3527_);
lean_dec(v_as_x27_3524_);
lean_dec(v_as_3523_);
return v_res_3534_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_3535_; 
v___x_3535_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3535_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; 
v___x_3536_ = lean_obj_once(&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__0);
v___x_3537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3537_, 0, v___x_3536_);
return v___x_3537_;
}
}
static lean_object* _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3538_ = lean_obj_once(&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1, &l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1_once, _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__1);
v___x_3539_ = lean_unsigned_to_nat(0u);
v___x_3540_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3540_, 0, v___x_3539_);
lean_ctor_set(v___x_3540_, 1, v___x_3539_);
lean_ctor_set(v___x_3540_, 2, v___x_3539_);
lean_ctor_set(v___x_3540_, 3, v___x_3539_);
lean_ctor_set(v___x_3540_, 4, v___x_3538_);
lean_ctor_set(v___x_3540_, 5, v___x_3538_);
lean_ctor_set(v___x_3540_, 6, v___x_3538_);
lean_ctor_set(v___x_3540_, 7, v___x_3538_);
lean_ctor_set(v___x_3540_, 8, v___x_3538_);
lean_ctor_set(v___x_3540_, 9, v___x_3538_);
lean_ctor_set(v___x_3540_, 10, v___x_3538_);
return v___x_3540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg(lean_object* v_cls_3544_, lean_object* v_msg_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_){
_start:
{
lean_object* v_ref_3551_; lean_object* v___x_3552_; lean_object* v_env_3553_; lean_object* v___x_3554_; lean_object* v___y_3555_; uint8_t v___y_3556_; 
v_ref_3551_ = lean_ctor_get(v___y_3548_, 2);
v___x_3552_ = lean_st_ref_get(v___y_3549_);
v_env_3553_ = lean_ctor_get(v___x_3552_, 0);
lean_inc_ref(v_env_3553_);
lean_dec(v___x_3552_);
v___x_3554_ = lean_st_ref_get(v___y_3547_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_3546_);
v___y_3555_ = _res.v0;
v___y_3556_ = _res.v1;
}
if (v___y_3556_ == 0)
{
lean_object* v_lctx_3557_; lean_object* v___x_3559_; uint8_t v_isShared_3560_; uint8_t v_isSharedCheck_3608_; 
v_lctx_3557_ = lean_ctor_get(v___x_3554_, 0);
v_isSharedCheck_3608_ = !lean_is_exclusive(v___x_3554_);
if (v_isSharedCheck_3608_ == 0)
{
lean_object* v_unused_3609_; 
v_unused_3609_ = lean_ctor_get(v___x_3554_, 1);
lean_dec(v_unused_3609_);
v___x_3559_ = v___x_3554_;
v_isShared_3560_ = v_isSharedCheck_3608_;
goto v_resetjp_3558_;
}
else
{
lean_inc(v_lctx_3557_);
lean_dec(v___x_3554_);
v___x_3559_ = lean_box(0);
v_isShared_3560_ = v_isSharedCheck_3608_;
goto v_resetjp_3558_;
}
v_resetjp_3558_:
{
uint8_t v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3567_; 
v___x_3561_ = lean_unbox(v___y_3555_);
lean_dec(v___y_3555_);
v___x_3562_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_3557_, v___x_3561_);
lean_dec_ref(v_lctx_3557_);
v___x_3563_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3548_);
v___x_3564_ = lean_obj_once(&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2, &l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2_once, _init_l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__2);
v___x_3565_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3565_, 0, v_env_3553_);
lean_ctor_set(v___x_3565_, 1, v___x_3564_);
lean_ctor_set(v___x_3565_, 2, v___x_3562_);
lean_ctor_set(v___x_3565_, 3, v___x_3563_);
if (v_isShared_3560_ == 0)
{
lean_ctor_set_tag(v___x_3559_, 4);
lean_ctor_set(v___x_3559_, 1, v_msg_3545_);
lean_ctor_set(v___x_3559_, 0, v___x_3565_);
v___x_3567_ = v___x_3559_;
goto v_reusejp_3566_;
}
else
{
lean_object* v_reuseFailAlloc_3607_; 
v_reuseFailAlloc_3607_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3607_, 0, v___x_3565_);
lean_ctor_set(v_reuseFailAlloc_3607_, 1, v_msg_3545_);
v___x_3567_ = v_reuseFailAlloc_3607_;
goto v_reusejp_3566_;
}
v_reusejp_3566_:
{
lean_object* v___x_3568_; lean_object* v_traceState_3569_; lean_object* v_env_3570_; lean_object* v_nextMacroScope_3571_; lean_object* v_ngen_3572_; lean_object* v_auxDeclNGen_3573_; lean_object* v_cache_3574_; lean_object* v_recordedDeps_3575_; lean_object* v_messages_3576_; lean_object* v_infoState_3577_; lean_object* v_snapshotTasks_3578_; lean_object* v___x_3580_; uint8_t v_isShared_3581_; uint8_t v_isSharedCheck_3606_; 
v___x_3568_ = lean_st_ref_take(v___y_3549_);
v_traceState_3569_ = lean_ctor_get(v___x_3568_, 4);
v_env_3570_ = lean_ctor_get(v___x_3568_, 0);
v_nextMacroScope_3571_ = lean_ctor_get(v___x_3568_, 1);
v_ngen_3572_ = lean_ctor_get(v___x_3568_, 2);
v_auxDeclNGen_3573_ = lean_ctor_get(v___x_3568_, 3);
v_cache_3574_ = lean_ctor_get(v___x_3568_, 5);
v_recordedDeps_3575_ = lean_ctor_get(v___x_3568_, 6);
v_messages_3576_ = lean_ctor_get(v___x_3568_, 7);
v_infoState_3577_ = lean_ctor_get(v___x_3568_, 8);
v_snapshotTasks_3578_ = lean_ctor_get(v___x_3568_, 9);
v_isSharedCheck_3606_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3606_ == 0)
{
v___x_3580_ = v___x_3568_;
v_isShared_3581_ = v_isSharedCheck_3606_;
goto v_resetjp_3579_;
}
else
{
lean_inc(v_snapshotTasks_3578_);
lean_inc(v_infoState_3577_);
lean_inc(v_messages_3576_);
lean_inc(v_recordedDeps_3575_);
lean_inc(v_cache_3574_);
lean_inc(v_traceState_3569_);
lean_inc(v_auxDeclNGen_3573_);
lean_inc(v_ngen_3572_);
lean_inc(v_nextMacroScope_3571_);
lean_inc(v_env_3570_);
lean_dec(v___x_3568_);
v___x_3580_ = lean_box(0);
v_isShared_3581_ = v_isSharedCheck_3606_;
goto v_resetjp_3579_;
}
v_resetjp_3579_:
{
uint64_t v_tid_3582_; lean_object* v_traces_3583_; lean_object* v___x_3585_; uint8_t v_isShared_3586_; uint8_t v_isSharedCheck_3605_; 
v_tid_3582_ = lean_ctor_get_uint64(v_traceState_3569_, sizeof(void*)*1);
v_traces_3583_ = lean_ctor_get(v_traceState_3569_, 0);
v_isSharedCheck_3605_ = !lean_is_exclusive(v_traceState_3569_);
if (v_isSharedCheck_3605_ == 0)
{
v___x_3585_ = v_traceState_3569_;
v_isShared_3586_ = v_isSharedCheck_3605_;
goto v_resetjp_3584_;
}
else
{
lean_inc(v_traces_3583_);
lean_dec(v_traceState_3569_);
v___x_3585_ = lean_box(0);
v_isShared_3586_ = v_isSharedCheck_3605_;
goto v_resetjp_3584_;
}
v_resetjp_3584_:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; double v___x_3589_; uint8_t v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3598_; 
v___x_3587_ = lean_box(0);
v___x_3588_ = lean_box(0);
v___x_3589_ = lean_float_of_bits(0ULL);
v___x_3590_ = 0;
v___x_3591_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__3));
v___x_3592_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_3592_, 0, v_cls_3544_);
lean_ctor_set(v___x_3592_, 1, v___x_3588_);
lean_ctor_set(v___x_3592_, 2, v___x_3591_);
lean_ctor_set_float(v___x_3592_, sizeof(void*)*3, v___x_3589_);
lean_ctor_set_float(v___x_3592_, sizeof(void*)*3 + 8, v___x_3589_);
lean_ctor_set_uint8(v___x_3592_, sizeof(void*)*3 + 16, v___x_3590_);
v___x_3593_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___closed__4));
v___x_3594_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_3594_, 0, v___x_3592_);
lean_ctor_set(v___x_3594_, 1, v___x_3567_);
lean_ctor_set(v___x_3594_, 2, v___x_3593_);
lean_inc(v_ref_3551_);
v___x_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3595_, 0, v_ref_3551_);
lean_ctor_set(v___x_3595_, 1, v___x_3594_);
v___x_3596_ = l_Lean_PersistentArray_push___redArg(v_traces_3583_, v___x_3595_);
if (v_isShared_3586_ == 0)
{
lean_ctor_set(v___x_3585_, 0, v___x_3596_);
v___x_3598_ = v___x_3585_;
goto v_reusejp_3597_;
}
else
{
lean_object* v_reuseFailAlloc_3604_; 
v_reuseFailAlloc_3604_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3604_, 0, v___x_3596_);
lean_ctor_set_uint64(v_reuseFailAlloc_3604_, sizeof(void*)*1, v_tid_3582_);
v___x_3598_ = v_reuseFailAlloc_3604_;
goto v_reusejp_3597_;
}
v_reusejp_3597_:
{
lean_object* v___x_3600_; 
if (v_isShared_3581_ == 0)
{
lean_ctor_set(v___x_3580_, 4, v___x_3598_);
v___x_3600_ = v___x_3580_;
goto v_reusejp_3599_;
}
else
{
lean_object* v_reuseFailAlloc_3603_; 
v_reuseFailAlloc_3603_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3603_, 0, v_env_3570_);
lean_ctor_set(v_reuseFailAlloc_3603_, 1, v_nextMacroScope_3571_);
lean_ctor_set(v_reuseFailAlloc_3603_, 2, v_ngen_3572_);
lean_ctor_set(v_reuseFailAlloc_3603_, 3, v_auxDeclNGen_3573_);
lean_ctor_set(v_reuseFailAlloc_3603_, 4, v___x_3598_);
lean_ctor_set(v_reuseFailAlloc_3603_, 5, v_cache_3574_);
lean_ctor_set(v_reuseFailAlloc_3603_, 6, v_recordedDeps_3575_);
lean_ctor_set(v_reuseFailAlloc_3603_, 7, v_messages_3576_);
lean_ctor_set(v_reuseFailAlloc_3603_, 8, v_infoState_3577_);
lean_ctor_set(v_reuseFailAlloc_3603_, 9, v_snapshotTasks_3578_);
v___x_3600_ = v_reuseFailAlloc_3603_;
goto v_reusejp_3599_;
}
v_reusejp_3599_:
{
lean_object* v___x_3601_; uint8_t v_tag_3602_; 
v___x_3601_ = lean_st_ref_put(v___y_3549_, v___x_3600_);
v_tag_3602_ = 0;
struct lean_results_1 _res = {v___x_3587_, v_tag_3602_};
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
uint8_t v_tag_3610_; 
lean_dec(v___x_3554_);
lean_dec_ref(v_env_3553_);
lean_dec_ref(v_msg_3545_);
lean_dec(v_cls_3544_);
v_tag_3610_ = 1;
struct lean_results_1 _res = {v___y_3555_, v_tag_3610_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg___boxed(lean_object* v_cls_3611_, lean_object* v_msg_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_){
_start:
{
lean_object* v_res_3618_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg(v_cls_3611_, v_msg_3612_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_);
v_res_3618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3618_, 0, _res.v0);
}
lean_dec(v___y_3616_);
lean_dec_ref(v___y_3615_);
lean_dec(v___y_3614_);
lean_dec_ref(v___y_3613_);
return v_res_3618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0(lean_object* v_cls_3619_, lean_object* v_msg_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg(v_cls_3619_, v_msg_3620_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___boxed(lean_object* v_cls_3629_, lean_object* v_msg_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_, lean_object* v___y_3636_){
_start:
{
lean_object* v_res_3637_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0(v_cls_3629_, v_msg_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_);
v_res_3637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3637_, 0, _res.v0);
}
lean_dec(v___y_3635_);
lean_dec_ref(v___y_3634_);
lean_dec(v___y_3633_);
lean_dec_ref(v___y_3632_);
lean_dec(v___y_3631_);
return v_res_3637_;
}
}
static lean_object* _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5(void){
_start:
{
lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3646_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2));
v___x_3647_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__4));
v___x_3648_ = l_Lean_Name_append(v___x_3647_, v___x_3646_);
return v___x_3648_;
}
}
static lean_object* _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7(void){
_start:
{
lean_object* v___x_3650_; lean_object* v___x_3651_; 
v___x_3650_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__6));
v___x_3651_ = l_Lean_stringToMessageData(v___x_3650_);
return v___x_3651_;
}
}
static lean_object* _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9(void){
_start:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; 
v___x_3653_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__8));
v___x_3654_ = l_Lean_stringToMessageData(v___x_3653_);
return v___x_3654_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go(lean_object* v_code_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_){
_start:
{
switch(lean_ptr_tag(v_code_3655_))
{
case 0:
{
lean_object* v_decl_3662_; lean_object* v_k_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; 
v_decl_3662_ = lean_ctor_get(v_code_3655_, 0);
lean_inc_ref(v_decl_3662_);
v_k_3663_ = lean_ctor_get(v_code_3655_, 1);
lean_inc_ref(v_k_3663_);
lean_dec_ref_known(v_code_3655_, 2);
v___x_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3664_, 0, v_decl_3662_);
v___x_3665_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3665_, 0, v_k_3663_);
return l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(v___x_3664_, v___x_3665_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
}
case 1:
{
lean_object* v_decl_3668_; lean_object* v_k_3669_; lean_object* v_params_3670_; lean_object* v_type_3671_; lean_object* v_value_3672_; uint8_t v___x_3673_; lean_object* v___x_3674_; lean_object* v___y_3675_; uint8_t v___y_3676_; 
v_decl_3668_ = lean_ctor_get(v_code_3655_, 0);
lean_inc_ref(v_decl_3668_);
v_k_3669_ = lean_ctor_get(v_code_3655_, 1);
lean_inc_ref(v_k_3669_);
lean_dec_ref_known(v_code_3655_, 2);
v_params_3670_ = lean_ctor_get(v_decl_3668_, 2);
lean_inc_ref(v_params_3670_);
v_type_3671_ = lean_ctor_get(v_decl_3668_, 3);
lean_inc_ref(v_type_3671_);
v_value_3672_ = lean_ctor_get(v_decl_3668_, 4);
v___x_3673_ = 0;
lean_inc_ref(v_value_3672_);
v___x_3674_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3674_, 0, v_value_3672_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(v___x_3674_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v___y_3675_ = _res.v0;
v___y_3676_ = _res.v1;
}
if (v___y_3676_ == 0)
{
lean_object* v___y_3677_; uint8_t v___y_3678_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_3673_, v_decl_3668_, v_type_3671_, v_params_3670_, v___y_3675_, v_a_3658_);
v___y_3677_ = _res.v0;
v___y_3678_ = _res.v1;
}
if (v___y_3678_ == 0)
{
lean_object* v___x_3679_; lean_object* v___x_3680_; 
v___x_3679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3679_, 0, v___y_3677_);
v___x_3680_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3680_, 0, v_k_3669_);
return l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(v___x_3679_, v___x_3680_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
}
else
{
uint8_t v_tag_3683_; 
lean_dec_ref(v_k_3669_);
v_tag_3683_ = 1;
struct lean_results_1 _res = {v___y_3677_, v_tag_3683_};
return _res;
}
}
else
{
lean_dec_ref(v_type_3671_);
lean_dec_ref(v_params_3670_);
lean_dec_ref(v_k_3669_);
lean_dec_ref(v_decl_3668_);
struct lean_results_1 _res = {v___y_3675_, v___y_3676_};
return _res;
}
}
case 2:
{
lean_object* v_decl_3684_; lean_object* v_k_3685_; lean_object* v_params_3686_; lean_object* v_type_3687_; lean_object* v_value_3688_; uint8_t v___x_3689_; lean_object* v___x_3690_; lean_object* v___y_3691_; uint8_t v___y_3692_; 
v_decl_3684_ = lean_ctor_get(v_code_3655_, 0);
lean_inc_ref(v_decl_3684_);
v_k_3685_ = lean_ctor_get(v_code_3655_, 1);
lean_inc_ref(v_k_3685_);
lean_dec_ref_known(v_code_3655_, 2);
v_params_3686_ = lean_ctor_get(v_decl_3684_, 2);
lean_inc_ref(v_params_3686_);
v_type_3687_ = lean_ctor_get(v_decl_3684_, 3);
lean_inc_ref(v_type_3687_);
v_value_3688_ = lean_ctor_get(v_decl_3684_, 4);
v___x_3689_ = 0;
lean_inc_ref(v_value_3688_);
v___x_3690_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3690_, 0, v_value_3688_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(v___x_3690_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v___y_3691_ = _res.v0;
v___y_3692_ = _res.v1;
}
if (v___y_3692_ == 0)
{
lean_object* v___y_3693_; uint8_t v___y_3694_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_3689_, v_decl_3684_, v_type_3687_, v_params_3686_, v___y_3691_, v_a_3658_);
v___y_3693_ = _res.v0;
v___y_3694_ = _res.v1;
}
if (v___y_3694_ == 0)
{
lean_object* v___x_3695_; lean_object* v___x_3696_; 
v___x_3695_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3695_, 0, v___y_3693_);
v___x_3696_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3696_, 0, v_k_3685_);
return l_Lean_Compiler_LCNF_FloatLetIn_withNewCandidate___redArg(v___x_3695_, v___x_3696_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
}
else
{
uint8_t v_tag_3699_; 
lean_dec_ref(v_k_3685_);
v_tag_3699_ = 1;
struct lean_results_1 _res = {v___y_3693_, v_tag_3699_};
return _res;
}
}
else
{
lean_dec_ref(v_type_3687_);
lean_dec_ref(v_params_3686_);
lean_dec_ref(v_k_3685_);
lean_dec_ref(v_decl_3684_);
struct lean_results_1 _res = {v___y_3691_, v___y_3692_};
return _res;
}
}
case 4:
{
lean_object* v_cases_3700_; lean_object* v___y_3701_; uint8_t v___y_3702_; 
v_cases_3700_ = lean_ctor_get(v_code_3655_, 0);
lean_inc_ref_n(v_cases_3700_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_initialDecisions(v_cases_3700_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v___y_3701_ = _res.v0;
v___y_3702_ = _res.v1;
}
if (v___y_3702_ == 0)
{
lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___y_3706_; uint8_t v___y_3707_; 
v___x_3703_ = l_Lean_Compiler_LCNF_FloatLetIn_initialNewArms(v_cases_3700_);
v___x_3704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3704_, 0, v___y_3701_);
lean_ctor_set(v___x_3704_, 1, v___x_3703_);
v___x_3705_ = lean_st_mk_ref(v___x_3704_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_goCases(v___x_3705_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v___y_3706_ = _res.v0;
v___y_3707_ = _res.v1;
}
if (v___y_3707_ == 0)
{
lean_object* v___x_3708_; lean_object* v_typeName_3709_; lean_object* v_resultType_3710_; lean_object* v_discr_3711_; lean_object* v_alts_3712_; lean_object* v___x_3714_; uint8_t v_isShared_3715_; uint8_t v_isSharedCheck_3740_; 
lean_dec(v___y_3706_);
v___x_3708_ = lean_st_ref_get(v___x_3705_);
lean_dec(v___x_3705_);
v_typeName_3709_ = lean_ctor_get(v_cases_3700_, 0);
v_resultType_3710_ = lean_ctor_get(v_cases_3700_, 1);
v_discr_3711_ = lean_ctor_get(v_cases_3700_, 2);
v_alts_3712_ = lean_ctor_get(v_cases_3700_, 3);
v_isSharedCheck_3740_ = !lean_is_exclusive(v_cases_3700_);
if (v_isSharedCheck_3740_ == 0)
{
v___x_3714_ = v_cases_3700_;
v_isShared_3715_ = v_isSharedCheck_3740_;
goto v_resetjp_3713_;
}
else
{
lean_inc(v_alts_3712_);
lean_inc(v_discr_3711_);
lean_inc(v_resultType_3710_);
lean_inc(v_typeName_3709_);
lean_dec(v_cases_3700_);
v___x_3714_ = lean_box(0);
v_isShared_3715_ = v_isSharedCheck_3740_;
goto v_resetjp_3713_;
}
v_resetjp_3713_:
{
lean_object* v_newArms_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___y_3720_; uint8_t v___y_3721_; 
v_newArms_3716_ = lean_ctor_get(v___x_3708_, 1);
lean_inc_ref(v_newArms_3716_);
lean_dec(v___x_3708_);
v___x_3717_ = lean_box(2);
v___x_3718_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(v_newArms_3716_, v___x_3717_);
v___x_3719_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_alts_3712_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1(v_newArms_3716_, v___x_3719_, v_alts_3712_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_);
v___y_3720_ = _res.v0;
v___y_3721_ = _res.v1;
}
lean_dec_ref(v_newArms_3716_);
if (v___y_3721_ == 0)
{
lean_object* v___y_3723_; size_t v___x_3732_; size_t v___x_3733_; uint8_t v___x_3734_; 
v___x_3732_ = lean_ptr_addr(v_alts_3712_);
lean_dec_ref(v_alts_3712_);
v___x_3733_ = lean_ptr_addr(v___y_3720_);
v___x_3734_ = lean_usize_dec_eq(v___x_3732_, v___x_3733_);
if (v___x_3734_ == 0)
{
lean_dec_ref_known(v_code_3655_, 1);
goto v___jp_3727_;
}
else
{
size_t v___x_3735_; size_t v___x_3736_; uint8_t v___x_3737_; 
v___x_3735_ = lean_ptr_addr(v_resultType_3710_);
v___x_3736_ = lean_ptr_addr(v_resultType_3710_);
v___x_3737_ = lean_usize_dec_eq(v___x_3735_, v___x_3736_);
if (v___x_3737_ == 0)
{
lean_dec_ref_known(v_code_3655_, 1);
goto v___jp_3727_;
}
else
{
uint8_t v___x_3738_; 
v___x_3738_ = l_Lean_instBEqFVarId_beq(v_discr_3711_, v_discr_3711_);
if (v___x_3738_ == 0)
{
lean_dec_ref_known(v_code_3655_, 1);
goto v___jp_3727_;
}
else
{
lean_dec(v___y_3720_);
lean_del_object(v___x_3714_);
lean_dec(v_discr_3711_);
lean_dec_ref(v_resultType_3710_);
lean_dec(v_typeName_3709_);
v___y_3723_ = v_code_3655_;
goto v___jp_3722_;
}
}
}
v___jp_3722_:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; uint8_t v_tag_3726_; 
v___x_3724_ = lean_array_mk(v___x_3718_);
v___x_3725_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_3724_, v___y_3723_);
lean_dec_ref(v___x_3724_);
v_tag_3726_ = 0;
struct lean_results_1 _res = {v___x_3725_, v_tag_3726_};
return _res;
}
v___jp_3727_:
{
lean_object* v___x_3729_; 
if (v_isShared_3715_ == 0)
{
lean_ctor_set(v___x_3714_, 3, v___y_3720_);
v___x_3729_ = v___x_3714_;
goto v_reusejp_3728_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v_typeName_3709_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v_resultType_3710_);
lean_ctor_set(v_reuseFailAlloc_3731_, 2, v_discr_3711_);
lean_ctor_set(v_reuseFailAlloc_3731_, 3, v___y_3720_);
v___x_3729_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3728_;
}
v_reusejp_3728_:
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3730_, 0, v___x_3729_);
v___y_3723_ = v___x_3730_;
goto v___jp_3722_;
}
}
}
else
{
uint8_t v_tag_3739_; 
lean_dec(v___x_3718_);
lean_del_object(v___x_3714_);
lean_dec_ref(v_alts_3712_);
lean_dec(v_discr_3711_);
lean_dec_ref(v_resultType_3710_);
lean_dec(v_typeName_3709_);
lean_dec_ref_known(v_code_3655_, 1);
v_tag_3739_ = 1;
struct lean_results_1 _res = {v___y_3720_, v_tag_3739_};
return _res;
}
}
}
else
{
uint8_t v_tag_3741_; 
lean_dec(v___x_3705_);
lean_dec_ref(v_cases_3700_);
lean_dec_ref_known(v_code_3655_, 1);
v_tag_3741_ = 1;
struct lean_results_1 _res = {v___y_3706_, v_tag_3741_};
return _res;
}
}
else
{
uint8_t v_tag_3742_; 
lean_dec_ref(v_cases_3700_);
lean_dec_ref_known(v_code_3655_, 1);
v_tag_3742_ = 1;
struct lean_results_1 _res = {v___y_3701_, v_tag_3742_};
return _res;
}
}
default: 
{
lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; uint8_t v_tag_3746_; 
lean_inc(v_a_3656_);
v___x_3743_ = lean_array_mk(v_a_3656_);
v___x_3744_ = l_Array_reverse___redArg(v___x_3743_);
v___x_3745_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___x_3744_, v_code_3655_);
lean_dec_ref(v___x_3744_);
v_tag_3746_ = 0;
struct lean_results_1 _res = {v___x_3745_, v_tag_3746_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed(lean_object* v_code_3747_, lean_object* v_a_3748_, lean_object* v_a_3749_, lean_object* v_a_3750_, lean_object* v_a_3751_, lean_object* v_a_3752_, lean_object* v_a_3753_){
_start:
{
lean_object* v_res_3754_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go(v_code_3747_, v_a_3748_, v_a_3749_, v_a_3750_, v_a_3751_, v_a_3752_);
v_res_3754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3754_, 0, _res.v0);
}
lean_dec(v_a_3752_);
lean_dec_ref(v_a_3751_);
lean_dec(v_a_3750_);
lean_dec_ref(v_a_3749_);
lean_dec(v_a_3748_);
return v_res_3754_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1(lean_object* v___x_3755_, lean_object* v_i_3756_, lean_object* v_as_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_){
_start:
{
lean_object* v___x_3764_; uint8_t v___x_3765_; 
v___x_3764_ = lean_array_get_size(v_as_3757_);
v___x_3765_ = lean_nat_dec_lt(v_i_3756_, v___x_3764_);
if (v___x_3765_ == 0)
{
uint8_t v_tag_3766_; 
lean_dec(v_i_3756_);
v_tag_3766_ = 0;
struct lean_results_1 _res = {v_as_3757_, v_tag_3766_};
return _res;
}
else
{
lean_object* v_toCold_3767_; lean_object* v_options_3768_; lean_object* v_inheritedTraceOptions_3769_; uint8_t v_hasTrace_3770_; lean_object* v_a_3771_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3778_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___y_3800_; lean_object* v___y_3801_; lean_object* v___y_3802_; lean_object* v___y_3803_; 
v_toCold_3767_ = lean_ctor_get(v___y_3761_, 0);
v_options_3768_ = lean_ctor_get(v_toCold_3767_, 2);
v_inheritedTraceOptions_3769_ = lean_ctor_get(v_toCold_3767_, 11);
v_hasTrace_3770_ = lean_ctor_get_uint8(v_options_3768_, sizeof(void*)*1);
v_a_3771_ = lean_array_fget_borrowed(v_as_3757_, v_i_3756_);
v___x_3797_ = l_Lean_Compiler_LCNF_FloatLetIn_Decision_ofAlt(v_a_3771_);
v___x_3798_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x21___at___00Lean_Compiler_LCNF_FloatLetIn_dontFloat_spec__0(v___x_3755_, v___x_3797_);
if (v_hasTrace_3770_ == 0)
{
lean_dec(v___x_3797_);
v___y_3800_ = v___y_3759_;
v___y_3801_ = v___y_3760_;
v___y_3802_ = v___y_3761_;
v___y_3803_ = v___y_3762_;
goto v___jp_3799_;
}
else
{
lean_object* v___x_3808_; lean_object* v___x_3809_; uint8_t v___x_3810_; 
v___x_3808_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2));
v___x_3809_ = lean_obj_once(&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5, &l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5_once, _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__5);
v___x_3810_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3769_, v_options_3768_, v___x_3809_);
if (v___x_3810_ == 0)
{
lean_dec(v___x_3797_);
v___y_3800_ = v___y_3759_;
v___y_3801_ = v___y_3760_;
v___y_3802_ = v___y_3761_;
v___y_3803_ = v___y_3762_;
goto v___jp_3799_;
}
else
{
lean_object* v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___y_3823_; uint8_t v___y_3824_; 
v___x_3811_ = lean_obj_once(&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7, &l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7_once, _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__7);
v___x_3812_ = lean_unsigned_to_nat(0u);
v___x_3813_ = l_Lean_Compiler_LCNF_FloatLetIn_instReprDecision_repr(v___x_3797_, v___x_3812_);
v___x_3814_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3814_, 0, v___x_3813_);
v___x_3815_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3811_);
lean_ctor_set(v___x_3815_, 1, v___x_3814_);
v___x_3816_ = lean_obj_once(&l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9, &l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9_once, _init_l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__9);
v___x_3817_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3817_, 0, v___x_3815_);
lean_ctor_set(v___x_3817_, 1, v___x_3816_);
v___x_3818_ = l_List_lengthTR___redArg(v___x_3798_);
v___x_3819_ = l_Nat_reprFast(v___x_3818_);
lean_dec(v___x_3818_);
v___x_3820_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3820_, 0, v___x_3819_);
v___x_3821_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3821_, 0, v___x_3820_);
v___x_3822_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3822_, 0, v___x_3817_);
lean_ctor_set(v___x_3822_, 1, v___x_3821_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__0___redArg(v___x_3808_, v___x_3822_, v___y_3759_, v___y_3760_, v___y_3761_, v___y_3762_);
v___y_3823_ = _res.v0;
v___y_3824_ = _res.v1;
}
if (v___y_3824_ == 0)
{
lean_dec(v___y_3823_);
v___y_3800_ = v___y_3759_;
v___y_3801_ = v___y_3760_;
v___y_3802_ = v___y_3761_;
v___y_3803_ = v___y_3762_;
goto v___jp_3799_;
}
else
{
uint8_t v_tag_3825_; 
lean_dec(v___x_3798_);
lean_dec_ref(v_as_3757_);
lean_dec(v_i_3756_);
v_tag_3825_ = 1;
struct lean_results_1 _res = {v___y_3823_, v_tag_3825_};
return _res;
}
}
}
v___jp_3772_:
{
lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___y_3781_; uint8_t v___y_3782_; 
v___x_3779_ = l_Lean_Compiler_LCNF_attachCodeDecls___redArg(v___y_3776_, v___y_3778_);
lean_dec_ref(v___y_3776_);
v___x_3780_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go___boxed), 7, 1);
lean_closure_set(v___x_3780_, 0, v___x_3779_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_withNewScope___redArg(v___x_3780_, v___y_3774_, v___y_3777_, v___y_3775_, v___y_3773_);
v___y_3781_ = _res.v0;
v___y_3782_ = _res.v1;
}
if (v___y_3782_ == 0)
{
lean_object* v___x_3783_; size_t v___x_3784_; size_t v___x_3785_; uint8_t v___x_3786_; 
lean_inc(v_a_3771_);
v___x_3783_ = l___private_Lean_Compiler_LCNF_Basic_0__Lean_Compiler_LCNF_updateAltCodeImp___redArg(v_a_3771_, v___y_3781_);
v___x_3784_ = lean_ptr_addr(v_a_3771_);
v___x_3785_ = lean_ptr_addr(v___x_3783_);
v___x_3786_ = lean_usize_dec_eq(v___x_3784_, v___x_3785_);
if (v___x_3786_ == 0)
{
lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; 
v___x_3787_ = lean_unsigned_to_nat(1u);
v___x_3788_ = lean_nat_add(v_i_3756_, v___x_3787_);
v___x_3789_ = lean_array_fset(v_as_3757_, v_i_3756_, v___x_3783_);
lean_dec(v_i_3756_);
v_i_3756_ = v___x_3788_;
v_as_3757_ = v___x_3789_;
goto _start;
}
else
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
lean_dec_ref(v___x_3783_);
v___x_3792_ = lean_unsigned_to_nat(1u);
v___x_3793_ = lean_nat_add(v_i_3756_, v___x_3792_);
lean_dec(v_i_3756_);
v_i_3756_ = v___x_3793_;
goto _start;
}
}
else
{
uint8_t v_tag_3796_; 
lean_dec_ref(v_as_3757_);
lean_dec(v_i_3756_);
v_tag_3796_ = 1;
struct lean_results_1 _res = {v___y_3781_, v_tag_3796_};
return _res;
}
}
v___jp_3799_:
{
lean_object* v___x_3804_; 
v___x_3804_ = lean_array_mk(v___x_3798_);
switch(lean_obj_tag(v_a_3771_))
{
case 0:
{
lean_object* v_code_3805_; 
v_code_3805_ = lean_ctor_get(v_a_3771_, 2);
lean_inc_ref(v_code_3805_);
v___y_3773_ = v___y_3803_;
v___y_3774_ = v___y_3800_;
v___y_3775_ = v___y_3802_;
v___y_3776_ = v___x_3804_;
v___y_3777_ = v___y_3801_;
v___y_3778_ = v_code_3805_;
goto v___jp_3772_;
}
case 1:
{
lean_object* v_code_3806_; 
v_code_3806_ = lean_ctor_get(v_a_3771_, 1);
lean_inc_ref(v_code_3806_);
v___y_3773_ = v___y_3803_;
v___y_3774_ = v___y_3800_;
v___y_3775_ = v___y_3802_;
v___y_3776_ = v___x_3804_;
v___y_3777_ = v___y_3801_;
v___y_3778_ = v_code_3806_;
goto v___jp_3772_;
}
case 2:
{
lean_object* v_code_3807_; 
v_code_3807_ = lean_ctor_get(v_a_3771_, 0);
lean_inc_ref(v_code_3807_);
v___y_3773_ = v___y_3803_;
v___y_3774_ = v___y_3800_;
v___y_3775_ = v___y_3802_;
v___y_3776_ = v___x_3804_;
v___y_3777_ = v___y_3801_;
v___y_3778_ = v_code_3807_;
goto v___jp_3772_;
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___boxed(lean_object* v___x_3826_, lean_object* v_i_3827_, lean_object* v_as_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_){
_start:
{
lean_object* v_res_3835_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1(v___x_3826_, v_i_3827_, v_as_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_);
v_res_3835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3835_, 0, _res.v0);
}
lean_dec(v___y_3833_);
lean_dec_ref(v___y_3832_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec(v___y_3829_);
lean_dec_ref(v___x_3826_);
return v_res_3835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg(lean_object* v_f_3836_, lean_object* v_v_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_){
_start:
{
if (lean_ptr_tag(v_v_3837_) == 0)
{
lean_object* v_code_3844_; lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3856_; 
v_code_3844_ = lean_ctor_get(v_v_3837_, 0);
v_isSharedCheck_3856_ = !lean_is_exclusive(v_v_3837_);
if (v_isSharedCheck_3856_ == 0)
{
v___x_3846_ = v_v_3837_;
v_isShared_3847_ = v_isSharedCheck_3856_;
goto v_resetjp_3845_;
}
else
{
lean_inc(v_code_3844_);
lean_dec(v_v_3837_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3856_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
lean_object* v___x_3848_; 
lean_inc(v___y_3842_);
lean_inc_ref(v___y_3841_);
lean_inc(v___y_3840_);
lean_inc_ref(v___y_3839_);
lean_inc(v___y_3838_);
v___x_3848_ = lean_apply_7(v_f_3836_, v_code_3844_, v___y_3838_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, lean_box(0));
if (lean_ptr_tag(v___x_3848_) == 0)
{
lean_object* v_a_3849_; lean_object* v___x_3851_; 
v_a_3849_ = lean_ctor_get(v___x_3848_, 0);
lean_inc(v_a_3849_);
lean_dec_ref_known(v___x_3848_, 1);
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 0, v_a_3849_);
v___x_3851_ = v___x_3846_;
goto v_reusejp_3850_;
}
else
{
lean_object* v_reuseFailAlloc_3853_; 
v_reuseFailAlloc_3853_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3853_, 0, v_a_3849_);
v___x_3851_ = v_reuseFailAlloc_3853_;
goto v_reusejp_3850_;
}
v_reusejp_3850_:
{
uint8_t v_tag_3852_; 
v_tag_3852_ = 0;
struct lean_results_1 _res = {v___x_3851_, v_tag_3852_};
return _res;
}
}
else
{
lean_object* v_a_3854_; uint8_t v_tag_3855_; 
lean_del_object(v___x_3846_);
v_a_3854_ = lean_ctor_get(v___x_3848_, 0);
lean_inc(v_a_3854_);
lean_dec_ref_known(v___x_3848_, 1);
v_tag_3855_ = 1;
struct lean_results_1 _res = {v_a_3854_, v_tag_3855_};
return _res;
}
}
}
else
{
uint8_t v_tag_3857_; 
lean_dec_ref(v_f_3836_);
v_tag_3857_ = 0;
struct lean_results_1 _res = {v_v_3837_, v_tag_3857_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg___boxed(lean_object* v_f_3858_, lean_object* v_v_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_){
_start:
{
lean_object* v_res_3866_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg(v_f_3858_, v_v_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_);
v_res_3866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3866_, 0, _res.v0);
}
lean_dec(v___y_3864_);
lean_dec_ref(v___y_3863_);
lean_dec(v___y_3862_);
lean_dec_ref(v___y_3861_);
lean_dec(v___y_3860_);
return v_res_3866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0(uint8_t v_pu_3867_, lean_object* v_f_3868_, lean_object* v_v_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_, lean_object* v___y_3873_, lean_object* v___y_3874_){
_start:
{
return l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg(v_f_3868_, v_v_3869_, v___y_3870_, v___y_3871_, v___y_3872_, v___y_3873_, v___y_3874_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___boxed(lean_object* v_pu_3878_, lean_object* v_f_3879_, lean_object* v_v_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_){
_start:
{
uint8_t v_pu_boxed_3887_; lean_object* v_res_3888_; 
v_pu_boxed_3887_ = lean_unbox(v_pu_3878_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0(v_pu_boxed_3887_, v_f_3879_, v_v_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_);
v_res_3888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3888_, 0, _res.v0);
}
lean_dec(v___y_3885_);
lean_dec_ref(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec_ref(v___y_3882_);
lean_dec(v___y_3881_);
return v_res_3888_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn(lean_object* v_decl_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_){
_start:
{
lean_object* v_toSignature_3896_; lean_object* v_value_3897_; uint8_t v_recursive_3898_; lean_object* v_inlineAttr_x3f_3899_; lean_object* v___x_3901_; uint8_t v_isShared_3902_; uint8_t v_isSharedCheck_3912_; 
v_toSignature_3896_ = lean_ctor_get(v_decl_3890_, 0);
v_value_3897_ = lean_ctor_get(v_decl_3890_, 1);
v_recursive_3898_ = lean_ctor_get_uint8(v_decl_3890_, sizeof(void*)*3);
v_inlineAttr_x3f_3899_ = lean_ctor_get(v_decl_3890_, 2);
v_isSharedCheck_3912_ = !lean_is_exclusive(v_decl_3890_);
if (v_isSharedCheck_3912_ == 0)
{
v___x_3901_ = v_decl_3890_;
v_isShared_3902_ = v_isSharedCheck_3912_;
goto v_resetjp_3900_;
}
else
{
lean_inc(v_inlineAttr_x3f_3899_);
lean_inc(v_value_3897_);
lean_inc(v_toSignature_3896_);
lean_dec(v_decl_3890_);
v___x_3901_ = lean_box(0);
v_isShared_3902_ = v_isSharedCheck_3912_;
goto v_resetjp_3900_;
}
v_resetjp_3900_:
{
lean_object* v___x_3903_; lean_object* v___x_3904_; lean_object* v___y_3905_; uint8_t v___y_3906_; 
v___x_3903_ = ((lean_object*)(l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___closed__0));
v___x_3904_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_DeclValue_mapCodeM___at___00Lean_Compiler_LCNF_FloatLetIn_floatLetIn_spec__0___redArg(v___x_3903_, v_value_3897_, v___x_3904_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_);
v___y_3905_ = _res.v0;
v___y_3906_ = _res.v1;
}
if (v___y_3906_ == 0)
{
lean_object* v___x_3908_; 
if (v_isShared_3902_ == 0)
{
lean_ctor_set(v___x_3901_, 1, v___y_3905_);
v___x_3908_ = v___x_3901_;
goto v_reusejp_3907_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v_toSignature_3896_);
lean_ctor_set(v_reuseFailAlloc_3910_, 1, v___y_3905_);
lean_ctor_set(v_reuseFailAlloc_3910_, 2, v_inlineAttr_x3f_3899_);
lean_ctor_set_uint8(v_reuseFailAlloc_3910_, sizeof(void*)*3, v_recursive_3898_);
v___x_3908_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3907_;
}
v_reusejp_3907_:
{
uint8_t v_tag_3909_; 
v_tag_3909_ = 0;
struct lean_results_1 _res = {v___x_3908_, v_tag_3909_};
return _res;
}
}
else
{
uint8_t v_tag_3911_; 
lean_del_object(v___x_3901_);
lean_dec(v_inlineAttr_x3f_3899_);
lean_dec_ref(v_toSignature_3896_);
v_tag_3911_ = 1;
struct lean_results_1 _res = {v___y_3905_, v_tag_3911_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn___boxed(lean_object* v_decl_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_, lean_object* v_a_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_){
_start:
{
lean_object* v_res_3919_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn(v_decl_3913_, v_a_3914_, v_a_3915_, v_a_3916_, v_a_3917_);
v_res_3919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3919_, 0, _res.v0);
}
lean_dec(v_a_3917_);
lean_dec_ref(v_a_3916_);
lean_dec(v_a_3915_);
lean_dec_ref(v_a_3914_);
return v_res_3919_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_floatLetIn(lean_object* v_decl_3920_, lean_object* v_a_3921_, lean_object* v_a_3922_, lean_object* v_a_3923_, lean_object* v_a_3924_){
_start:
{
return l_Lean_Compiler_LCNF_FloatLetIn_floatLetIn(v_decl_3920_, v_a_3921_, v_a_3922_, v_a_3923_, v_a_3924_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_floatLetIn___boxed(lean_object* v_decl_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_){
_start:
{
lean_object* v_res_3934_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_floatLetIn(v_decl_3928_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_);
v_res_3934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3934_, 0, _res.v0);
}
lean_dec(v_a_3932_);
lean_dec_ref(v_a_3931_);
lean_dec(v_a_3930_);
lean_dec_ref(v_a_3929_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___lam__0(uint8_t v_phase_3937_, lean_object* v___f_3938_, lean_object* v_occurrence_3939_, lean_object* v_h_3940_){
_start:
{
lean_object* v___x_3941_; lean_object* v___x_3942_; 
v___x_3941_ = ((lean_object*)(l_Lean_Compiler_LCNF_floatLetIn___lam__0___closed__0));
v___x_3942_ = l_Lean_Compiler_LCNF_Pass_mkPerDeclaration(v___x_3941_, v_phase_3937_, v___f_3938_, v_occurrence_3939_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___lam__0___boxed(lean_object* v_phase_3943_, lean_object* v___f_3944_, lean_object* v_occurrence_3945_, lean_object* v_h_3946_){
_start:
{
uint8_t v_phase_boxed_3947_; lean_object* v_res_3948_; 
v_phase_boxed_3947_ = lean_unbox(v_phase_3943_);
v_res_3948_ = l_Lean_Compiler_LCNF_floatLetIn___lam__0(v_phase_boxed_3947_, v___f_3944_, v_occurrence_3945_, v_h_3946_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn(uint8_t v_phase_3950_, lean_object* v_occurrence_3951_){
_start:
{
lean_object* v___f_3952_; lean_object* v___x_3953_; lean_object* v___f_3954_; lean_object* v___x_3955_; uint8_t v___x_3956_; lean_object* v___x_3957_; 
v___f_3952_ = ((lean_object*)(l_Lean_Compiler_LCNF_floatLetIn___closed__0));
v___x_3953_ = lean_box(v_phase_3950_);
v___f_3954_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_floatLetIn___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3954_, 0, v___x_3953_);
lean_closure_set(v___f_3954_, 1, v___f_3952_);
lean_closure_set(v___f_3954_, 2, v_occurrence_3951_);
v___x_3955_ = l_Lean_Compiler_LCNF_instInhabitedPass;
v___x_3956_ = 0;
v___x_3957_ = l_Lean_Compiler_LCNF_Phase_withPurityCheck___redArg(v___x_3955_, v_phase_3950_, v___x_3956_, v___f_3954_);
return v___x_3957_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_floatLetIn___boxed(lean_object* v_phase_3958_, lean_object* v_occurrence_3959_){
_start:
{
uint8_t v_phase_boxed_3960_; lean_object* v_res_3961_; 
v_phase_boxed_3960_ = lean_unbox(v_phase_3958_);
v_res_3961_ = l_Lean_Compiler_LCNF_floatLetIn(v_phase_boxed_3960_, v_occurrence_3959_);
return v_res_3961_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; 
v___x_4013_ = lean_unsigned_to_nat(3411573818u);
v___x_4014_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__20_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_));
v___x_4015_ = l_Lean_Name_num___override(v___x_4014_, v___x_4013_);
return v___x_4015_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
v___x_4017_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__22_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_));
v___x_4018_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__21_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_);
v___x_4019_ = l_Lean_Name_str___override(v___x_4018_, v___x_4017_);
return v___x_4019_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v___x_4021_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__24_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_));
v___x_4022_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__23_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_);
v___x_4023_ = l_Lean_Name_str___override(v___x_4022_, v___x_4021_);
return v___x_4023_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; 
v___x_4024_ = lean_unsigned_to_nat(2u);
v___x_4025_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__25_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_);
v___x_4026_ = l_Lean_Name_num___override(v___x_4025_, v___x_4024_);
return v___x_4026_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4028_; uint8_t v___x_4029_; lean_object* v___x_4030_; 
v___x_4028_ = ((lean_object*)(l___private_Init_Data_Array_BasicAux_0__mapMonoMImp_go___at___00__private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_FloatLetIn_floatLetIn_go_spec__1___closed__2));
v___x_4029_ = 1;
v___x_4030_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_, &l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2__once, _init_l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn___closed__26_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_4028_, v___x_4029_, v___x_4030_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2____boxed(lean_object* v_a_4033_){
_start:
{
lean_object* v_res_4034_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2_();
v_res_4034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4034_, 0, _res.v0);
}
return v_res_4034_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_FVarUtil(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_FloatLetIn(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_FVarUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Compiler_LCNF_FloatLetIn_0__Lean_Compiler_LCNF_initFn_00___x40_Lean_Compiler_LCNF_FloatLetIn_3411573818____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_FloatLetIn(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_FVarUtil(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PassManager(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PhaseExt(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_FloatLetIn(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_FVarUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PassManager(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PhaseExt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_FloatLetIn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_FloatLetIn(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_FloatLetIn(builtin);
}
#ifdef __cplusplus
}
#endif
