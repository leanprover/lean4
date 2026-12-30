// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Simp
// Imports: public import Init.Grind.Lemmas public import Lean.Meta.Tactic.Simp.Main public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Tactic.Grind.MatchDiscrOnly import Lean.Meta.Tactic.Grind.MarkNestedSubsingletons import Lean.Meta.Sym.Util import Lean.Meta.Sym.Simp.Main import Lean.Meta.Sym.DSimp.Main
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Simp_mainCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFactCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_backward_grind_normalizer;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_foldProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_preprocessExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_dsimp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_dsimpMainCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_simp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_abstractNestedProofs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_markNestedSubsingletons(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_eraseIrrelevantMData(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_normalizeLevels(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_eraseSimpMatchDiscrsOnly(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_replacePreMatchCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isLegacyNormalizer___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isLegacyNormalizer___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isLegacyNormalizer(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isLegacyNormalizer___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_symNorm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_symNorm___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_symNorm___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_symNorm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_symNorm___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_symNorm___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_symNorm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_symNorm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grind simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grind dsimp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_dsimpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_dsimpCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_preprocessImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_preprocessImpl___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_preprocessImpl___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_preprocessImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__1_value),LEAN_SCALAR_PTR_LITERAL(143, 174, 175, 152, 201, 92, 177, 229)}};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_preprocessImpl___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_preprocessImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_preprocessImpl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__5;
static const lean_string_object l_Lean_Meta_Grind_preprocessImpl___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "\n===>\n"};
static const lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_preprocessImpl___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_preprocessImpl___closed__7;
LEAN_EXPORT lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_pushNewFact_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_pushNewFact_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "pushNewFact"};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_preprocessImpl___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__1_value),LEAN_SCALAR_PTR_LITERAL(158, 237, 7, 223, 90, 130, 102, 106)}};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_pushNewFact_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__3;
static const lean_string_object l_Lean_Meta_Grind_pushNewFact_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " ==> "};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_pushNewFact_x27___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__5;
static const lean_string_object l_Lean_Meta_Grind_pushNewFact_x27___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_pushNewFact_x27___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__6_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__7_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_pushNewFact_x27___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_pushNewFact_x27___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_pushNewFact_x27___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_pushNewFact_x27___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_pushNewFact_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_pushNewFact_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_pushNewFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessLight___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessLight(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessLight___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0(lean_object* v_opts_1_, lean_object* v_opt_2_){
_start:
{
lean_object* v_name_3_; lean_object* v_defValue_4_; lean_object* v_map_5_; lean_object* v___x_6_; 
v_name_3_ = lean_ctor_get(v_opt_2_, 0);
v_defValue_4_ = lean_ctor_get(v_opt_2_, 1);
v_map_5_ = lean_ctor_get(v_opts_1_, 0);
v___x_6_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_5_, v_name_3_);
if (!lean_is_scalar(v___x_6_))
{
lean_object* v_val_8_; 
v_val_8_ = lean_ctor_get(v___x_6_, 0);
lean_inc(v_val_8_);
lean_dec_ref_known(v___x_6_, 1);
if (lean_obj_tag(v_val_8_) == 1)
{
uint8_t v_v_9_; 
v_v_9_ = lean_ctor_get_uint8(v_val_8_, 0);
lean_dec_ref_known(v_val_8_, 0);
return v_v_9_;
}
else
{
uint8_t v___x_10_; 
lean_dec(v_val_8_);
v___x_10_ = lean_unbox(v_defValue_4_);
return v___x_10_;
}
}
else
{
uint8_t v___x_7_; 
v___x_7_ = lean_unbox(v_defValue_4_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0___boxed(lean_object* v_opts_11_, lean_object* v_opt_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0(v_opts_11_, v_opt_12_);
lean_dec_ref(v_opt_12_);
lean_dec_ref(v_opts_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isLegacyNormalizer___redArg(lean_object* v_a_15_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; uint8_t v_tag_20_; lean_object* v___x_21_; 
v___x_17_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_15_);
v___x_18_ = l_Lean_Meta_Grind_backward_grind_normalizer;
v___x_19_ = l_Lean_Option_get___at___00Lean_Meta_Grind_isLegacyNormalizer_spec__0(v___x_17_, v___x_18_);
lean_dec_ref(v___x_17_);
v_tag_20_ = 0;
v___x_21_ = lean_box(v___x_19_);
struct lean_results_1 _res = {v___x_21_, v_tag_20_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isLegacyNormalizer___redArg___boxed(lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isLegacyNormalizer___redArg(v_a_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec_ref(v_a_22_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isLegacyNormalizer(lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
return l_Lean_Meta_Grind_isLegacyNormalizer___redArg(v_a_25_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isLegacyNormalizer___boxed(lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isLegacyNormalizer(v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_symNorm(lean_object* v_e_40_, lean_object* v_methods_41_, lean_object* v_dmethods_42_, lean_object* v_s_43_, lean_object* v_ds_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___y_52_; uint8_t v___y_53_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_foldProjs(v_e_40_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_52_ = _res.v0;
v___y_53_ = _res.v1;
}
if (v___y_53_ == 0)
{
lean_object* v___y_54_; uint8_t v___y_55_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v___y_52_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_54_ = _res.v0;
v___y_55_ = _res.v1;
}
if (v___y_55_ == 0)
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___y_58_; uint8_t v___y_59_; 
lean_inc(v___y_54_);
v___x_56_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_simp___boxed), 11, 1);
lean_closure_set(v___x_56_, 0, v___y_54_);
v___x_57_ = ((lean_object*)(l_Lean_Meta_Grind_symNorm___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_SimpM_run___redArg(v___x_56_, v_methods_41_, v___x_57_, v_s_43_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_58_ = _res.v0;
v___y_59_ = _res.v1;
}
if (v___y_59_ == 0)
{
lean_object* v_fst_60_; lean_object* v_snd_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_92_; 
v_fst_60_ = lean_ctor_get(v___y_58_, 0);
v_snd_61_ = lean_ctor_get(v___y_58_, 1);
v_isSharedCheck_92_ = !lean_is_exclusive(v___y_58_);
if (v_isSharedCheck_92_ == 0)
{
v___x_63_ = v___y_58_;
v_isShared_64_ = v_isSharedCheck_92_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_snd_61_);
lean_inc(v_fst_60_);
lean_dec(v___y_58_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_92_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v___y_66_; lean_object* v___y_67_; lean_object* v___y_68_; lean_object* v_fst_77_; lean_object* v_snd_78_; 
if (lean_obj_tag(v_fst_60_) == 0)
{
lean_object* v___x_88_; 
lean_dec_ref_known(v_fst_60_, 0);
v___x_88_ = lean_box(0);
v_fst_77_ = v___y_54_;
v_snd_78_ = v___x_88_;
goto v___jp_76_;
}
else
{
lean_object* v_e_x27_89_; lean_object* v_proof_90_; lean_object* v___x_91_; 
lean_dec(v___y_54_);
v_e_x27_89_ = lean_ctor_get(v_fst_60_, 0);
lean_inc_ref(v_e_x27_89_);
v_proof_90_ = lean_ctor_get(v_fst_60_, 1);
lean_inc_ref(v_proof_90_);
lean_dec_ref_known(v_fst_60_, 2);
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v_proof_90_);
v_fst_77_ = v_e_x27_89_;
v_snd_78_ = v___x_91_;
goto v___jp_76_;
}
v___jp_65_:
{
uint8_t v___x_69_; lean_object* v___x_70_; lean_object* v___x_72_; 
v___x_69_ = 1;
v___x_70_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_70_, 0, v___y_68_);
lean_ctor_set(v___x_70_, 1, v___y_66_);
lean_ctor_set_uint8(v___x_70_, sizeof(void*)*2, v___x_69_);
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v___y_67_);
lean_ctor_set(v___x_63_, 0, v_snd_61_);
v___x_72_ = v___x_63_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v_snd_61_);
lean_ctor_set(v_reuseFailAlloc_75_, 1, v___y_67_);
v___x_72_ = v_reuseFailAlloc_75_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_73_; uint8_t v_tag_74_; 
v___x_73_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_73_, 0, v___x_70_);
lean_ctor_set(v___x_73_, 1, v___x_72_);
v_tag_74_ = 0;
struct lean_results_1 _res = {v___x_73_, v_tag_74_};
return _res;
}
}
v___jp_76_:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___y_81_; uint8_t v___y_82_; 
lean_inc_ref(v_fst_77_);
v___x_79_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_79_, 0, v_fst_77_);
v___x_80_ = ((lean_object*)(l_Lean_Meta_Grind_symNorm___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_79_, v_dmethods_42_, v___x_80_, v_ds_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_81_ = _res.v0;
v___y_82_ = _res.v1;
}
if (v___y_82_ == 0)
{
lean_object* v_fst_83_; 
v_fst_83_ = lean_ctor_get(v___y_81_, 0);
if (lean_obj_tag(v_fst_83_) == 0)
{
lean_object* v_snd_84_; 
v_snd_84_ = lean_ctor_get(v___y_81_, 1);
lean_inc(v_snd_84_);
lean_dec(v___y_81_);
v___y_66_ = v_snd_78_;
v___y_67_ = v_snd_84_;
v___y_68_ = v_fst_77_;
goto v___jp_65_;
}
else
{
lean_object* v_snd_85_; lean_object* v_e_x27_86_; 
lean_inc_ref(v_fst_83_);
lean_dec_ref(v_fst_77_);
v_snd_85_ = lean_ctor_get(v___y_81_, 1);
lean_inc(v_snd_85_);
lean_dec(v___y_81_);
v_e_x27_86_ = lean_ctor_get(v_fst_83_, 0);
lean_inc_ref(v_e_x27_86_);
lean_dec_ref_known(v_fst_83_, 1);
v___y_66_ = v_snd_78_;
v___y_67_ = v_snd_85_;
v___y_68_ = v_e_x27_86_;
goto v___jp_65_;
}
}
else
{
uint8_t v_tag_87_; 
lean_dec(v_snd_78_);
lean_dec_ref(v_fst_77_);
lean_del_object(v___x_63_);
lean_dec(v_snd_61_);
v_tag_87_ = 1;
struct lean_results_1 _res = {v___y_81_, v_tag_87_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_93_; 
lean_dec(v___y_54_);
lean_dec_ref(v_ds_44_);
lean_dec_ref(v_dmethods_42_);
v_tag_93_ = 1;
struct lean_results_1 _res = {v___y_58_, v_tag_93_};
return _res;
}
}
else
{
uint8_t v_tag_94_; 
lean_dec_ref(v_ds_44_);
lean_dec_ref(v_s_43_);
lean_dec_ref(v_dmethods_42_);
lean_dec_ref(v_methods_41_);
v_tag_94_ = 1;
struct lean_results_1 _res = {v___y_54_, v_tag_94_};
return _res;
}
}
else
{
uint8_t v_tag_95_; 
lean_dec_ref(v_ds_44_);
lean_dec_ref(v_s_43_);
lean_dec_ref(v_dmethods_42_);
lean_dec_ref(v_methods_41_);
v_tag_95_ = 1;
struct lean_results_1 _res = {v___y_52_, v_tag_95_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_symNorm___boxed(lean_object* v_e_96_, lean_object* v_methods_97_, lean_object* v_dmethods_98_, lean_object* v_s_99_, lean_object* v_ds_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v_res_108_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_symNorm(v_e_96_, v_methods_97_, v_dmethods_98_, v_s_99_, v_ds_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
v_res_108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_108_, 0, _res.v0);
}
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
return v_res_108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(lean_object* v_category_109_, lean_object* v_opts_110_, lean_object* v_act_111_, lean_object* v_decl_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
lean_object* v___x_123_; 
lean_inc(v___y_121_);
lean_inc_ref(v___y_120_);
lean_inc(v___y_119_);
lean_inc_ref(v___y_118_);
lean_inc(v___y_117_);
lean_inc_ref(v___y_116_);
lean_inc(v___y_115_);
lean_inc_ref(v___y_114_);
lean_inc(v___y_113_);
v___x_123_ = lean_apply_9(v_act_111_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_, v___y_121_);
return l_Lean_profileitIOUnsafe___redArg(v_category_109_, v_opts_110_, v___x_123_, v_decl_112_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg___boxed(lean_object* v_category_126_, lean_object* v_opts_127_, lean_object* v_act_128_, lean_object* v_decl_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v_category_126_, v_opts_127_, v_act_128_, v_decl_129_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v_opts_127_);
lean_dec_ref(v_category_126_);
return v_res_140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0(lean_object* v_00_u03b1_141_, lean_object* v_category_142_, lean_object* v_opts_143_, lean_object* v_act_144_, lean_object* v_decl_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
return l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v_category_142_, v_opts_143_, v_act_144_, v_decl_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___boxed(lean_object* v_00_u03b1_158_, lean_object* v_category_159_, lean_object* v_opts_160_, lean_object* v_act_161_, lean_object* v_decl_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
lean_object* v_res_173_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0(v_00_u03b1_158_, v_category_159_, v_opts_160_, v_act_161_, v_decl_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
v_res_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_173_, 0, _res.v0);
}
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
lean_dec(v___y_167_);
lean_dec_ref(v___y_166_);
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v_opts_160_);
lean_dec_ref(v_category_159_);
return v_res_173_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0(void){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_174_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_175_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0);
v___x_176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
return v___x_176_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_177_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1);
v___x_178_ = lean_unsigned_to_nat(0u);
v___x_179_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_179_, 0, v___x_178_);
lean_ctor_set(v___x_179_, 1, v___x_177_);
lean_ctor_set(v___x_179_, 2, v___x_177_);
lean_ctor_set(v___x_179_, 3, v___x_177_);
return v___x_179_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_180_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__1);
v___x_181_ = lean_unsigned_to_nat(0u);
v___x_182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
lean_ctor_set(v___x_182_, 1, v___x_180_);
lean_ctor_set(v___x_182_, 2, v___x_180_);
return v___x_182_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0(lean_object* v_e_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v___x_194_; lean_object* v_congrThms_195_; lean_object* v_simp_196_; lean_object* v_symSimp_197_; lean_object* v_symDSimp_198_; lean_object* v_lastTag_199_; lean_object* v_counters_200_; lean_object* v_splitDiags_201_; lean_object* v_ematchDiags_202_; lean_object* v_lawfulEqCmpMap_203_; lean_object* v_reflCmpMap_204_; lean_object* v_anchors_205_; lean_object* v_fvarAnchors_206_; lean_object* v_instanceMap_207_; lean_object* v_hoistedDecls_208_; lean_object* v_proofInfos_209_; lean_object* v_numBranches_210_; lean_object* v___x_212_; uint8_t v_isShared_213_; uint8_t v_isSharedCheck_255_; 
v___x_194_ = lean_st_ref_take(v___y_186_);
v_congrThms_195_ = lean_ctor_get(v___x_194_, 0);
v_simp_196_ = lean_ctor_get(v___x_194_, 1);
v_symSimp_197_ = lean_ctor_get(v___x_194_, 2);
v_symDSimp_198_ = lean_ctor_get(v___x_194_, 3);
v_lastTag_199_ = lean_ctor_get(v___x_194_, 4);
v_counters_200_ = lean_ctor_get(v___x_194_, 5);
v_splitDiags_201_ = lean_ctor_get(v___x_194_, 6);
v_ematchDiags_202_ = lean_ctor_get(v___x_194_, 7);
v_lawfulEqCmpMap_203_ = lean_ctor_get(v___x_194_, 8);
v_reflCmpMap_204_ = lean_ctor_get(v___x_194_, 9);
v_anchors_205_ = lean_ctor_get(v___x_194_, 10);
v_fvarAnchors_206_ = lean_ctor_get(v___x_194_, 11);
v_instanceMap_207_ = lean_ctor_get(v___x_194_, 12);
v_hoistedDecls_208_ = lean_ctor_get(v___x_194_, 13);
v_proofInfos_209_ = lean_ctor_get(v___x_194_, 14);
v_numBranches_210_ = lean_ctor_get(v___x_194_, 15);
v_isSharedCheck_255_ = !lean_is_exclusive(v___x_194_);
if (v_isSharedCheck_255_ == 0)
{
v___x_212_ = v___x_194_;
v_isShared_213_ = v_isSharedCheck_255_;
goto v_resetjp_211_;
}
else
{
lean_inc(v_numBranches_210_);
lean_inc(v_proofInfos_209_);
lean_inc(v_hoistedDecls_208_);
lean_inc(v_instanceMap_207_);
lean_inc(v_fvarAnchors_206_);
lean_inc(v_anchors_205_);
lean_inc(v_reflCmpMap_204_);
lean_inc(v_lawfulEqCmpMap_203_);
lean_inc(v_ematchDiags_202_);
lean_inc(v_splitDiags_201_);
lean_inc(v_counters_200_);
lean_inc(v_lastTag_199_);
lean_inc(v_symDSimp_198_);
lean_inc(v_symSimp_197_);
lean_inc(v_simp_196_);
lean_inc(v_congrThms_195_);
lean_dec(v___x_194_);
v___x_212_ = lean_box(0);
v_isShared_213_ = v_isSharedCheck_255_;
goto v_resetjp_211_;
}
v_resetjp_211_:
{
lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_217_; 
v___x_214_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__2);
v___x_215_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__3);
if (v_isShared_213_ == 0)
{
lean_ctor_set(v___x_212_, 3, v___x_215_);
lean_ctor_set(v___x_212_, 2, v___x_214_);
v___x_217_ = v___x_212_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v_congrThms_195_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_simp_196_);
lean_ctor_set(v_reuseFailAlloc_254_, 2, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_254_, 3, v___x_215_);
lean_ctor_set(v_reuseFailAlloc_254_, 4, v_lastTag_199_);
lean_ctor_set(v_reuseFailAlloc_254_, 5, v_counters_200_);
lean_ctor_set(v_reuseFailAlloc_254_, 6, v_splitDiags_201_);
lean_ctor_set(v_reuseFailAlloc_254_, 7, v_ematchDiags_202_);
lean_ctor_set(v_reuseFailAlloc_254_, 8, v_lawfulEqCmpMap_203_);
lean_ctor_set(v_reuseFailAlloc_254_, 9, v_reflCmpMap_204_);
lean_ctor_set(v_reuseFailAlloc_254_, 10, v_anchors_205_);
lean_ctor_set(v_reuseFailAlloc_254_, 11, v_fvarAnchors_206_);
lean_ctor_set(v_reuseFailAlloc_254_, 12, v_instanceMap_207_);
lean_ctor_set(v_reuseFailAlloc_254_, 13, v_hoistedDecls_208_);
lean_ctor_set(v_reuseFailAlloc_254_, 14, v_proofInfos_209_);
lean_ctor_set(v_reuseFailAlloc_254_, 15, v_numBranches_210_);
v___x_217_ = v_reuseFailAlloc_254_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
lean_object* v___x_218_; lean_object* v_symSimpMethods_219_; lean_object* v_symDSimpMethods_220_; lean_object* v___y_221_; uint8_t v___y_222_; 
v___x_218_ = lean_st_ref_put(v___y_186_, v___x_217_);
v_symSimpMethods_219_ = lean_ctor_get(v___y_185_, 2);
v_symDSimpMethods_220_ = lean_ctor_get(v___y_185_, 3);
lean_inc_ref(v_symDSimpMethods_220_);
lean_inc_ref(v_symSimpMethods_219_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_symNorm(v_e_183_, v_symSimpMethods_219_, v_symDSimpMethods_220_, v_symSimp_197_, v_symDSimp_198_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
lean_object* v_snd_223_; lean_object* v_fst_224_; lean_object* v_fst_225_; lean_object* v_snd_226_; lean_object* v___x_227_; lean_object* v_congrThms_228_; lean_object* v_simp_229_; lean_object* v_lastTag_230_; lean_object* v_counters_231_; lean_object* v_splitDiags_232_; lean_object* v_ematchDiags_233_; lean_object* v_lawfulEqCmpMap_234_; lean_object* v_reflCmpMap_235_; lean_object* v_anchors_236_; lean_object* v_fvarAnchors_237_; lean_object* v_instanceMap_238_; lean_object* v_hoistedDecls_239_; lean_object* v_proofInfos_240_; lean_object* v_numBranches_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_250_; 
v_snd_223_ = lean_ctor_get(v___y_221_, 1);
lean_inc(v_snd_223_);
v_fst_224_ = lean_ctor_get(v___y_221_, 0);
lean_inc(v_fst_224_);
lean_dec(v___y_221_);
v_fst_225_ = lean_ctor_get(v_snd_223_, 0);
lean_inc(v_fst_225_);
v_snd_226_ = lean_ctor_get(v_snd_223_, 1);
lean_inc(v_snd_226_);
lean_dec(v_snd_223_);
v___x_227_ = lean_st_ref_take(v___y_186_);
v_congrThms_228_ = lean_ctor_get(v___x_227_, 0);
v_simp_229_ = lean_ctor_get(v___x_227_, 1);
v_lastTag_230_ = lean_ctor_get(v___x_227_, 4);
v_counters_231_ = lean_ctor_get(v___x_227_, 5);
v_splitDiags_232_ = lean_ctor_get(v___x_227_, 6);
v_ematchDiags_233_ = lean_ctor_get(v___x_227_, 7);
v_lawfulEqCmpMap_234_ = lean_ctor_get(v___x_227_, 8);
v_reflCmpMap_235_ = lean_ctor_get(v___x_227_, 9);
v_anchors_236_ = lean_ctor_get(v___x_227_, 10);
v_fvarAnchors_237_ = lean_ctor_get(v___x_227_, 11);
v_instanceMap_238_ = lean_ctor_get(v___x_227_, 12);
v_hoistedDecls_239_ = lean_ctor_get(v___x_227_, 13);
v_proofInfos_240_ = lean_ctor_get(v___x_227_, 14);
v_numBranches_241_ = lean_ctor_get(v___x_227_, 15);
v_isSharedCheck_250_ = !lean_is_exclusive(v___x_227_);
if (v_isSharedCheck_250_ == 0)
{
lean_object* v_unused_251_; lean_object* v_unused_252_; 
v_unused_251_ = lean_ctor_get(v___x_227_, 3);
lean_dec(v_unused_251_);
v_unused_252_ = lean_ctor_get(v___x_227_, 2);
lean_dec(v_unused_252_);
v___x_243_ = v___x_227_;
v_isShared_244_ = v_isSharedCheck_250_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_numBranches_241_);
lean_inc(v_proofInfos_240_);
lean_inc(v_hoistedDecls_239_);
lean_inc(v_instanceMap_238_);
lean_inc(v_fvarAnchors_237_);
lean_inc(v_anchors_236_);
lean_inc(v_reflCmpMap_235_);
lean_inc(v_lawfulEqCmpMap_234_);
lean_inc(v_ematchDiags_233_);
lean_inc(v_splitDiags_232_);
lean_inc(v_counters_231_);
lean_inc(v_lastTag_230_);
lean_inc(v_simp_229_);
lean_inc(v_congrThms_228_);
lean_dec(v___x_227_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_250_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_246_; 
if (v_isShared_244_ == 0)
{
lean_ctor_set(v___x_243_, 3, v_snd_226_);
lean_ctor_set(v___x_243_, 2, v_fst_225_);
v___x_246_ = v___x_243_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_congrThms_228_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_simp_229_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v_fst_225_);
lean_ctor_set(v_reuseFailAlloc_249_, 3, v_snd_226_);
lean_ctor_set(v_reuseFailAlloc_249_, 4, v_lastTag_230_);
lean_ctor_set(v_reuseFailAlloc_249_, 5, v_counters_231_);
lean_ctor_set(v_reuseFailAlloc_249_, 6, v_splitDiags_232_);
lean_ctor_set(v_reuseFailAlloc_249_, 7, v_ematchDiags_233_);
lean_ctor_set(v_reuseFailAlloc_249_, 8, v_lawfulEqCmpMap_234_);
lean_ctor_set(v_reuseFailAlloc_249_, 9, v_reflCmpMap_235_);
lean_ctor_set(v_reuseFailAlloc_249_, 10, v_anchors_236_);
lean_ctor_set(v_reuseFailAlloc_249_, 11, v_fvarAnchors_237_);
lean_ctor_set(v_reuseFailAlloc_249_, 12, v_instanceMap_238_);
lean_ctor_set(v_reuseFailAlloc_249_, 13, v_hoistedDecls_239_);
lean_ctor_set(v_reuseFailAlloc_249_, 14, v_proofInfos_240_);
lean_ctor_set(v_reuseFailAlloc_249_, 15, v_numBranches_241_);
v___x_246_ = v_reuseFailAlloc_249_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; uint8_t v_tag_248_; 
v___x_247_ = lean_st_ref_put(v___y_186_, v___x_246_);
v_tag_248_ = 0;
struct lean_results_1 _res = {v_fst_224_, v_tag_248_};
return _res;
}
}
}
else
{
uint8_t v_tag_253_; 
v_tag_253_ = 1;
struct lean_results_1 _res = {v___y_221_, v_tag_253_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___boxed(lean_object* v_e_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0(v_e_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
lean_dec(v___y_257_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore(lean_object* v_e_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_){
_start:
{
lean_object* v___f_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
v___f_280_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___boxed), 11, 1);
lean_closure_set(v___f_280_, 0, v_e_269_);
v___x_281_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_277_);
v___x_282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___closed__0));
v___x_283_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v___x_282_, v___x_281_, v___f_280_, v___x_283_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
lean_dec_ref(v___x_281_);
struct lean_results_1 _res = {v___y_284_, v___y_285_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___boxed(lean_object* v_e_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore(v_e_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v_res_297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_297_, 0, _res.v0);
}
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
return v_res_297_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0(void){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; 
v___x_298_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0);
v___x_299_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_299_, 0, v___x_298_);
return v___x_299_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_300_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__0);
v___x_301_ = lean_unsigned_to_nat(0u);
v___x_302_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v___x_300_);
lean_ctor_set(v___x_302_, 2, v___x_300_);
return v___x_302_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0(lean_object* v_e_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
lean_object* v___y_314_; uint8_t v___y_315_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_foldProjs(v_e_303_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
lean_object* v___y_316_; uint8_t v___y_317_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_preprocessExpr(v___y_314_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
lean_object* v___x_318_; lean_object* v_congrThms_319_; lean_object* v_simp_320_; lean_object* v_symSimp_321_; lean_object* v_symDSimp_322_; lean_object* v_lastTag_323_; lean_object* v_counters_324_; lean_object* v_splitDiags_325_; lean_object* v_ematchDiags_326_; lean_object* v_lawfulEqCmpMap_327_; lean_object* v_reflCmpMap_328_; lean_object* v_anchors_329_; lean_object* v_fvarAnchors_330_; lean_object* v_instanceMap_331_; lean_object* v_hoistedDecls_332_; lean_object* v_proofInfos_333_; lean_object* v_numBranches_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_379_; 
v___x_318_ = lean_st_ref_take(v___y_306_);
v_congrThms_319_ = lean_ctor_get(v___x_318_, 0);
v_simp_320_ = lean_ctor_get(v___x_318_, 1);
v_symSimp_321_ = lean_ctor_get(v___x_318_, 2);
v_symDSimp_322_ = lean_ctor_get(v___x_318_, 3);
v_lastTag_323_ = lean_ctor_get(v___x_318_, 4);
v_counters_324_ = lean_ctor_get(v___x_318_, 5);
v_splitDiags_325_ = lean_ctor_get(v___x_318_, 6);
v_ematchDiags_326_ = lean_ctor_get(v___x_318_, 7);
v_lawfulEqCmpMap_327_ = lean_ctor_get(v___x_318_, 8);
v_reflCmpMap_328_ = lean_ctor_get(v___x_318_, 9);
v_anchors_329_ = lean_ctor_get(v___x_318_, 10);
v_fvarAnchors_330_ = lean_ctor_get(v___x_318_, 11);
v_instanceMap_331_ = lean_ctor_get(v___x_318_, 12);
v_hoistedDecls_332_ = lean_ctor_get(v___x_318_, 13);
v_proofInfos_333_ = lean_ctor_get(v___x_318_, 14);
v_numBranches_334_ = lean_ctor_get(v___x_318_, 15);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_318_);
if (v_isSharedCheck_379_ == 0)
{
v___x_336_ = v___x_318_;
v_isShared_337_ = v_isSharedCheck_379_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_numBranches_334_);
lean_inc(v_proofInfos_333_);
lean_inc(v_hoistedDecls_332_);
lean_inc(v_instanceMap_331_);
lean_inc(v_fvarAnchors_330_);
lean_inc(v_anchors_329_);
lean_inc(v_reflCmpMap_328_);
lean_inc(v_lawfulEqCmpMap_327_);
lean_inc(v_ematchDiags_326_);
lean_inc(v_splitDiags_325_);
lean_inc(v_counters_324_);
lean_inc(v_lastTag_323_);
lean_inc(v_symDSimp_322_);
lean_inc(v_symSimp_321_);
lean_inc(v_simp_320_);
lean_inc(v_congrThms_319_);
lean_dec(v___x_318_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_379_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___closed__1);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 3, v___x_338_);
v___x_340_ = v___x_336_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v_congrThms_319_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v_simp_320_);
lean_ctor_set(v_reuseFailAlloc_378_, 2, v_symSimp_321_);
lean_ctor_set(v_reuseFailAlloc_378_, 3, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_378_, 4, v_lastTag_323_);
lean_ctor_set(v_reuseFailAlloc_378_, 5, v_counters_324_);
lean_ctor_set(v_reuseFailAlloc_378_, 6, v_splitDiags_325_);
lean_ctor_set(v_reuseFailAlloc_378_, 7, v_ematchDiags_326_);
lean_ctor_set(v_reuseFailAlloc_378_, 8, v_lawfulEqCmpMap_327_);
lean_ctor_set(v_reuseFailAlloc_378_, 9, v_reflCmpMap_328_);
lean_ctor_set(v_reuseFailAlloc_378_, 10, v_anchors_329_);
lean_ctor_set(v_reuseFailAlloc_378_, 11, v_fvarAnchors_330_);
lean_ctor_set(v_reuseFailAlloc_378_, 12, v_instanceMap_331_);
lean_ctor_set(v_reuseFailAlloc_378_, 13, v_hoistedDecls_332_);
lean_ctor_set(v_reuseFailAlloc_378_, 14, v_proofInfos_333_);
lean_ctor_set(v_reuseFailAlloc_378_, 15, v_numBranches_334_);
v___x_340_ = v_reuseFailAlloc_378_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_object* v___x_341_; lean_object* v_symDSimpMethods_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_341_ = lean_st_ref_put(v___y_306_, v___x_340_);
v_symDSimpMethods_342_ = lean_ctor_get(v___y_305_, 3);
lean_inc(v___y_316_);
v___x_343_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_dsimp___boxed), 11, 1);
lean_closure_set(v___x_343_, 0, v___y_316_);
v___x_344_ = ((lean_object*)(l_Lean_Meta_Grind_symNorm___closed__1));
lean_inc_ref(v_symDSimpMethods_342_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_DSimpM_run___redArg(v___x_343_, v_symDSimpMethods_342_, v___x_344_, v_symDSimp_322_, v___y_307_, v___y_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v_fst_347_; lean_object* v_snd_348_; lean_object* v___x_349_; lean_object* v_congrThms_350_; lean_object* v_simp_351_; lean_object* v_symSimp_352_; lean_object* v_lastTag_353_; lean_object* v_counters_354_; lean_object* v_splitDiags_355_; lean_object* v_ematchDiags_356_; lean_object* v_lawfulEqCmpMap_357_; lean_object* v_reflCmpMap_358_; lean_object* v_anchors_359_; lean_object* v_fvarAnchors_360_; lean_object* v_instanceMap_361_; lean_object* v_hoistedDecls_362_; lean_object* v_proofInfos_363_; lean_object* v_numBranches_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_375_; 
v_fst_347_ = lean_ctor_get(v___y_345_, 0);
lean_inc(v_fst_347_);
v_snd_348_ = lean_ctor_get(v___y_345_, 1);
lean_inc(v_snd_348_);
lean_dec(v___y_345_);
v___x_349_ = lean_st_ref_take(v___y_306_);
v_congrThms_350_ = lean_ctor_get(v___x_349_, 0);
v_simp_351_ = lean_ctor_get(v___x_349_, 1);
v_symSimp_352_ = lean_ctor_get(v___x_349_, 2);
v_lastTag_353_ = lean_ctor_get(v___x_349_, 4);
v_counters_354_ = lean_ctor_get(v___x_349_, 5);
v_splitDiags_355_ = lean_ctor_get(v___x_349_, 6);
v_ematchDiags_356_ = lean_ctor_get(v___x_349_, 7);
v_lawfulEqCmpMap_357_ = lean_ctor_get(v___x_349_, 8);
v_reflCmpMap_358_ = lean_ctor_get(v___x_349_, 9);
v_anchors_359_ = lean_ctor_get(v___x_349_, 10);
v_fvarAnchors_360_ = lean_ctor_get(v___x_349_, 11);
v_instanceMap_361_ = lean_ctor_get(v___x_349_, 12);
v_hoistedDecls_362_ = lean_ctor_get(v___x_349_, 13);
v_proofInfos_363_ = lean_ctor_get(v___x_349_, 14);
v_numBranches_364_ = lean_ctor_get(v___x_349_, 15);
v_isSharedCheck_375_ = !lean_is_exclusive(v___x_349_);
if (v_isSharedCheck_375_ == 0)
{
lean_object* v_unused_376_; 
v_unused_376_ = lean_ctor_get(v___x_349_, 3);
lean_dec(v_unused_376_);
v___x_366_ = v___x_349_;
v_isShared_367_ = v_isSharedCheck_375_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_numBranches_364_);
lean_inc(v_proofInfos_363_);
lean_inc(v_hoistedDecls_362_);
lean_inc(v_instanceMap_361_);
lean_inc(v_fvarAnchors_360_);
lean_inc(v_anchors_359_);
lean_inc(v_reflCmpMap_358_);
lean_inc(v_lawfulEqCmpMap_357_);
lean_inc(v_ematchDiags_356_);
lean_inc(v_splitDiags_355_);
lean_inc(v_counters_354_);
lean_inc(v_lastTag_353_);
lean_inc(v_symSimp_352_);
lean_inc(v_simp_351_);
lean_inc(v_congrThms_350_);
lean_dec(v___x_349_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_375_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 3, v_snd_348_);
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_congrThms_350_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_simp_351_);
lean_ctor_set(v_reuseFailAlloc_374_, 2, v_symSimp_352_);
lean_ctor_set(v_reuseFailAlloc_374_, 3, v_snd_348_);
lean_ctor_set(v_reuseFailAlloc_374_, 4, v_lastTag_353_);
lean_ctor_set(v_reuseFailAlloc_374_, 5, v_counters_354_);
lean_ctor_set(v_reuseFailAlloc_374_, 6, v_splitDiags_355_);
lean_ctor_set(v_reuseFailAlloc_374_, 7, v_ematchDiags_356_);
lean_ctor_set(v_reuseFailAlloc_374_, 8, v_lawfulEqCmpMap_357_);
lean_ctor_set(v_reuseFailAlloc_374_, 9, v_reflCmpMap_358_);
lean_ctor_set(v_reuseFailAlloc_374_, 10, v_anchors_359_);
lean_ctor_set(v_reuseFailAlloc_374_, 11, v_fvarAnchors_360_);
lean_ctor_set(v_reuseFailAlloc_374_, 12, v_instanceMap_361_);
lean_ctor_set(v_reuseFailAlloc_374_, 13, v_hoistedDecls_362_);
lean_ctor_set(v_reuseFailAlloc_374_, 14, v_proofInfos_363_);
lean_ctor_set(v_reuseFailAlloc_374_, 15, v_numBranches_364_);
v___x_369_ = v_reuseFailAlloc_374_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_370_; 
v___x_370_ = lean_st_ref_put(v___y_306_, v___x_369_);
if (lean_obj_tag(v_fst_347_) == 0)
{
uint8_t v_tag_371_; 
lean_dec_ref_known(v_fst_347_, 0);
v_tag_371_ = 0;
struct lean_results_1 _res = {v___y_316_, v_tag_371_};
return _res;
}
else
{
lean_object* v_e_x27_372_; uint8_t v_tag_373_; 
lean_dec(v___y_316_);
v_e_x27_372_ = lean_ctor_get(v_fst_347_, 0);
lean_inc_ref(v_e_x27_372_);
lean_dec_ref_known(v_fst_347_, 1);
v_tag_373_ = 0;
struct lean_results_1 _res = {v_e_x27_372_, v_tag_373_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_377_; 
lean_dec(v___y_316_);
v_tag_377_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_377_};
return _res;
}
}
}
}
else
{
struct lean_results_1 _res = {v___y_316_, v___y_317_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_314_, v___y_315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___boxed(lean_object* v_e_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_res_391_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0(v_e_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
v_res_391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_391_, 0, _res.v0);
}
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
return v_res_391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore(lean_object* v_e_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v___f_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___y_408_; uint8_t v___y_409_; 
v___f_404_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___lam__0___boxed), 11, 1);
lean_closure_set(v___f_404_, 0, v_e_393_);
v___x_405_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_401_);
v___x_406_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___closed__0));
v___x_407_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v___x_406_, v___x_405_, v___f_404_, v___x_407_, v_a_394_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
lean_dec_ref(v___x_405_);
struct lean_results_1 _res = {v___y_408_, v___y_409_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___boxed(lean_object* v_e_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore(v_e_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
lean_dec(v_a_413_);
lean_dec_ref(v_a_412_);
lean_dec(v_a_411_);
return v_res_421_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_box(0);
v___x_423_ = lean_unsigned_to_nat(16u);
v___x_424_ = lean_mk_array(v___x_423_, v___x_422_);
return v___x_424_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1(void){
_start:
{
lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
v___x_425_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__0);
v___x_426_ = lean_unsigned_to_nat(0u);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v___x_425_);
return v___x_427_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2(void){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_428_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___lam__0___closed__0);
v___x_429_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_429_, 0, v___x_428_);
return v___x_429_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; uint8_t v___x_432_; lean_object* v___x_433_; 
v___x_430_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2);
v___x_431_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1);
v___x_432_ = 1;
v___x_433_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_433_, 0, v___x_431_);
lean_ctor_set(v___x_433_, 1, v___x_430_);
lean_ctor_set_uint8(v___x_433_, sizeof(void*)*2, v___x_432_);
return v___x_433_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_434_ = lean_unsigned_to_nat(0u);
v___x_435_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___x_434_);
return v___x_436_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5(void){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_437_ = lean_unsigned_to_nat(32u);
v___x_438_ = lean_mk_empty_array_with_capacity(v___x_437_);
v___x_439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_439_, 0, v___x_438_);
return v___x_439_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6(void){
_start:
{
size_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; 
v___x_440_ = ((size_t)5ULL);
v___x_441_ = lean_unsigned_to_nat(0u);
v___x_442_ = lean_unsigned_to_nat(32u);
v___x_443_ = lean_mk_empty_array_with_capacity(v___x_442_);
v___x_444_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__5);
v___x_445_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_445_, 0, v___x_444_);
lean_ctor_set(v___x_445_, 1, v___x_443_);
lean_ctor_set(v___x_445_, 2, v___x_441_);
lean_ctor_set(v___x_445_, 3, v___x_441_);
lean_ctor_set_usize(v___x_445_, 4, v___x_440_);
return v___x_445_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__6);
v___x_447_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__2);
v___x_448_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
lean_ctor_set(v___x_448_, 1, v___x_447_);
lean_ctor_set(v___x_448_, 2, v___x_447_);
lean_ctor_set(v___x_448_, 3, v___x_446_);
return v___x_448_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8(void){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_449_ = lean_box(0);
v___x_450_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__7);
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__4);
v___x_453_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__1);
v___x_454_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__3);
v___x_455_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
lean_ctor_set(v___x_455_, 1, v___x_453_);
lean_ctor_set(v___x_455_, 2, v___x_453_);
lean_ctor_set(v___x_455_, 3, v___x_453_);
lean_ctor_set(v___x_455_, 4, v___x_452_);
lean_ctor_set(v___x_455_, 5, v___x_451_);
lean_ctor_set(v___x_455_, 6, v___x_450_);
lean_ctor_set(v___x_455_, 7, v___x_451_);
lean_ctor_set(v___x_455_, 8, v___x_449_);
lean_ctor_set(v___x_455_, 9, v___x_449_);
lean_ctor_set(v___x_455_, 10, v___x_449_);
lean_ctor_set(v___x_455_, 11, v___x_449_);
return v___x_455_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0(lean_object* v_e_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_){
_start:
{
lean_object* v___x_467_; lean_object* v_congrThms_468_; lean_object* v_simp_469_; lean_object* v_symSimp_470_; lean_object* v_symDSimp_471_; lean_object* v_lastTag_472_; lean_object* v_counters_473_; lean_object* v_splitDiags_474_; lean_object* v_ematchDiags_475_; lean_object* v_lawfulEqCmpMap_476_; lean_object* v_reflCmpMap_477_; lean_object* v_anchors_478_; lean_object* v_fvarAnchors_479_; lean_object* v_instanceMap_480_; lean_object* v_hoistedDecls_481_; lean_object* v_proofInfos_482_; lean_object* v_numBranches_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_525_; 
v___x_467_ = lean_st_ref_take(v___y_459_);
v_congrThms_468_ = lean_ctor_get(v___x_467_, 0);
v_simp_469_ = lean_ctor_get(v___x_467_, 1);
v_symSimp_470_ = lean_ctor_get(v___x_467_, 2);
v_symDSimp_471_ = lean_ctor_get(v___x_467_, 3);
v_lastTag_472_ = lean_ctor_get(v___x_467_, 4);
v_counters_473_ = lean_ctor_get(v___x_467_, 5);
v_splitDiags_474_ = lean_ctor_get(v___x_467_, 6);
v_ematchDiags_475_ = lean_ctor_get(v___x_467_, 7);
v_lawfulEqCmpMap_476_ = lean_ctor_get(v___x_467_, 8);
v_reflCmpMap_477_ = lean_ctor_get(v___x_467_, 9);
v_anchors_478_ = lean_ctor_get(v___x_467_, 10);
v_fvarAnchors_479_ = lean_ctor_get(v___x_467_, 11);
v_instanceMap_480_ = lean_ctor_get(v___x_467_, 12);
v_hoistedDecls_481_ = lean_ctor_get(v___x_467_, 13);
v_proofInfos_482_ = lean_ctor_get(v___x_467_, 14);
v_numBranches_483_ = lean_ctor_get(v___x_467_, 15);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_525_ == 0)
{
v___x_485_ = v___x_467_;
v_isShared_486_ = v_isSharedCheck_525_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_numBranches_483_);
lean_inc(v_proofInfos_482_);
lean_inc(v_hoistedDecls_481_);
lean_inc(v_instanceMap_480_);
lean_inc(v_fvarAnchors_479_);
lean_inc(v_anchors_478_);
lean_inc(v_reflCmpMap_477_);
lean_inc(v_lawfulEqCmpMap_476_);
lean_inc(v_ematchDiags_475_);
lean_inc(v_splitDiags_474_);
lean_inc(v_counters_473_);
lean_inc(v_lastTag_472_);
lean_inc(v_symDSimp_471_);
lean_inc(v_symSimp_470_);
lean_inc(v_simp_469_);
lean_inc(v_congrThms_468_);
lean_dec(v___x_467_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_525_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_487_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 1, v___x_487_);
v___x_489_ = v___x_485_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_congrThms_468_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v___x_487_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_symSimp_470_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_symDSimp_471_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v_lastTag_472_);
lean_ctor_set(v_reuseFailAlloc_524_, 5, v_counters_473_);
lean_ctor_set(v_reuseFailAlloc_524_, 6, v_splitDiags_474_);
lean_ctor_set(v_reuseFailAlloc_524_, 7, v_ematchDiags_475_);
lean_ctor_set(v_reuseFailAlloc_524_, 8, v_lawfulEqCmpMap_476_);
lean_ctor_set(v_reuseFailAlloc_524_, 9, v_reflCmpMap_477_);
lean_ctor_set(v_reuseFailAlloc_524_, 10, v_anchors_478_);
lean_ctor_set(v_reuseFailAlloc_524_, 11, v_fvarAnchors_479_);
lean_ctor_set(v_reuseFailAlloc_524_, 12, v_instanceMap_480_);
lean_ctor_set(v_reuseFailAlloc_524_, 13, v_hoistedDecls_481_);
lean_ctor_set(v_reuseFailAlloc_524_, 14, v_proofInfos_482_);
lean_ctor_set(v_reuseFailAlloc_524_, 15, v_numBranches_483_);
v___x_489_ = v_reuseFailAlloc_524_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
lean_object* v___x_490_; lean_object* v_simp_491_; lean_object* v_simpMethods_492_; lean_object* v___y_493_; uint8_t v___y_494_; 
v___x_490_ = lean_st_ref_put(v___y_459_, v___x_489_);
v_simp_491_ = lean_ctor_get(v___y_458_, 0);
v_simpMethods_492_ = lean_ctor_get(v___y_458_, 1);
lean_inc_ref(v_simpMethods_492_);
lean_inc_ref(v_simp_491_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mainCore(v_e_456_, v_simp_491_, v_simp_469_, v_simpMethods_492_, v___y_462_, v___y_463_, v___y_464_, v___y_465_);
v___y_493_ = _res.v0;
v___y_494_ = _res.v1;
}
if (v___y_494_ == 0)
{
lean_object* v_fst_495_; lean_object* v_snd_496_; lean_object* v___x_497_; lean_object* v_congrThms_498_; lean_object* v_symSimp_499_; lean_object* v_symDSimp_500_; lean_object* v_lastTag_501_; lean_object* v_counters_502_; lean_object* v_splitDiags_503_; lean_object* v_ematchDiags_504_; lean_object* v_lawfulEqCmpMap_505_; lean_object* v_reflCmpMap_506_; lean_object* v_anchors_507_; lean_object* v_fvarAnchors_508_; lean_object* v_instanceMap_509_; lean_object* v_hoistedDecls_510_; lean_object* v_proofInfos_511_; lean_object* v_numBranches_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_521_; 
v_fst_495_ = lean_ctor_get(v___y_493_, 0);
lean_inc(v_fst_495_);
v_snd_496_ = lean_ctor_get(v___y_493_, 1);
lean_inc(v_snd_496_);
lean_dec(v___y_493_);
v___x_497_ = lean_st_ref_take(v___y_459_);
v_congrThms_498_ = lean_ctor_get(v___x_497_, 0);
v_symSimp_499_ = lean_ctor_get(v___x_497_, 2);
v_symDSimp_500_ = lean_ctor_get(v___x_497_, 3);
v_lastTag_501_ = lean_ctor_get(v___x_497_, 4);
v_counters_502_ = lean_ctor_get(v___x_497_, 5);
v_splitDiags_503_ = lean_ctor_get(v___x_497_, 6);
v_ematchDiags_504_ = lean_ctor_get(v___x_497_, 7);
v_lawfulEqCmpMap_505_ = lean_ctor_get(v___x_497_, 8);
v_reflCmpMap_506_ = lean_ctor_get(v___x_497_, 9);
v_anchors_507_ = lean_ctor_get(v___x_497_, 10);
v_fvarAnchors_508_ = lean_ctor_get(v___x_497_, 11);
v_instanceMap_509_ = lean_ctor_get(v___x_497_, 12);
v_hoistedDecls_510_ = lean_ctor_get(v___x_497_, 13);
v_proofInfos_511_ = lean_ctor_get(v___x_497_, 14);
v_numBranches_512_ = lean_ctor_get(v___x_497_, 15);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_497_);
if (v_isSharedCheck_521_ == 0)
{
lean_object* v_unused_522_; 
v_unused_522_ = lean_ctor_get(v___x_497_, 1);
lean_dec(v_unused_522_);
v___x_514_ = v___x_497_;
v_isShared_515_ = v_isSharedCheck_521_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_numBranches_512_);
lean_inc(v_proofInfos_511_);
lean_inc(v_hoistedDecls_510_);
lean_inc(v_instanceMap_509_);
lean_inc(v_fvarAnchors_508_);
lean_inc(v_anchors_507_);
lean_inc(v_reflCmpMap_506_);
lean_inc(v_lawfulEqCmpMap_505_);
lean_inc(v_ematchDiags_504_);
lean_inc(v_splitDiags_503_);
lean_inc(v_counters_502_);
lean_inc(v_lastTag_501_);
lean_inc(v_symDSimp_500_);
lean_inc(v_symSimp_499_);
lean_inc(v_congrThms_498_);
lean_dec(v___x_497_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_521_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
lean_ctor_set(v___x_514_, 1, v_snd_496_);
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_congrThms_498_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_snd_496_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_symSimp_499_);
lean_ctor_set(v_reuseFailAlloc_520_, 3, v_symDSimp_500_);
lean_ctor_set(v_reuseFailAlloc_520_, 4, v_lastTag_501_);
lean_ctor_set(v_reuseFailAlloc_520_, 5, v_counters_502_);
lean_ctor_set(v_reuseFailAlloc_520_, 6, v_splitDiags_503_);
lean_ctor_set(v_reuseFailAlloc_520_, 7, v_ematchDiags_504_);
lean_ctor_set(v_reuseFailAlloc_520_, 8, v_lawfulEqCmpMap_505_);
lean_ctor_set(v_reuseFailAlloc_520_, 9, v_reflCmpMap_506_);
lean_ctor_set(v_reuseFailAlloc_520_, 10, v_anchors_507_);
lean_ctor_set(v_reuseFailAlloc_520_, 11, v_fvarAnchors_508_);
lean_ctor_set(v_reuseFailAlloc_520_, 12, v_instanceMap_509_);
lean_ctor_set(v_reuseFailAlloc_520_, 13, v_hoistedDecls_510_);
lean_ctor_set(v_reuseFailAlloc_520_, 14, v_proofInfos_511_);
lean_ctor_set(v_reuseFailAlloc_520_, 15, v_numBranches_512_);
v___x_517_ = v_reuseFailAlloc_520_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; uint8_t v_tag_519_; 
v___x_518_ = lean_st_ref_put(v___y_459_, v___x_517_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v_fst_495_, v_tag_519_};
return _res;
}
}
}
else
{
uint8_t v_tag_523_; 
v_tag_523_ = 1;
struct lean_results_1 _res = {v___y_493_, v_tag_523_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___boxed(lean_object* v_e_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v_res_537_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0(v_e_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
v_res_537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_537_, 0, _res.v0);
}
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
return v_res_537_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore(lean_object* v_e_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_){
_start:
{
lean_object* v___f_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___y_553_; uint8_t v___y_554_; 
v___f_549_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___boxed), 11, 1);
lean_closure_set(v___f_549_, 0, v_e_538_);
v___x_550_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_546_);
v___x_551_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore___closed__0));
v___x_552_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v___x_551_, v___x_550_, v___f_549_, v___x_552_, v_a_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_, v_a_544_, v_a_545_, v_a_546_, v_a_547_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
lean_dec_ref(v___x_550_);
struct lean_results_1 _res = {v___y_553_, v___y_554_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___boxed(lean_object* v_e_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_){
_start:
{
lean_object* v_res_566_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore(v_e_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v_a_564_);
lean_dec_ref(v_a_563_);
lean_dec(v_a_562_);
lean_dec_ref(v_a_561_);
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
return v_res_566_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0(lean_object* v_e_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
lean_object* v___x_578_; lean_object* v_congrThms_579_; lean_object* v_simp_580_; lean_object* v_symSimp_581_; lean_object* v_symDSimp_582_; lean_object* v_lastTag_583_; lean_object* v_counters_584_; lean_object* v_splitDiags_585_; lean_object* v_ematchDiags_586_; lean_object* v_lawfulEqCmpMap_587_; lean_object* v_reflCmpMap_588_; lean_object* v_anchors_589_; lean_object* v_fvarAnchors_590_; lean_object* v_instanceMap_591_; lean_object* v_hoistedDecls_592_; lean_object* v_proofInfos_593_; lean_object* v_numBranches_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_638_; 
v___x_578_ = lean_st_ref_take(v___y_570_);
v_congrThms_579_ = lean_ctor_get(v___x_578_, 0);
v_simp_580_ = lean_ctor_get(v___x_578_, 1);
v_symSimp_581_ = lean_ctor_get(v___x_578_, 2);
v_symDSimp_582_ = lean_ctor_get(v___x_578_, 3);
v_lastTag_583_ = lean_ctor_get(v___x_578_, 4);
v_counters_584_ = lean_ctor_get(v___x_578_, 5);
v_splitDiags_585_ = lean_ctor_get(v___x_578_, 6);
v_ematchDiags_586_ = lean_ctor_get(v___x_578_, 7);
v_lawfulEqCmpMap_587_ = lean_ctor_get(v___x_578_, 8);
v_reflCmpMap_588_ = lean_ctor_get(v___x_578_, 9);
v_anchors_589_ = lean_ctor_get(v___x_578_, 10);
v_fvarAnchors_590_ = lean_ctor_get(v___x_578_, 11);
v_instanceMap_591_ = lean_ctor_get(v___x_578_, 12);
v_hoistedDecls_592_ = lean_ctor_get(v___x_578_, 13);
v_proofInfos_593_ = lean_ctor_get(v___x_578_, 14);
v_numBranches_594_ = lean_ctor_get(v___x_578_, 15);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_578_);
if (v_isSharedCheck_638_ == 0)
{
v___x_596_ = v___x_578_;
v_isShared_597_ = v_isSharedCheck_638_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_numBranches_594_);
lean_inc(v_proofInfos_593_);
lean_inc(v_hoistedDecls_592_);
lean_inc(v_instanceMap_591_);
lean_inc(v_fvarAnchors_590_);
lean_inc(v_anchors_589_);
lean_inc(v_reflCmpMap_588_);
lean_inc(v_lawfulEqCmpMap_587_);
lean_inc(v_ematchDiags_586_);
lean_inc(v_splitDiags_585_);
lean_inc(v_counters_584_);
lean_inc(v_lastTag_583_);
lean_inc(v_symDSimp_582_);
lean_inc(v_symSimp_581_);
lean_inc(v_simp_580_);
lean_inc(v_congrThms_579_);
lean_dec(v___x_578_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_638_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_598_ = lean_unsigned_to_nat(32u);
v___x_599_ = lean_mk_empty_array_with_capacity(v___x_598_);
lean_dec_ref(v___x_599_);
v___x_600_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8, &l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore___lam__0___closed__8);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v___x_600_);
v___x_602_ = v___x_596_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_congrThms_579_);
lean_ctor_set(v_reuseFailAlloc_637_, 1, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_637_, 2, v_symSimp_581_);
lean_ctor_set(v_reuseFailAlloc_637_, 3, v_symDSimp_582_);
lean_ctor_set(v_reuseFailAlloc_637_, 4, v_lastTag_583_);
lean_ctor_set(v_reuseFailAlloc_637_, 5, v_counters_584_);
lean_ctor_set(v_reuseFailAlloc_637_, 6, v_splitDiags_585_);
lean_ctor_set(v_reuseFailAlloc_637_, 7, v_ematchDiags_586_);
lean_ctor_set(v_reuseFailAlloc_637_, 8, v_lawfulEqCmpMap_587_);
lean_ctor_set(v_reuseFailAlloc_637_, 9, v_reflCmpMap_588_);
lean_ctor_set(v_reuseFailAlloc_637_, 10, v_anchors_589_);
lean_ctor_set(v_reuseFailAlloc_637_, 11, v_fvarAnchors_590_);
lean_ctor_set(v_reuseFailAlloc_637_, 12, v_instanceMap_591_);
lean_ctor_set(v_reuseFailAlloc_637_, 13, v_hoistedDecls_592_);
lean_ctor_set(v_reuseFailAlloc_637_, 14, v_proofInfos_593_);
lean_ctor_set(v_reuseFailAlloc_637_, 15, v_numBranches_594_);
v___x_602_ = v_reuseFailAlloc_637_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; lean_object* v_simp_604_; lean_object* v_simpMethods_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v___x_603_ = lean_st_ref_put(v___y_570_, v___x_602_);
v_simp_604_ = lean_ctor_get(v___y_569_, 0);
v_simpMethods_605_ = lean_ctor_get(v___y_569_, 1);
lean_inc_ref(v_simpMethods_605_);
lean_inc_ref(v_simp_604_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_dsimpMainCore(v_e_567_, v_simp_604_, v_simp_580_, v_simpMethods_605_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v_fst_608_; lean_object* v_snd_609_; lean_object* v___x_610_; lean_object* v_congrThms_611_; lean_object* v_symSimp_612_; lean_object* v_symDSimp_613_; lean_object* v_lastTag_614_; lean_object* v_counters_615_; lean_object* v_splitDiags_616_; lean_object* v_ematchDiags_617_; lean_object* v_lawfulEqCmpMap_618_; lean_object* v_reflCmpMap_619_; lean_object* v_anchors_620_; lean_object* v_fvarAnchors_621_; lean_object* v_instanceMap_622_; lean_object* v_hoistedDecls_623_; lean_object* v_proofInfos_624_; lean_object* v_numBranches_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_634_; 
v_fst_608_ = lean_ctor_get(v___y_606_, 0);
lean_inc(v_fst_608_);
v_snd_609_ = lean_ctor_get(v___y_606_, 1);
lean_inc(v_snd_609_);
lean_dec(v___y_606_);
v___x_610_ = lean_st_ref_take(v___y_570_);
v_congrThms_611_ = lean_ctor_get(v___x_610_, 0);
v_symSimp_612_ = lean_ctor_get(v___x_610_, 2);
v_symDSimp_613_ = lean_ctor_get(v___x_610_, 3);
v_lastTag_614_ = lean_ctor_get(v___x_610_, 4);
v_counters_615_ = lean_ctor_get(v___x_610_, 5);
v_splitDiags_616_ = lean_ctor_get(v___x_610_, 6);
v_ematchDiags_617_ = lean_ctor_get(v___x_610_, 7);
v_lawfulEqCmpMap_618_ = lean_ctor_get(v___x_610_, 8);
v_reflCmpMap_619_ = lean_ctor_get(v___x_610_, 9);
v_anchors_620_ = lean_ctor_get(v___x_610_, 10);
v_fvarAnchors_621_ = lean_ctor_get(v___x_610_, 11);
v_instanceMap_622_ = lean_ctor_get(v___x_610_, 12);
v_hoistedDecls_623_ = lean_ctor_get(v___x_610_, 13);
v_proofInfos_624_ = lean_ctor_get(v___x_610_, 14);
v_numBranches_625_ = lean_ctor_get(v___x_610_, 15);
v_isSharedCheck_634_ = !lean_is_exclusive(v___x_610_);
if (v_isSharedCheck_634_ == 0)
{
lean_object* v_unused_635_; 
v_unused_635_ = lean_ctor_get(v___x_610_, 1);
lean_dec(v_unused_635_);
v___x_627_ = v___x_610_;
v_isShared_628_ = v_isSharedCheck_634_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_numBranches_625_);
lean_inc(v_proofInfos_624_);
lean_inc(v_hoistedDecls_623_);
lean_inc(v_instanceMap_622_);
lean_inc(v_fvarAnchors_621_);
lean_inc(v_anchors_620_);
lean_inc(v_reflCmpMap_619_);
lean_inc(v_lawfulEqCmpMap_618_);
lean_inc(v_ematchDiags_617_);
lean_inc(v_splitDiags_616_);
lean_inc(v_counters_615_);
lean_inc(v_lastTag_614_);
lean_inc(v_symDSimp_613_);
lean_inc(v_symSimp_612_);
lean_inc(v_congrThms_611_);
lean_dec(v___x_610_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_634_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_630_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 1, v_snd_609_);
v___x_630_ = v___x_627_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_congrThms_611_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_snd_609_);
lean_ctor_set(v_reuseFailAlloc_633_, 2, v_symSimp_612_);
lean_ctor_set(v_reuseFailAlloc_633_, 3, v_symDSimp_613_);
lean_ctor_set(v_reuseFailAlloc_633_, 4, v_lastTag_614_);
lean_ctor_set(v_reuseFailAlloc_633_, 5, v_counters_615_);
lean_ctor_set(v_reuseFailAlloc_633_, 6, v_splitDiags_616_);
lean_ctor_set(v_reuseFailAlloc_633_, 7, v_ematchDiags_617_);
lean_ctor_set(v_reuseFailAlloc_633_, 8, v_lawfulEqCmpMap_618_);
lean_ctor_set(v_reuseFailAlloc_633_, 9, v_reflCmpMap_619_);
lean_ctor_set(v_reuseFailAlloc_633_, 10, v_anchors_620_);
lean_ctor_set(v_reuseFailAlloc_633_, 11, v_fvarAnchors_621_);
lean_ctor_set(v_reuseFailAlloc_633_, 12, v_instanceMap_622_);
lean_ctor_set(v_reuseFailAlloc_633_, 13, v_hoistedDecls_623_);
lean_ctor_set(v_reuseFailAlloc_633_, 14, v_proofInfos_624_);
lean_ctor_set(v_reuseFailAlloc_633_, 15, v_numBranches_625_);
v___x_630_ = v_reuseFailAlloc_633_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_631_; uint8_t v_tag_632_; 
v___x_631_ = lean_st_ref_put(v___y_570_, v___x_630_);
v_tag_632_ = 0;
struct lean_results_1 _res = {v_fst_608_, v_tag_632_};
return _res;
}
}
}
else
{
uint8_t v_tag_636_; 
v_tag_636_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_636_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0___boxed(lean_object* v_e_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v_res_650_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0(v_e_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore(lean_object* v_e_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
lean_object* v___f_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___y_666_; uint8_t v___y_667_; 
v___f_662_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___lam__0___boxed), 11, 1);
lean_closure_set(v___f_662_, 0, v_e_651_);
v___x_663_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_659_);
v___x_664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore___closed__0));
v___x_665_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00__private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore_spec__0___redArg(v___x_664_, v___x_663_, v___f_662_, v___x_665_, v_a_652_, v_a_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
lean_dec_ref(v___x_663_);
struct lean_results_1 _res = {v___y_666_, v___y_667_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore___boxed(lean_object* v_e_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_){
_start:
{
lean_object* v_res_679_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore(v_e_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_);
v_res_679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_679_, 0, _res.v0);
}
lean_dec(v_a_677_);
lean_dec_ref(v_a_676_);
lean_dec(v_a_675_);
lean_dec_ref(v_a_674_);
lean_dec(v_a_673_);
lean_dec_ref(v_a_672_);
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
lean_dec(v_a_669_);
return v_res_679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_simpCore(lean_object* v_e_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_){
_start:
{
lean_object* v___y_691_; uint8_t v___y_692_; uint8_t v___x_693_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isLegacyNormalizer___redArg(v_a_688_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
v___x_693_ = lean_unbox(v___y_691_);
lean_dec(v___y_691_);
if (v___x_693_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symSimpCore(v_e_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_);
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacySimpCore(v_e_680_, v_a_681_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_simpCore___boxed(lean_object* v_e_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpCore(v_e_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_, v_a_704_, v_a_705_, v_a_706_, v_a_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v_a_707_);
lean_dec_ref(v_a_706_);
lean_dec(v_a_705_);
lean_dec_ref(v_a_704_);
lean_dec(v_a_703_);
lean_dec_ref(v_a_702_);
lean_dec(v_a_701_);
lean_dec_ref(v_a_700_);
lean_dec(v_a_699_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_dsimpCore(lean_object* v_e_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_){
_start:
{
lean_object* v___y_721_; uint8_t v___y_722_; uint8_t v___x_723_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isLegacyNormalizer___redArg(v_a_718_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
v___x_723_ = lean_unbox(v___y_721_);
lean_dec(v___y_721_);
if (v___x_723_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_symDSimpCore(v_e_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_);
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Simp_0__Lean_Meta_Grind_legacyDSimpCore(v_e_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_dsimpCore___boxed(lean_object* v_e_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
lean_object* v_res_739_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_dsimpCore(v_e_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_);
v_res_739_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_739_, 0, _res.v0);
}
lean_dec(v_a_737_);
lean_dec_ref(v_a_736_);
lean_dec(v_a_735_);
lean_dec_ref(v_a_734_);
lean_dec(v_a_733_);
lean_dec_ref(v_a_732_);
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
return v_res_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(lean_object* v_e_740_, lean_object* v___y_741_){
_start:
{
uint8_t v___x_743_; 
v___x_743_ = l_Lean_Expr_hasMVar(v_e_740_);
if (v___x_743_ == 0)
{
uint8_t v_tag_744_; 
v_tag_744_ = 0;
struct lean_results_1 _res = {v_e_740_, v_tag_744_};
return _res;
}
else
{
lean_object* v___x_745_; lean_object* v_mctx_746_; lean_object* v___x_747_; lean_object* v_fst_748_; lean_object* v_snd_749_; lean_object* v___x_750_; lean_object* v_cache_751_; lean_object* v_zetaDeltaFVarIds_752_; lean_object* v_postponed_753_; lean_object* v_diag_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_763_; 
v___x_745_ = lean_st_ref_get(v___y_741_);
v_mctx_746_ = lean_ctor_get(v___x_745_, 0);
lean_inc_ref(v_mctx_746_);
lean_dec(v___x_745_);
v___x_747_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_740_, v_mctx_746_);
v_fst_748_ = lean_ctor_get(v___x_747_, 0);
lean_inc(v_fst_748_);
v_snd_749_ = lean_ctor_get(v___x_747_, 1);
lean_inc(v_snd_749_);
lean_dec_ref(v___x_747_);
v___x_750_ = lean_st_ref_take(v___y_741_);
v_cache_751_ = lean_ctor_get(v___x_750_, 1);
v_zetaDeltaFVarIds_752_ = lean_ctor_get(v___x_750_, 2);
v_postponed_753_ = lean_ctor_get(v___x_750_, 3);
v_diag_754_ = lean_ctor_get(v___x_750_, 4);
v_isSharedCheck_763_ = !lean_is_exclusive(v___x_750_);
if (v_isSharedCheck_763_ == 0)
{
lean_object* v_unused_764_; 
v_unused_764_ = lean_ctor_get(v___x_750_, 0);
lean_dec(v_unused_764_);
v___x_756_ = v___x_750_;
v_isShared_757_ = v_isSharedCheck_763_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_diag_754_);
lean_inc(v_postponed_753_);
lean_inc(v_zetaDeltaFVarIds_752_);
lean_inc(v_cache_751_);
lean_dec(v___x_750_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_763_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v_snd_749_);
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v_snd_749_);
lean_ctor_set(v_reuseFailAlloc_762_, 1, v_cache_751_);
lean_ctor_set(v_reuseFailAlloc_762_, 2, v_zetaDeltaFVarIds_752_);
lean_ctor_set(v_reuseFailAlloc_762_, 3, v_postponed_753_);
lean_ctor_set(v_reuseFailAlloc_762_, 4, v_diag_754_);
v___x_759_ = v_reuseFailAlloc_762_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v___x_760_; uint8_t v_tag_761_; 
v___x_760_ = lean_st_ref_put(v___y_741_, v___x_759_);
v_tag_761_ = 0;
struct lean_results_1 _res = {v_fst_748_, v_tag_761_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg___boxed(lean_object* v_e_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(v_e_765_, v___y_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v___y_766_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0(lean_object* v_e_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(v_e_769_, v___y_777_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___boxed(lean_object* v_e_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0(v_e_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec(v___y_784_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1(lean_object* v_msgData_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; lean_object* v_env_803_; uint8_t v___x_804_; lean_object* v_env_805_; lean_object* v___x_806_; lean_object* v_toCold_807_; lean_object* v_mctx_808_; lean_object* v_lctx_809_; lean_object* v_options_810_; lean_object* v___x_811_; lean_object* v___x_812_; uint8_t v_tag_813_; 
v___x_802_ = lean_st_ref_get(v___y_800_);
v_env_803_ = lean_ctor_get(v___x_802_, 0);
lean_inc_ref(v_env_803_);
lean_dec(v___x_802_);
v___x_804_ = 0;
v_env_805_ = l_Lean_Environment_setRecordingDeps(v_env_803_, v___x_804_);
v___x_806_ = lean_st_ref_get(v___y_798_);
v_toCold_807_ = lean_ctor_get(v___y_799_, 0);
v_mctx_808_ = lean_ctor_get(v___x_806_, 0);
lean_inc_ref(v_mctx_808_);
lean_dec(v___x_806_);
v_lctx_809_ = lean_ctor_get(v___y_797_, 2);
v_options_810_ = lean_ctor_get(v_toCold_807_, 2);
lean_inc_ref(v_options_810_);
lean_inc_ref(v_lctx_809_);
v___x_811_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_811_, 0, v_env_805_);
lean_ctor_set(v___x_811_, 1, v_mctx_808_);
lean_ctor_set(v___x_811_, 2, v_lctx_809_);
lean_ctor_set(v___x_811_, 3, v_options_810_);
v___x_812_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_812_, 0, v___x_811_);
lean_ctor_set(v___x_812_, 1, v_msgData_796_);
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1___boxed(lean_object* v_msgData_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
lean_object* v_res_820_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1(v_msgData_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_820_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
return v_res_820_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(lean_object* v_cls_824_, lean_object* v_msg_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_){
_start:
{
lean_object* v_ref_831_; lean_object* v___y_832_; uint8_t v___y_833_; lean_object* v___x_834_; lean_object* v_traceState_835_; lean_object* v_env_836_; lean_object* v_nextMacroScope_837_; lean_object* v_ngen_838_; lean_object* v_auxDeclNGen_839_; lean_object* v_cache_840_; lean_object* v_recordedDeps_841_; lean_object* v_messages_842_; lean_object* v_infoState_843_; lean_object* v_snapshotTasks_844_; lean_object* v___x_846_; uint8_t v_isShared_847_; uint8_t v_isSharedCheck_872_; 
v_ref_831_ = lean_ctor_get(v___y_828_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1_spec__1(v_msg_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
v___x_834_ = lean_st_ref_take(v___y_829_);
v_traceState_835_ = lean_ctor_get(v___x_834_, 4);
v_env_836_ = lean_ctor_get(v___x_834_, 0);
v_nextMacroScope_837_ = lean_ctor_get(v___x_834_, 1);
v_ngen_838_ = lean_ctor_get(v___x_834_, 2);
v_auxDeclNGen_839_ = lean_ctor_get(v___x_834_, 3);
v_cache_840_ = lean_ctor_get(v___x_834_, 5);
v_recordedDeps_841_ = lean_ctor_get(v___x_834_, 6);
v_messages_842_ = lean_ctor_get(v___x_834_, 7);
v_infoState_843_ = lean_ctor_get(v___x_834_, 8);
v_snapshotTasks_844_ = lean_ctor_get(v___x_834_, 9);
v_isSharedCheck_872_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_872_ == 0)
{
v___x_846_ = v___x_834_;
v_isShared_847_ = v_isSharedCheck_872_;
goto v_resetjp_845_;
}
else
{
lean_inc(v_snapshotTasks_844_);
lean_inc(v_infoState_843_);
lean_inc(v_messages_842_);
lean_inc(v_recordedDeps_841_);
lean_inc(v_cache_840_);
lean_inc(v_traceState_835_);
lean_inc(v_auxDeclNGen_839_);
lean_inc(v_ngen_838_);
lean_inc(v_nextMacroScope_837_);
lean_inc(v_env_836_);
lean_dec(v___x_834_);
v___x_846_ = lean_box(0);
v_isShared_847_ = v_isSharedCheck_872_;
goto v_resetjp_845_;
}
v_resetjp_845_:
{
uint64_t v_tid_848_; lean_object* v_traces_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_871_; 
v_tid_848_ = lean_ctor_get_uint64(v_traceState_835_, sizeof(void*)*1);
v_traces_849_ = lean_ctor_get(v_traceState_835_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v_traceState_835_);
if (v_isSharedCheck_871_ == 0)
{
v___x_851_ = v_traceState_835_;
v_isShared_852_ = v_isSharedCheck_871_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_traces_849_);
lean_dec(v_traceState_835_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_871_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_854_; double v___x_855_; uint8_t v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_864_; 
v___x_853_ = lean_box(0);
v___x_854_ = lean_box(0);
v___x_855_ = lean_float_of_bits(0ULL);
v___x_856_ = 0;
v___x_857_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__0));
v___x_858_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_858_, 0, v_cls_824_);
lean_ctor_set(v___x_858_, 1, v___x_854_);
lean_ctor_set(v___x_858_, 2, v___x_857_);
lean_ctor_set_float(v___x_858_, sizeof(void*)*3, v___x_855_);
lean_ctor_set_float(v___x_858_, sizeof(void*)*3 + 8, v___x_855_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*3 + 16, v___x_856_);
v___x_859_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___closed__1));
v___x_860_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_860_, 0, v___x_858_);
lean_ctor_set(v___x_860_, 1, v___y_832_);
lean_ctor_set(v___x_860_, 2, v___x_859_);
lean_inc(v_ref_831_);
v___x_861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_861_, 0, v_ref_831_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v___x_862_ = l_Lean_PersistentArray_push___redArg(v_traces_849_, v___x_861_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 0, v___x_862_);
v___x_864_ = v___x_851_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v___x_862_);
lean_ctor_set_uint64(v_reuseFailAlloc_870_, sizeof(void*)*1, v_tid_848_);
v___x_864_ = v_reuseFailAlloc_870_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_866_; 
if (v_isShared_847_ == 0)
{
lean_ctor_set(v___x_846_, 4, v___x_864_);
v___x_866_ = v___x_846_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_env_836_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_nextMacroScope_837_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_ngen_838_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_auxDeclNGen_839_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_869_, 5, v_cache_840_);
lean_ctor_set(v_reuseFailAlloc_869_, 6, v_recordedDeps_841_);
lean_ctor_set(v_reuseFailAlloc_869_, 7, v_messages_842_);
lean_ctor_set(v_reuseFailAlloc_869_, 8, v_infoState_843_);
lean_ctor_set(v_reuseFailAlloc_869_, 9, v_snapshotTasks_844_);
v___x_866_ = v_reuseFailAlloc_869_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_867_; uint8_t v_tag_868_; 
v___x_867_ = lean_st_ref_put(v___y_829_, v___x_866_);
v_tag_868_ = 0;
struct lean_results_1 _res = {v___x_853_, v_tag_868_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg___boxed(lean_object* v_cls_873_, lean_object* v_msg_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(v_cls_873_, v_msg_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
return v_res_880_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_preprocessImpl___closed__5(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = ((lean_object*)(l_Lean_Meta_Grind_preprocessImpl___closed__2));
v___x_890_ = ((lean_object*)(l_Lean_Meta_Grind_preprocessImpl___closed__4));
v___x_891_ = l_Lean_Name_append(v___x_890_, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_preprocessImpl___closed__7(void){
_start:
{
lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_893_ = ((lean_object*)(l_Lean_Meta_Grind_preprocessImpl___closed__6));
v___x_894_ = l_Lean_stringToMessageData(v___x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* lean_grind_preprocess(lean_object* v_e_895_, lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v___y_907_; uint8_t v___y_908_; lean_object* v___x_909_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(v_e_895_, v_a_903_);
v___y_907_ = _res.v0;
v___y_908_ = _res.v1;
}
lean_inc(v___y_907_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpCore(v___y_907_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___x_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_909_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_909_) == 0)
{
lean_object* v_a_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_1011_; 
v_a_910_ = lean_ctor_get(v___x_909_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v___x_909_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_912_ = v___x_909_;
v_isShared_913_ = v_isSharedCheck_1011_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_a_910_);
lean_dec(v___x_909_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_1011_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v_expr_914_; lean_object* v___y_915_; uint8_t v___y_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v_expr_914_ = lean_ctor_get(v_a_910_, 0);
lean_inc_ref(v_expr_914_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(v_expr_914_, v_a_903_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_915_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
lean_object* v___y_919_; uint8_t v___y_920_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_abstractNestedProofs___redArg(v___y_917_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
lean_object* v___y_921_; uint8_t v___y_922_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markNestedSubsingletons(v___y_919_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData(v___y_921_, v_a_904_, v_a_905_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_object* v___y_925_; uint8_t v___y_926_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_foldProjs(v___y_923_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
lean_object* v___y_927_; uint8_t v___y_928_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_normalizeLevels(v___y_925_, v_a_904_, v_a_905_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
lean_object* v___x_929_; 
lean_del_object(v___x_912_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseSimpMatchDiscrsOnly(v___y_927_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___x_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_929_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_929_) == 0)
{
lean_object* v_a_930_; lean_object* v___x_931_; 
v_a_930_ = lean_ctor_get(v___x_929_, 0);
lean_inc_n(v_a_930_, 2);
lean_dec_ref_known(v___x_929_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_mkEqTrans(v_a_910_, v_a_930_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___x_931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_931_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_931_) == 0)
{
lean_object* v_a_932_; lean_object* v_expr_933_; lean_object* v___x_934_; 
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref_known(v___x_931_, 1);
v_expr_933_ = lean_ctor_get(v_a_930_, 0);
lean_inc_ref(v_expr_933_);
lean_dec(v_a_930_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_replacePreMatchCond(v_expr_933_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___x_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_934_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_934_) == 0)
{
lean_object* v_a_935_; lean_object* v___x_937_; uint8_t v_isShared_938_; uint8_t v_isSharedCheck_992_; 
v_a_935_ = lean_ctor_get(v___x_934_, 0);
v_isSharedCheck_992_ = !lean_is_exclusive(v___x_934_);
if (v_isSharedCheck_992_ == 0)
{
v___x_937_ = v___x_934_;
v_isShared_938_ = v_isSharedCheck_992_;
goto v_resetjp_936_;
}
else
{
lean_inc(v_a_935_);
lean_dec(v___x_934_);
v___x_937_ = lean_box(0);
v_isShared_938_ = v_isSharedCheck_992_;
goto v_resetjp_936_;
}
v_resetjp_936_:
{
lean_object* v___x_939_; 
lean_inc(v_a_935_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_mkEqTrans(v_a_932_, v_a_935_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___x_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_939_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_939_) == 0)
{
lean_object* v_a_940_; lean_object* v___x_942_; uint8_t v_isShared_943_; uint8_t v_isSharedCheck_991_; 
v_a_940_ = lean_ctor_get(v___x_939_, 0);
v_isSharedCheck_991_ = !lean_is_exclusive(v___x_939_);
if (v_isSharedCheck_991_ == 0)
{
v___x_942_ = v___x_939_;
v_isShared_943_ = v_isSharedCheck_991_;
goto v_resetjp_941_;
}
else
{
lean_inc(v_a_940_);
lean_dec(v___x_939_);
v___x_942_ = lean_box(0);
v_isShared_943_ = v_isSharedCheck_991_;
goto v_resetjp_941_;
}
v_resetjp_941_:
{
lean_object* v_expr_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v_expr_944_ = lean_ctor_get(v_a_935_, 0);
lean_inc_ref(v_expr_944_);
lean_dec(v_a_935_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_expr_944_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
lean_object* v___y_947_; uint8_t v___y_948_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_945_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_947_ = _res.v0;
v___y_948_ = _res.v1;
}
if (v___y_948_ == 0)
{
lean_object* v_toCold_963_; lean_object* v_options_964_; uint8_t v_hasTrace_965_; 
v_toCold_963_ = lean_ctor_get(v_a_904_, 0);
v_options_964_ = lean_ctor_get(v_toCold_963_, 2);
v_hasTrace_965_ = lean_ctor_get_uint8(v_options_964_, sizeof(void*)*1);
if (v_hasTrace_965_ == 0)
{
lean_del_object(v___x_937_);
lean_dec(v___y_907_);
goto v___jp_949_;
}
else
{
lean_object* v_inheritedTraceOptions_966_; lean_object* v___x_967_; lean_object* v___x_968_; uint8_t v___x_969_; 
v_inheritedTraceOptions_966_ = lean_ctor_get(v_toCold_963_, 11);
v___x_967_ = ((lean_object*)(l_Lean_Meta_Grind_preprocessImpl___closed__2));
v___x_968_ = lean_obj_once(&l_Lean_Meta_Grind_preprocessImpl___closed__5, &l_Lean_Meta_Grind_preprocessImpl___closed__5_once, _init_l_Lean_Meta_Grind_preprocessImpl___closed__5);
v___x_969_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_966_, v_options_964_, v___x_968_);
if (v___x_969_ == 0)
{
lean_del_object(v___x_937_);
lean_dec(v___y_907_);
goto v___jp_949_;
}
else
{
lean_object* v___y_970_; uint8_t v___y_971_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
if (v___y_971_ == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___y_977_; uint8_t v___y_978_; 
lean_dec(v___y_970_);
v___x_972_ = l_Lean_MessageData_ofExpr(v___y_907_);
v___x_973_ = lean_obj_once(&l_Lean_Meta_Grind_preprocessImpl___closed__7, &l_Lean_Meta_Grind_preprocessImpl___closed__7_once, _init_l_Lean_Meta_Grind_preprocessImpl___closed__7);
v___x_974_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_974_, 0, v___x_972_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
lean_inc(v___y_947_);
v___x_975_ = l_Lean_MessageData_ofExpr(v___y_947_);
v___x_976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_974_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(v___x_967_, v___x_976_, v_a_902_, v_a_903_, v_a_904_, v_a_905_);
v___y_977_ = _res.v0;
v___y_978_ = _res.v1;
}
if (v___y_978_ == 0)
{
lean_dec(v___y_977_);
lean_del_object(v___x_937_);
goto v___jp_949_;
}
else
{
lean_object* v___x_980_; 
lean_dec(v___y_947_);
lean_del_object(v___x_942_);
lean_dec(v_a_940_);
if (v_isShared_938_ == 0)
{
lean_ctor_set_tag(v___x_937_, 1);
lean_ctor_set(v___x_937_, 0, v___y_977_);
v___x_980_ = v___x_937_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___y_977_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
else
{
lean_object* v___x_983_; 
lean_dec(v___y_947_);
lean_del_object(v___x_942_);
lean_dec(v_a_940_);
lean_dec(v___y_907_);
if (v_isShared_938_ == 0)
{
lean_ctor_set_tag(v___x_937_, 1);
lean_ctor_set(v___x_937_, 0, v___y_970_);
v___x_983_ = v___x_937_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___y_970_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
v___jp_949_:
{
lean_object* v_proof_x3f_950_; uint8_t v_cache_951_; lean_object* v___x_953_; uint8_t v_isShared_954_; uint8_t v_isSharedCheck_961_; 
v_proof_x3f_950_ = lean_ctor_get(v_a_940_, 1);
v_cache_951_ = lean_ctor_get_uint8(v_a_940_, sizeof(void*)*2);
v_isSharedCheck_961_ = !lean_is_exclusive(v_a_940_);
if (v_isSharedCheck_961_ == 0)
{
lean_object* v_unused_962_; 
v_unused_962_ = lean_ctor_get(v_a_940_, 0);
lean_dec(v_unused_962_);
v___x_953_ = v_a_940_;
v_isShared_954_ = v_isSharedCheck_961_;
goto v_resetjp_952_;
}
else
{
lean_inc(v_proof_x3f_950_);
lean_dec(v_a_940_);
v___x_953_ = lean_box(0);
v_isShared_954_ = v_isSharedCheck_961_;
goto v_resetjp_952_;
}
v_resetjp_952_:
{
lean_object* v___x_956_; 
if (v_isShared_954_ == 0)
{
lean_ctor_set(v___x_953_, 0, v___y_947_);
v___x_956_ = v___x_953_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___y_947_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v_proof_x3f_950_);
lean_ctor_set_uint8(v_reuseFailAlloc_960_, sizeof(void*)*2, v_cache_951_);
v___x_956_ = v_reuseFailAlloc_960_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
lean_object* v___x_958_; 
if (v_isShared_943_ == 0)
{
lean_ctor_set(v___x_942_, 0, v___x_956_);
v___x_958_ = v___x_942_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_959_; 
v_reuseFailAlloc_959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_959_, 0, v___x_956_);
v___x_958_ = v_reuseFailAlloc_959_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
return v___x_958_;
}
}
}
}
}
else
{
lean_object* v___x_986_; 
lean_dec(v_a_940_);
lean_del_object(v___x_937_);
lean_dec(v___y_907_);
if (v_isShared_943_ == 0)
{
lean_ctor_set_tag(v___x_942_, 1);
lean_ctor_set(v___x_942_, 0, v___y_947_);
v___x_986_ = v___x_942_;
goto v_reusejp_985_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v___y_947_);
v___x_986_ = v_reuseFailAlloc_987_;
goto v_reusejp_985_;
}
v_reusejp_985_:
{
return v___x_986_;
}
}
}
else
{
lean_object* v___x_989_; 
lean_dec(v_a_940_);
lean_del_object(v___x_937_);
lean_dec(v___y_907_);
if (v_isShared_943_ == 0)
{
lean_ctor_set_tag(v___x_942_, 1);
lean_ctor_set(v___x_942_, 0, v___y_945_);
v___x_989_ = v___x_942_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_990_; 
v_reuseFailAlloc_990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_990_, 0, v___y_945_);
v___x_989_ = v_reuseFailAlloc_990_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
return v___x_989_;
}
}
}
}
else
{
lean_del_object(v___x_937_);
lean_dec(v_a_935_);
lean_dec(v___y_907_);
return v___x_939_;
}
}
}
else
{
lean_dec(v_a_932_);
lean_dec(v___y_907_);
return v___x_934_;
}
}
else
{
lean_dec(v_a_930_);
lean_dec(v___y_907_);
return v___x_931_;
}
}
else
{
lean_dec(v_a_910_);
lean_dec(v___y_907_);
return v___x_929_;
}
}
else
{
lean_object* v___x_994_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_927_);
v___x_994_ = v___x_912_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_995_; 
v_reuseFailAlloc_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_995_, 0, v___y_927_);
v___x_994_ = v_reuseFailAlloc_995_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
return v___x_994_;
}
}
}
else
{
lean_object* v___x_997_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_925_);
v___x_997_ = v___x_912_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v___y_925_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
else
{
lean_object* v___x_1000_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_923_);
v___x_1000_ = v___x_912_;
goto v_reusejp_999_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v___y_923_);
v___x_1000_ = v_reuseFailAlloc_1001_;
goto v_reusejp_999_;
}
v_reusejp_999_:
{
return v___x_1000_;
}
}
}
else
{
lean_object* v___x_1003_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_921_);
v___x_1003_ = v___x_912_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v___y_921_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
else
{
lean_object* v___x_1006_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_919_);
v___x_1006_ = v___x_912_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___y_919_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
}
else
{
lean_object* v___x_1009_; 
lean_dec(v_a_910_);
lean_dec(v___y_907_);
if (v_isShared_913_ == 0)
{
lean_ctor_set_tag(v___x_912_, 1);
lean_ctor_set(v___x_912_, 0, v___y_917_);
v___x_1009_ = v___x_912_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___y_917_);
v___x_1009_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
return v___x_1009_;
}
}
}
}
else
{
lean_dec(v___y_907_);
return v___x_909_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessImpl___boxed(lean_object* v_e_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_){
_start:
{
lean_object* v_res_1024_; 
v_res_1024_ = lean_grind_preprocess(v_e_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_, v_a_1022_);
lean_dec(v_a_1022_);
lean_dec_ref(v_a_1021_);
lean_dec(v_a_1020_);
lean_dec_ref(v_a_1019_);
lean_dec(v_a_1018_);
lean_dec_ref(v_a_1017_);
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec(v_a_1013_);
return v_res_1024_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1(lean_object* v_cls_1025_, lean_object* v_msg_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(v_cls_1025_, v_msg_1026_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___boxed(lean_object* v_cls_1040_, lean_object* v_msg_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v_res_1053_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1(v_cls_1040_, v_msg_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_, v___y_1051_);
v_res_1053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1053_, 0, _res.v0);
}
lean_dec(v___y_1051_);
lean_dec_ref(v___y_1050_);
lean_dec(v___y_1049_);
lean_dec_ref(v___y_1048_);
lean_dec(v___y_1047_);
lean_dec_ref(v___y_1046_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec(v___y_1042_);
return v_res_1053_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__3(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1060_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__2));
v___x_1061_ = ((lean_object*)(l_Lean_Meta_Grind_preprocessImpl___closed__4));
v___x_1062_ = l_Lean_Name_append(v___x_1061_, v___x_1060_);
return v___x_1062_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__5(void){
_start:
{
lean_object* v___x_1064_; lean_object* v___x_1065_; 
v___x_1064_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__4));
v___x_1065_ = l_Lean_stringToMessageData(v___x_1064_);
return v___x_1065_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__10(void){
_start:
{
lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1074_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__9));
v___x_1075_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__8));
v___x_1076_ = l_Lean_mkConst(v___x_1075_, v___x_1074_);
return v___x_1076_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_pushNewFact_x27(lean_object* v_prop_1077_, lean_object* v_proof_1078_, lean_object* v_generation_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v___x_1091_; 
lean_inc_ref(v_prop_1077_);
v___x_1091_ = lean_grind_preprocess(v_prop_1077_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_);
if (lean_ptr_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; lean_object* v_expr_1093_; lean_object* v_proof_x3f_1094_; lean_object* v___y_1096_; 
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1092_);
lean_dec_ref_known(v___x_1091_, 1);
v_expr_1093_ = lean_ctor_get(v_a_1092_, 0);
lean_inc_ref(v_expr_1093_);
v_proof_x3f_1094_ = lean_ctor_get(v_a_1092_, 1);
lean_inc(v_proof_x3f_1094_);
lean_dec(v_a_1092_);
if (lean_obj_tag(v_proof_x3f_1094_) == 1)
{
lean_object* v_val_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v_val_1117_ = lean_ctor_get(v_proof_x3f_1094_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v_proof_x3f_1094_, 1);
v___x_1118_ = lean_obj_once(&l_Lean_Meta_Grind_pushNewFact_x27___closed__10, &l_Lean_Meta_Grind_pushNewFact_x27___closed__10_once, _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__10);
lean_inc_ref(v_expr_1093_);
lean_inc_ref(v_prop_1077_);
v___x_1119_ = l_Lean_mkApp4(v___x_1118_, v_prop_1077_, v_expr_1093_, v_val_1117_, v_proof_1078_);
v___y_1096_ = v___x_1119_;
goto v___jp_1095_;
}
else
{
lean_dec(v_proof_x3f_1094_);
v___y_1096_ = v_proof_1078_;
goto v___jp_1095_;
}
v___jp_1095_:
{
lean_object* v_toCold_1097_; lean_object* v_options_1098_; uint8_t v_hasTrace_1099_; 
v_toCold_1097_ = lean_ctor_get(v_a_1088_, 0);
v_options_1098_ = lean_ctor_get(v_toCold_1097_, 2);
v_hasTrace_1099_ = lean_ctor_get_uint8(v_options_1098_, sizeof(void*)*1);
if (v_hasTrace_1099_ == 0)
{
lean_dec_ref(v_prop_1077_);
return l_Lean_Meta_Grind_pushNewFactCore___redArg(v_expr_1093_, v___y_1096_, v_generation_1079_, v_a_1080_);
}
else
{
lean_object* v_inheritedTraceOptions_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_inheritedTraceOptions_1102_ = lean_ctor_get(v_toCold_1097_, 11);
v___x_1103_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__2));
v___x_1104_ = lean_obj_once(&l_Lean_Meta_Grind_pushNewFact_x27___closed__3, &l_Lean_Meta_Grind_pushNewFact_x27___closed__3_once, _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__3);
v___x_1105_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1102_, v_options_1098_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_dec_ref(v_prop_1077_);
return l_Lean_Meta_Grind_pushNewFactCore___redArg(v_expr_1093_, v___y_1096_, v_generation_1079_, v_a_1080_);
}
else
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___y_1113_; uint8_t v___y_1114_; 
v___x_1108_ = l_Lean_MessageData_ofExpr(v_prop_1077_);
v___x_1109_ = lean_obj_once(&l_Lean_Meta_Grind_pushNewFact_x27___closed__5, &l_Lean_Meta_Grind_pushNewFact_x27___closed__5_once, _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__5);
v___x_1110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1108_);
lean_ctor_set(v___x_1110_, 1, v___x_1109_);
lean_inc_ref(v_expr_1093_);
v___x_1111_ = l_Lean_MessageData_ofExpr(v_expr_1093_);
v___x_1112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1112_, 0, v___x_1110_);
lean_ctor_set(v___x_1112_, 1, v___x_1111_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(v___x_1103_, v___x_1112_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_);
v___y_1113_ = _res.v0;
v___y_1114_ = _res.v1;
}
if (v___y_1114_ == 0)
{
lean_dec(v___y_1113_);
return l_Lean_Meta_Grind_pushNewFactCore___redArg(v_expr_1093_, v___y_1096_, v_generation_1079_, v_a_1080_);
}
else
{
lean_dec_ref(v___y_1096_);
lean_dec_ref(v_expr_1093_);
lean_dec(v_generation_1079_);
struct lean_results_1 _res = {v___y_1113_, v___y_1114_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1120_; uint8_t v_tag_1121_; 
lean_dec(v_generation_1079_);
lean_dec_ref(v_proof_1078_);
lean_dec_ref(v_prop_1077_);
v_a_1120_ = lean_ctor_get(v___x_1091_, 0);
lean_inc(v_a_1120_);
lean_dec_ref_known(v___x_1091_, 1);
v_tag_1121_ = 1;
struct lean_results_1 _res = {v_a_1120_, v_tag_1121_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_pushNewFact_x27___boxed(lean_object* v_prop_1122_, lean_object* v_proof_1123_, lean_object* v_generation_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_){
_start:
{
lean_object* v_res_1136_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushNewFact_x27(v_prop_1122_, v_proof_1123_, v_generation_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
v_res_1136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1136_, 0, _res.v0);
}
lean_dec(v_a_1134_);
lean_dec_ref(v_a_1133_);
lean_dec(v_a_1132_);
lean_dec_ref(v_a_1131_);
lean_dec(v_a_1130_);
lean_dec_ref(v_a_1129_);
lean_dec(v_a_1128_);
lean_dec_ref(v_a_1127_);
lean_dec(v_a_1126_);
lean_dec(v_a_1125_);
return v_res_1136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object* v_proof_1137_, lean_object* v_generation_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v___x_1150_; 
lean_inc_ref(v_proof_1137_);
v___x_1150_ = lean_infer_type(v_proof_1137_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_toCold_1151_; lean_object* v_options_1152_; uint8_t v_hasTrace_1153_; 
v_toCold_1151_ = lean_ctor_get(v_a_1147_, 0);
v_options_1152_ = lean_ctor_get(v_toCold_1151_, 2);
v_hasTrace_1153_ = lean_ctor_get_uint8(v_options_1152_, sizeof(void*)*1);
if (v_hasTrace_1153_ == 0)
{
lean_object* v_a_1154_; 
v_a_1154_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1154_);
lean_dec_ref_known(v___x_1150_, 1);
return l_Lean_Meta_Grind_pushNewFact_x27(v_a_1154_, v_proof_1137_, v_generation_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
}
else
{
lean_object* v_a_1157_; lean_object* v_inheritedTraceOptions_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; uint8_t v___x_1161_; 
v_a_1157_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1157_);
lean_dec_ref_known(v___x_1150_, 1);
v_inheritedTraceOptions_1158_ = lean_ctor_get(v_toCold_1151_, 11);
v___x_1159_ = ((lean_object*)(l_Lean_Meta_Grind_pushNewFact_x27___closed__2));
v___x_1160_ = lean_obj_once(&l_Lean_Meta_Grind_pushNewFact_x27___closed__3, &l_Lean_Meta_Grind_pushNewFact_x27___closed__3_once, _init_l_Lean_Meta_Grind_pushNewFact_x27___closed__3);
v___x_1161_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1158_, v_options_1152_, v___x_1160_);
if (v___x_1161_ == 0)
{
return l_Lean_Meta_Grind_pushNewFact_x27(v_a_1157_, v_proof_1137_, v_generation_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
}
else
{
lean_object* v___x_1164_; lean_object* v___y_1165_; uint8_t v___y_1166_; 
lean_inc(v_a_1157_);
v___x_1164_ = l_Lean_MessageData_ofExpr(v_a_1157_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_preprocessImpl_spec__1___redArg(v___x_1159_, v___x_1164_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
v___y_1165_ = _res.v0;
v___y_1166_ = _res.v1;
}
if (v___y_1166_ == 0)
{
lean_dec(v___y_1165_);
return l_Lean_Meta_Grind_pushNewFact_x27(v_a_1157_, v_proof_1137_, v_generation_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_);
}
else
{
lean_dec(v_a_1157_);
lean_dec(v_generation_1138_);
lean_dec_ref(v_proof_1137_);
struct lean_results_1 _res = {v___y_1165_, v___y_1166_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1169_; uint8_t v_tag_1170_; 
lean_dec(v_generation_1138_);
lean_dec_ref(v_proof_1137_);
v_a_1169_ = lean_ctor_get(v___x_1150_, 0);
lean_inc(v_a_1169_);
lean_dec_ref_known(v___x_1150_, 1);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v_a_1169_, v_tag_1170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_pushNewFact___boxed(lean_object* v_proof_1171_, lean_object* v_generation_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_){
_start:
{
lean_object* v_res_1184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushNewFact(v_proof_1171_, v_generation_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v_a_1182_);
lean_dec_ref(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec_ref(v_a_1179_);
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
lean_dec(v_a_1174_);
lean_dec(v_a_1173_);
return v_res_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object* v_e_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v___y_1196_; uint8_t v___y_1197_; lean_object* v___y_1198_; uint8_t v___y_1199_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_preprocessImpl_spec__0___redArg(v_e_1185_, v_a_1192_);
v___y_1196_ = _res.v0;
v___y_1197_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v___y_1196_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
if (v___y_1199_ == 0)
{
lean_object* v___y_1200_; uint8_t v___y_1201_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markNestedSubsingletons(v___y_1198_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v___y_1200_ = _res.v0;
v___y_1201_ = _res.v1;
}
if (v___y_1201_ == 0)
{
lean_object* v___y_1202_; uint8_t v___y_1203_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_eraseIrrelevantMData(v___y_1200_, v_a_1193_, v_a_1194_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
if (v___y_1203_ == 0)
{
lean_object* v___y_1204_; uint8_t v___y_1205_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_foldProjs(v___y_1202_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v___y_1204_ = _res.v0;
v___y_1205_ = _res.v1;
}
if (v___y_1205_ == 0)
{
lean_object* v___y_1206_; uint8_t v___y_1207_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_normalizeLevels(v___y_1204_, v_a_1193_, v_a_1194_);
v___y_1206_ = _res.v0;
v___y_1207_ = _res.v1;
}
if (v___y_1207_ == 0)
{
lean_object* v___y_1208_; uint8_t v___y_1209_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___y_1206_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v___y_1208_ = _res.v0;
v___y_1209_ = _res.v1;
}
if (v___y_1209_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_1208_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
}
else
{
struct lean_results_1 _res = {v___y_1208_, v___y_1209_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1206_, v___y_1207_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1204_, v___y_1205_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1202_, v___y_1203_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1200_, v___y_1201_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1198_, v___y_1199_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessLight___redArg___boxed(lean_object* v_e_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_){
_start:
{
lean_object* v_res_1223_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v_e_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_);
v_res_1223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1223_, 0, _res.v0);
}
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
lean_dec(v_a_1219_);
lean_dec_ref(v_a_1218_);
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
return v_res_1223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessLight(lean_object* v_e_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_){
_start:
{
return l_Lean_Meta_Grind_preprocessLight___redArg(v_e_1224_, v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessLight___boxed(lean_object* v_e_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight(v_e_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v_a_1248_);
lean_dec_ref(v_a_1247_);
lean_dec(v_a_1246_);
lean_dec_ref(v_a_1245_);
lean_dec(v_a_1244_);
lean_dec_ref(v_a_1243_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec(v_a_1239_);
return v_res_1250_;
}
}
lean_object* runtime_initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MatchDiscrOnly(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Main(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MatchDiscrOnly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_MatchDiscrOnly(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Main(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_MatchDiscrOnly(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_MarkNestedSubsingletons(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
}
#ifdef __cplusplus
}
#endif
