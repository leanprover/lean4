// Lean compiler output
// Module: Lean.Elab.PreDefinition.TerminationHint
// Imports: public import Lean.Parser.Term meta import Lean.Parser.Term import Init.Omega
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
uint8_t l_Lean_Name_isSuffixOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_array_object l_Lean_Elab_instInhabitedTerminationBy_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_instInhabitedTerminationBy_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationBy_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedTerminationBy_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_instInhabitedTerminationBy_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_instInhabitedTerminationBy_default___closed__1 = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationBy_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedTerminationBy_default = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationBy_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedTerminationBy = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationBy_default___closed__1_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedDecreasingBy_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_instInhabitedDecreasingBy_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedDecreasingBy_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedDecreasingBy_default = (const lean_object*)&l_Lean_Elab_instInhabitedDecreasingBy_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedDecreasingBy = (const lean_object*)&l_Lean_Elab_instInhabitedDecreasingBy_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedPartialFixpointType_default;
LEAN_EXPORT uint8_t l_Lean_Elab_instInhabitedPartialFixpointType;
static const lean_ctor_object l_Lean_Elab_instInhabitedPartialFixpoint_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_instInhabitedPartialFixpoint_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedPartialFixpoint_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedPartialFixpoint_default = (const lean_object*)&l_Lean_Elab_instInhabitedPartialFixpoint_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedPartialFixpoint = (const lean_object*)&l_Lean_Elab_instInhabitedPartialFixpoint_default___closed__0_value;
static const lean_ctor_object l_Lean_Elab_instInhabitedTerminationHints_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*6 + 8, .m_other = 6, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_instInhabitedTerminationHints_default___closed__0 = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationHints_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedTerminationHints_default = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationHints_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instInhabitedTerminationHints = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationHints_default___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Elab_isInductiveFixpoint(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_isInductiveFixpoint___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_isCoinductiveFixpoint(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_isCoinductiveFixpoint___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_isPartialFixpoint(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_isPartialFixpoint___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_isLatticeTheoretic(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_isLatticeTheoretic___boxed(lean_object*);
LEAN_EXPORT const lean_object* l_Lean_Elab_TerminationHints_none = (const lean_object*)&l_Lean_Elab_instInhabitedTerminationHints_default___closed__0_value;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5;
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unused termination hints, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__0 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__0_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__1;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "unused `partial_fixpoint`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__2 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__2_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__3;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "unused `coinductive_fixpoint`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__4 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__4_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__5;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "unused `inductive_fixpoint`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__6 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__6_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__7;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "unused `decreasing_by`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__8 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__8_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__9;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "unused `termination_by`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__10 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__10_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__11;
static const lean_string_object l_Lean_Elab_TerminationHints_ensureNone___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "unused `termination_by\?`, function is "};
static const lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__12 = (const lean_object*)&l_Lean_Elab_TerminationHints_ensureNone___closed__12_value;
static lean_once_cell_t l_Lean_Elab_TerminationHints_ensureNone___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationHints_ensureNone___closed__13;
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_ensureNone(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_ensureNone___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_TerminationHints_isNotNone(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_isNotNone___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_rememberExtraParams(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_rememberExtraParams___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " parameters"};
static const lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__0 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1;
static const lean_string_object l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "one parameter"};
static const lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__2 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__2_value)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__3 = (const lean_object*)&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__3_value;
static lean_once_cell_t l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = " bound in `termination_by`, but the body of "};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__0 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__0_value;
static lean_once_cell_t l_Lean_Elab_TerminationBy_checkVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__1;
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " only binds "};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__2 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__2_value;
static lean_once_cell_t l_Lean_Elab_TerminationBy_checkVars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__3;
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__4 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__4_value;
static lean_once_cell_t l_Lean_Elab_TerminationBy_checkVars___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__5;
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__6 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__6_value;
static const lean_ctor_object l_Lean_Elab_TerminationBy_checkVars___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__6_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__7 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__7_value;
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = " (Since Lean v4.6.0, the `termination_by` clause no longer "};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__8 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__8_value;
static lean_once_cell_t l_Lean_Elab_TerminationBy_checkVars___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__9;
static const lean_string_object l_Lean_Elab_TerminationBy_checkVars___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "expects the function name here.)"};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__10 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__10_value;
static const lean_ctor_object l_Lean_Elab_TerminationBy_checkVars___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__10_value)}};
static const lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__11 = (const lean_object*)&l_Lean_Elab_TerminationBy_checkVars___closed__11_value;
static lean_once_cell_t l_Lean_Elab_TerminationBy_checkVars___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_TerminationBy_checkVars___closed__12;
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationBy_checkVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationBy_checkVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "decreasingBy"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unexpected `decreasing_by` syntax"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__1_value;
static lean_once_cell_t l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "partialFixpoint"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__0 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__0_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "coinductiveFixpoint"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__1 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__1_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "inductiveFixpoint"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__2 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__4(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "terminationBy"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__0 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__0_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "terminationBy\?"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__1 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__1_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unexpected `termination_by` syntax"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__2 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__2_value;
static lean_once_cell_t l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "no extra parameters bounds, please omit the `=>`"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__4 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__4_value;
static lean_once_cell_t l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5;
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__5(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Termination"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__2_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "suffix"};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(245, 187, 99, 45, 217, 244, 244, 120)}};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__4_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Unexpected Termination.suffix syntax: "};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__5_value;
static const lean_string_object l_Lean_Elab_elabTerminationHints___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " of kind "};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__6_value;
static const lean_closure_object l_Lean_Elab_elabTerminationHints___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_elabTerminationHints___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__1_value),LEAN_SCALAR_PTR_LITERAL(224, 143, 0, 201, 195, 223, 93, 180)}};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(128, 225, 226, 49, 186, 161, 212, 105)}};
static const lean_ctor_object l_Lean_Elab_elabTerminationHints___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 199, 246, 58, 76, 113, 58, 46)}};
static const lean_object* l_Lean_Elab_elabTerminationHints___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_elabTerminationHints___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorIdx___impl(uint8_t v_x_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_14_ = lean_box(v_x_13_);
v___x_15_ = lean_obj_tag_nat(v___x_14_);
lean_dec(v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorIdx___impl___boxed(lean_object* v_x_16_){
_start:
{
uint8_t v_x_4__boxed_17_; lean_object* v_res_18_; 
v_x_4__boxed_17_ = lean_unbox(v_x_16_);
v_res_18_ = l_Lean_Elab_PartialFixpointType_ctorIdx___impl(v_x_4__boxed_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___redArg(lean_object* v_k_19_){
_start:
{
lean_inc(v_k_19_);
return v_k_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___redArg___boxed(lean_object* v_k_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l_Lean_Elab_PartialFixpointType_ctorElim___redArg(v_k_20_);
lean_dec(v_k_20_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim(lean_object* v_motive_22_, lean_object* v_ctorIdx_23_, uint8_t v_t_24_, lean_object* v_h_25_, lean_object* v_k_26_){
_start:
{
lean_inc(v_k_26_);
return v_k_26_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_ctorElim___boxed(lean_object* v_motive_27_, lean_object* v_ctorIdx_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_k_31_){
_start:
{
uint8_t v_t_boxed_32_; lean_object* v_res_33_; 
v_t_boxed_32_ = lean_unbox(v_t_29_);
v_res_33_ = l_Lean_Elab_PartialFixpointType_ctorElim(v_motive_27_, v_ctorIdx_28_, v_t_boxed_32_, v_h_30_, v_k_31_);
lean_dec(v_k_31_);
lean_dec(v_ctorIdx_28_);
return v_res_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___redArg(lean_object* v_partialFixpoint_34_){
_start:
{
lean_inc(v_partialFixpoint_34_);
return v_partialFixpoint_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___redArg___boxed(lean_object* v_partialFixpoint_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___redArg(v_partialFixpoint_35_);
lean_dec(v_partialFixpoint_35_);
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim(lean_object* v_motive_37_, uint8_t v_t_38_, lean_object* v_h_39_, lean_object* v_partialFixpoint_40_){
_start:
{
lean_inc(v_partialFixpoint_40_);
return v_partialFixpoint_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_partialFixpoint_elim___boxed(lean_object* v_motive_41_, lean_object* v_t_42_, lean_object* v_h_43_, lean_object* v_partialFixpoint_44_){
_start:
{
uint8_t v_t_boxed_45_; lean_object* v_res_46_; 
v_t_boxed_45_ = lean_unbox(v_t_42_);
v_res_46_ = l_Lean_Elab_PartialFixpointType_partialFixpoint_elim(v_motive_41_, v_t_boxed_45_, v_h_43_, v_partialFixpoint_44_);
lean_dec(v_partialFixpoint_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___redArg(lean_object* v_coinductiveFixpoint_47_){
_start:
{
lean_inc(v_coinductiveFixpoint_47_);
return v_coinductiveFixpoint_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___redArg___boxed(lean_object* v_coinductiveFixpoint_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___redArg(v_coinductiveFixpoint_48_);
lean_dec(v_coinductiveFixpoint_48_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim(lean_object* v_motive_50_, uint8_t v_t_51_, lean_object* v_h_52_, lean_object* v_coinductiveFixpoint_53_){
_start:
{
lean_inc(v_coinductiveFixpoint_53_);
return v_coinductiveFixpoint_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim___boxed(lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_coinductiveFixpoint_57_){
_start:
{
uint8_t v_t_boxed_58_; lean_object* v_res_59_; 
v_t_boxed_58_ = lean_unbox(v_t_55_);
v_res_59_ = l_Lean_Elab_PartialFixpointType_coinductiveFixpoint_elim(v_motive_54_, v_t_boxed_58_, v_h_56_, v_coinductiveFixpoint_57_);
lean_dec(v_coinductiveFixpoint_57_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___redArg(lean_object* v_inductiveFixpoint_60_){
_start:
{
lean_inc(v_inductiveFixpoint_60_);
return v_inductiveFixpoint_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___redArg___boxed(lean_object* v_inductiveFixpoint_61_){
_start:
{
lean_object* v_res_62_; 
v_res_62_ = l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___redArg(v_inductiveFixpoint_61_);
lean_dec(v_inductiveFixpoint_61_);
return v_res_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim(lean_object* v_motive_63_, uint8_t v_t_64_, lean_object* v_h_65_, lean_object* v_inductiveFixpoint_66_){
_start:
{
lean_inc(v_inductiveFixpoint_66_);
return v_inductiveFixpoint_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim___boxed(lean_object* v_motive_67_, lean_object* v_t_68_, lean_object* v_h_69_, lean_object* v_inductiveFixpoint_70_){
_start:
{
uint8_t v_t_boxed_71_; lean_object* v_res_72_; 
v_t_boxed_71_ = lean_unbox(v_t_68_);
v_res_72_ = l_Lean_Elab_PartialFixpointType_inductiveFixpoint_elim(v_motive_67_, v_t_boxed_71_, v_h_69_, v_inductiveFixpoint_70_);
lean_dec(v_inductiveFixpoint_70_);
return v_res_72_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedPartialFixpointType_default(void){
_start:
{
uint8_t v___x_73_; 
v___x_73_ = 0;
return v___x_73_;
}
}
static uint8_t _init_l_Lean_Elab_instInhabitedPartialFixpointType(void){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isInductiveFixpoint(uint8_t v_x_88_){
_start:
{
if (v_x_88_ == 2)
{
uint8_t v___x_89_; 
v___x_89_ = 1;
return v___x_89_;
}
else
{
uint8_t v___x_90_; 
v___x_90_ = 0;
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isInductiveFixpoint___boxed(lean_object* v_x_91_){
_start:
{
uint8_t v_x_17__boxed_92_; uint8_t v_res_93_; lean_object* v_r_94_; 
v_x_17__boxed_92_ = lean_unbox(v_x_91_);
v_res_93_ = l_Lean_Elab_isInductiveFixpoint(v_x_17__boxed_92_);
v_r_94_ = lean_box(v_res_93_);
return v_r_94_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isCoinductiveFixpoint(uint8_t v_x_95_){
_start:
{
if (v_x_95_ == 1)
{
uint8_t v___x_96_; 
v___x_96_ = 1;
return v___x_96_;
}
else
{
uint8_t v___x_97_; 
v___x_97_ = 0;
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isCoinductiveFixpoint___boxed(lean_object* v_x_98_){
_start:
{
uint8_t v_x_17__boxed_99_; uint8_t v_res_100_; lean_object* v_r_101_; 
v_x_17__boxed_99_ = lean_unbox(v_x_98_);
v_res_100_ = l_Lean_Elab_isCoinductiveFixpoint(v_x_17__boxed_99_);
v_r_101_ = lean_box(v_res_100_);
return v_r_101_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isPartialFixpoint(uint8_t v_x_102_){
_start:
{
if (v_x_102_ == 0)
{
uint8_t v___x_103_; 
v___x_103_ = 1;
return v___x_103_;
}
else
{
uint8_t v___x_104_; 
v___x_104_ = 0;
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isPartialFixpoint___boxed(lean_object* v_x_105_){
_start:
{
uint8_t v_x_17__boxed_106_; uint8_t v_res_107_; lean_object* v_r_108_; 
v_x_17__boxed_106_ = lean_unbox(v_x_105_);
v_res_107_ = l_Lean_Elab_isPartialFixpoint(v_x_17__boxed_106_);
v_r_108_ = lean_box(v_res_107_);
return v_r_108_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_isLatticeTheoretic(uint8_t v_p_109_){
_start:
{
uint8_t v___x_110_; 
v___x_110_ = l_Lean_Elab_isInductiveFixpoint(v_p_109_);
if (v___x_110_ == 0)
{
uint8_t v___x_111_; 
v___x_111_ = l_Lean_Elab_isCoinductiveFixpoint(v_p_109_);
return v___x_111_;
}
else
{
return v___x_110_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_isLatticeTheoretic___boxed(lean_object* v_p_112_){
_start:
{
uint8_t v_p_boxed_113_; uint8_t v_res_114_; lean_object* v_r_115_; 
v_p_boxed_113_ = lean_unbox(v_p_112_);
v_res_114_ = l_Lean_Elab_isLatticeTheoretic(v_p_boxed_113_);
v_r_115_ = lean_box(v_res_114_);
return v_r_115_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0(void){
_start:
{
lean_object* v___x_117_; 
v___x_117_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_117_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__0);
v___x_119_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
return v___x_119_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_120_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1);
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_122_, 0, v___x_121_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
lean_ctor_set(v___x_122_, 2, v___x_121_);
lean_ctor_set(v___x_122_, 3, v___x_121_);
lean_ctor_set(v___x_122_, 4, v___x_120_);
lean_ctor_set(v___x_122_, 5, v___x_120_);
lean_ctor_set(v___x_122_, 6, v___x_120_);
lean_ctor_set(v___x_122_, 7, v___x_120_);
lean_ctor_set(v___x_122_, 8, v___x_120_);
lean_ctor_set(v___x_122_, 9, v___x_120_);
lean_ctor_set(v___x_122_, 10, v___x_120_);
return v___x_122_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(32u);
v___x_124_ = lean_mk_empty_array_with_capacity(v___x_123_);
v___x_125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_125_, 0, v___x_124_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4(void){
_start:
{
size_t v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_126_ = ((size_t)5ULL);
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_unsigned_to_nat(32u);
v___x_129_ = lean_mk_empty_array_with_capacity(v___x_128_);
v___x_130_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__3);
v___x_131_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_131_, 0, v___x_130_);
lean_ctor_set(v___x_131_, 1, v___x_129_);
lean_ctor_set(v___x_131_, 2, v___x_127_);
lean_ctor_set(v___x_131_, 3, v___x_127_);
lean_ctor_set_usize(v___x_131_, 4, v___x_126_);
return v___x_131_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5(void){
_start:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_132_ = lean_box(1);
v___x_133_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__4);
v___x_134_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__1);
v___x_135_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set(v___x_135_, 1, v___x_133_);
lean_ctor_set(v___x_135_, 2, v___x_132_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1(lean_object* v_msgData_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v___x_140_; lean_object* v_toCold_141_; lean_object* v_env_142_; lean_object* v_options_143_; uint8_t v___x_144_; lean_object* v_env_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_140_ = lean_st_ref_get(v___y_138_);
v_toCold_141_ = lean_ctor_get(v___y_137_, 0);
v_env_142_ = lean_ctor_get(v___x_140_, 0);
lean_inc_ref(v_env_142_);
lean_dec(v___x_140_);
v_options_143_ = lean_ctor_get(v_toCold_141_, 2);
v___x_144_ = 0;
v_env_145_ = l_Lean_Environment_setRecordingDeps(v_env_142_, v___x_144_);
v___x_146_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__2);
v___x_147_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___closed__5);
lean_inc_ref(v_options_143_);
v___x_148_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_148_, 0, v_env_145_);
lean_ctor_set(v___x_148_, 1, v___x_146_);
lean_ctor_set(v___x_148_, 2, v___x_147_);
lean_ctor_set(v___x_148_, 3, v_options_143_);
v___x_149_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
lean_ctor_set(v___x_149_, 1, v_msgData_136_);
v___x_150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_150_, 0, v___x_149_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1(v_msgData_151_, v___y_152_, v___y_153_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
return v_res_155_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0(uint8_t v_suppressElabErrors_164_, lean_object* v_x_165_){
_start:
{
if (lean_obj_tag(v_x_165_) == 1)
{
lean_object* v_pre_166_; 
v_pre_166_ = lean_ctor_get(v_x_165_, 0);
switch(lean_obj_tag(v_pre_166_))
{
case 1:
{
lean_object* v_pre_167_; 
v_pre_167_ = lean_ctor_get(v_pre_166_, 0);
switch(lean_obj_tag(v_pre_167_))
{
case 0:
{
lean_object* v_str_168_; lean_object* v_str_169_; lean_object* v___x_170_; uint8_t v___x_171_; 
v_str_168_ = lean_ctor_get(v_x_165_, 1);
v_str_169_ = lean_ctor_get(v_pre_166_, 1);
v___x_170_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__0));
v___x_171_ = lean_string_dec_eq(v_str_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__1));
v___x_173_ = lean_string_dec_eq(v_str_169_, v___x_172_);
if (v___x_173_ == 0)
{
return v___x_173_;
}
else
{
lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_174_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__2));
v___x_175_ = lean_string_dec_eq(v_str_168_, v___x_174_);
if (v___x_175_ == 0)
{
return v___x_175_;
}
else
{
return v_suppressElabErrors_164_;
}
}
}
else
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__3));
v___x_177_ = lean_string_dec_eq(v_str_168_, v___x_176_);
if (v___x_177_ == 0)
{
return v___x_177_;
}
else
{
return v_suppressElabErrors_164_;
}
}
}
case 1:
{
lean_object* v_pre_178_; 
v_pre_178_ = lean_ctor_get(v_pre_167_, 0);
if (lean_obj_tag(v_pre_178_) == 0)
{
lean_object* v_str_179_; lean_object* v_str_180_; lean_object* v_str_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v_str_179_ = lean_ctor_get(v_x_165_, 1);
v_str_180_ = lean_ctor_get(v_pre_166_, 1);
v_str_181_ = lean_ctor_get(v_pre_167_, 1);
v___x_182_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__4));
v___x_183_ = lean_string_dec_eq(v_str_181_, v___x_182_);
if (v___x_183_ == 0)
{
return v___x_183_;
}
else
{
lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_184_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__5));
v___x_185_ = lean_string_dec_eq(v_str_180_, v___x_184_);
if (v___x_185_ == 0)
{
return v___x_185_;
}
else
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__6));
v___x_187_ = lean_string_dec_eq(v_str_179_, v___x_186_);
if (v___x_187_ == 0)
{
return v___x_187_;
}
else
{
return v_suppressElabErrors_164_;
}
}
}
}
else
{
uint8_t v___x_188_; 
v___x_188_ = 0;
return v___x_188_;
}
}
default: 
{
uint8_t v___x_189_; 
v___x_189_ = 0;
return v___x_189_;
}
}
}
case 0:
{
lean_object* v_str_190_; lean_object* v___x_191_; uint8_t v___x_192_; 
v_str_190_ = lean_ctor_get(v_x_165_, 1);
v___x_191_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___closed__7));
v___x_192_ = lean_string_dec_eq(v_str_190_, v___x_191_);
if (v___x_192_ == 0)
{
return v___x_192_;
}
else
{
return v_suppressElabErrors_164_;
}
}
default: 
{
uint8_t v___x_193_; 
v___x_193_ = 0;
return v___x_193_;
}
}
}
else
{
uint8_t v___x_194_; 
v___x_194_ = 0;
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___boxed(lean_object* v_suppressElabErrors_195_, lean_object* v_x_196_){
_start:
{
uint8_t v_suppressElabErrors_boxed_197_; uint8_t v_res_198_; lean_object* v_r_199_; 
v_suppressElabErrors_boxed_197_ = lean_unbox(v_suppressElabErrors_195_);
v_res_198_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0(v_suppressElabErrors_boxed_197_, v_x_196_);
lean_dec(v_x_196_);
v_r_199_ = lean_box(v_res_198_);
return v_r_199_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2(lean_object* v_opts_200_, lean_object* v_opt_201_){
_start:
{
lean_object* v_name_202_; lean_object* v_defValue_203_; lean_object* v_map_204_; lean_object* v___x_205_; 
v_name_202_ = lean_ctor_get(v_opt_201_, 0);
v_defValue_203_ = lean_ctor_get(v_opt_201_, 1);
v_map_204_ = lean_ctor_get(v_opts_200_, 0);
v___x_205_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_204_, v_name_202_);
if (lean_obj_tag(v___x_205_) == 0)
{
uint8_t v___x_206_; 
v___x_206_ = lean_unbox(v_defValue_203_);
return v___x_206_;
}
else
{
lean_object* v_val_207_; 
v_val_207_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_val_207_);
lean_dec_ref_known(v___x_205_, 1);
if (lean_obj_tag(v_val_207_) == 1)
{
uint8_t v_v_208_; 
v_v_208_ = lean_ctor_get_uint8(v_val_207_, 0);
lean_dec_ref_known(v_val_207_, 0);
return v_v_208_;
}
else
{
uint8_t v___x_209_; 
lean_dec(v_val_207_);
v___x_209_ = lean_unbox(v_defValue_203_);
return v___x_209_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2___boxed(lean_object* v_opts_210_, lean_object* v_opt_211_){
_start:
{
uint8_t v_res_212_; lean_object* v_r_213_; 
v_res_212_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2(v_opts_210_, v_opt_211_);
lean_dec_ref(v_opt_211_);
lean_dec_ref(v_opts_210_);
v_r_213_ = lean_box(v_res_212_);
return v_r_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0(lean_object* v_ref_215_, lean_object* v_msgData_216_, uint8_t v_severity_217_, uint8_t v_isSilent_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v___y_223_; uint8_t v___y_224_; lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v___y_227_; uint8_t v___y_228_; lean_object* v___y_229_; lean_object* v_toCold_230_; lean_object* v___y_231_; lean_object* v___y_260_; lean_object* v___y_261_; uint8_t v___y_262_; uint8_t v___y_263_; lean_object* v___y_264_; uint8_t v___y_265_; lean_object* v___y_266_; lean_object* v___y_267_; uint8_t v___y_287_; lean_object* v___y_288_; lean_object* v___y_289_; uint8_t v___y_290_; lean_object* v___y_291_; uint8_t v___y_292_; lean_object* v___y_293_; uint8_t v___y_297_; uint8_t v___y_298_; uint8_t v___x_308_; uint8_t v___y_310_; uint8_t v___x_316_; 
v___x_308_ = 2;
v___x_316_ = l_Lean_instBEqMessageSeverity_beq(v_severity_217_, v___x_308_);
if (v___x_316_ == 0)
{
v___y_310_ = v___x_316_;
goto v___jp_309_;
}
else
{
uint8_t v___x_317_; 
lean_inc_ref(v_msgData_216_);
v___x_317_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_216_);
if (v___x_317_ == 0)
{
v___y_310_ = v___x_317_;
goto v___jp_309_;
}
else
{
lean_object* v___x_318_; lean_object* v___x_319_; 
lean_dec_ref(v_msgData_216_);
v___x_318_ = lean_box(0);
v___x_319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_319_, 0, v___x_318_);
return v___x_319_;
}
}
v___jp_222_:
{
lean_object* v_currNamespace_232_; lean_object* v_openDecls_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v_env_238_; lean_object* v_nextMacroScope_239_; lean_object* v_ngen_240_; lean_object* v_auxDeclNGen_241_; lean_object* v_traceState_242_; lean_object* v_cache_243_; lean_object* v_recordedDeps_244_; lean_object* v_messages_245_; lean_object* v_infoState_246_; lean_object* v_snapshotTasks_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_258_; 
v_currNamespace_232_ = lean_ctor_get(v_toCold_230_, 4);
v_openDecls_233_ = lean_ctor_get(v_toCold_230_, 5);
lean_inc(v_openDecls_233_);
lean_inc(v_currNamespace_232_);
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v_currNamespace_232_);
lean_ctor_set(v___x_234_, 1, v_openDecls_233_);
v___x_235_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
lean_ctor_set(v___x_235_, 1, v___y_223_);
lean_inc_ref(v___y_225_);
lean_inc_ref(v___y_227_);
v___x_236_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_236_, 0, v___y_227_);
lean_ctor_set(v___x_236_, 1, v___y_226_);
lean_ctor_set(v___x_236_, 2, v___y_229_);
lean_ctor_set(v___x_236_, 3, v___y_225_);
lean_ctor_set(v___x_236_, 4, v___x_235_);
lean_ctor_set_uint8(v___x_236_, sizeof(void*)*5, v___y_228_);
lean_ctor_set_uint8(v___x_236_, sizeof(void*)*5 + 1, v___y_224_);
lean_ctor_set_uint8(v___x_236_, sizeof(void*)*5 + 2, v_isSilent_218_);
v___x_237_ = lean_st_ref_take(v___y_231_);
v_env_238_ = lean_ctor_get(v___x_237_, 0);
v_nextMacroScope_239_ = lean_ctor_get(v___x_237_, 1);
v_ngen_240_ = lean_ctor_get(v___x_237_, 2);
v_auxDeclNGen_241_ = lean_ctor_get(v___x_237_, 3);
v_traceState_242_ = lean_ctor_get(v___x_237_, 4);
v_cache_243_ = lean_ctor_get(v___x_237_, 5);
v_recordedDeps_244_ = lean_ctor_get(v___x_237_, 6);
v_messages_245_ = lean_ctor_get(v___x_237_, 7);
v_infoState_246_ = lean_ctor_get(v___x_237_, 8);
v_snapshotTasks_247_ = lean_ctor_get(v___x_237_, 9);
v_isSharedCheck_258_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_258_ == 0)
{
v___x_249_ = v___x_237_;
v_isShared_250_ = v_isSharedCheck_258_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_snapshotTasks_247_);
lean_inc(v_infoState_246_);
lean_inc(v_messages_245_);
lean_inc(v_recordedDeps_244_);
lean_inc(v_cache_243_);
lean_inc(v_traceState_242_);
lean_inc(v_auxDeclNGen_241_);
lean_inc(v_ngen_240_);
lean_inc(v_nextMacroScope_239_);
lean_inc(v_env_238_);
lean_dec(v___x_237_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_258_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_251_ = lean_box(0);
v___x_252_ = l_Lean_MessageLog_add(v___x_236_, v_messages_245_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 7, v___x_252_);
v___x_254_ = v___x_249_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_env_238_);
lean_ctor_set(v_reuseFailAlloc_257_, 1, v_nextMacroScope_239_);
lean_ctor_set(v_reuseFailAlloc_257_, 2, v_ngen_240_);
lean_ctor_set(v_reuseFailAlloc_257_, 3, v_auxDeclNGen_241_);
lean_ctor_set(v_reuseFailAlloc_257_, 4, v_traceState_242_);
lean_ctor_set(v_reuseFailAlloc_257_, 5, v_cache_243_);
lean_ctor_set(v_reuseFailAlloc_257_, 6, v_recordedDeps_244_);
lean_ctor_set(v_reuseFailAlloc_257_, 7, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_257_, 8, v_infoState_246_);
lean_ctor_set(v_reuseFailAlloc_257_, 9, v_snapshotTasks_247_);
v___x_254_ = v_reuseFailAlloc_257_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_st_ref_put(v___y_231_, v___x_254_);
v___x_256_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_256_, 0, v___x_251_);
return v___x_256_;
}
}
}
v___jp_259_:
{
lean_object* v_fileName_268_; lean_object* v_fileMap_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_285_; 
v_fileName_268_ = lean_ctor_get(v___y_264_, 0);
v_fileMap_269_ = lean_ctor_get(v___y_264_, 1);
v___x_270_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_216_);
v___x_271_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__1(v___x_270_, v___y_219_, v___y_220_);
v_a_272_ = lean_ctor_get(v___x_271_, 0);
v_isSharedCheck_285_ = !lean_is_exclusive(v___x_271_);
if (v_isSharedCheck_285_ == 0)
{
v___x_274_ = v___x_271_;
v_isShared_275_ = v_isSharedCheck_285_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_271_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_285_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
lean_inc_ref_n(v_fileMap_269_, 2);
v___x_276_ = l_Lean_FileMap_toPosition(v_fileMap_269_, v___y_266_);
lean_dec(v___y_266_);
v___x_277_ = l_Lean_FileMap_toPosition(v_fileMap_269_, v___y_267_);
lean_dec(v___y_267_);
v___x_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
v___x_279_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___closed__0));
if (v___y_262_ == 0)
{
lean_del_object(v___x_274_);
lean_dec_ref(v___y_260_);
v___y_223_ = v_a_272_;
v___y_224_ = v___y_263_;
v___y_225_ = v___x_279_;
v___y_226_ = v___x_276_;
v___y_227_ = v_fileName_268_;
v___y_228_ = v___y_265_;
v___y_229_ = v___x_278_;
v_toCold_230_ = v___y_261_;
v___y_231_ = v___y_220_;
goto v___jp_222_;
}
else
{
uint8_t v___x_280_; 
lean_inc(v_a_272_);
v___x_280_ = l_Lean_MessageData_hasTag(v___y_260_, v_a_272_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_283_; 
lean_dec_ref_known(v___x_278_, 1);
lean_dec_ref(v___x_276_);
lean_dec(v_a_272_);
v___x_281_ = lean_box(0);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_281_);
v___x_283_ = v___x_274_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_281_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
else
{
lean_del_object(v___x_274_);
v___y_223_ = v_a_272_;
v___y_224_ = v___y_263_;
v___y_225_ = v___x_279_;
v___y_226_ = v___x_276_;
v___y_227_ = v_fileName_268_;
v___y_228_ = v___y_265_;
v___y_229_ = v___x_278_;
v_toCold_230_ = v___y_261_;
v___y_231_ = v___y_220_;
goto v___jp_222_;
}
}
}
}
v___jp_286_:
{
lean_object* v___x_294_; 
v___x_294_ = l_Lean_Syntax_getTailPos_x3f(v___y_291_, v___y_292_);
lean_dec(v___y_291_);
if (lean_obj_tag(v___x_294_) == 0)
{
lean_inc(v___y_293_);
v___y_260_ = v___y_288_;
v___y_261_ = v___y_289_;
v___y_262_ = v___y_287_;
v___y_263_ = v___y_290_;
v___y_264_ = v___y_289_;
v___y_265_ = v___y_292_;
v___y_266_ = v___y_293_;
v___y_267_ = v___y_293_;
goto v___jp_259_;
}
else
{
lean_object* v_val_295_; 
v_val_295_ = lean_ctor_get(v___x_294_, 0);
lean_inc(v_val_295_);
lean_dec_ref_known(v___x_294_, 1);
v___y_260_ = v___y_288_;
v___y_261_ = v___y_289_;
v___y_262_ = v___y_287_;
v___y_263_ = v___y_290_;
v___y_264_ = v___y_289_;
v___y_265_ = v___y_292_;
v___y_266_ = v___y_293_;
v___y_267_ = v_val_295_;
goto v___jp_259_;
}
}
v___jp_296_:
{
lean_object* v_toCold_299_; lean_object* v_ref_300_; uint8_t v_suppressElabErrors_301_; lean_object* v___x_302_; lean_object* v___f_303_; lean_object* v_ref_304_; lean_object* v___x_305_; 
v_toCold_299_ = lean_ctor_get(v___y_219_, 0);
v_ref_300_ = lean_ctor_get(v___y_219_, 2);
v_suppressElabErrors_301_ = lean_ctor_get_uint8(v___y_219_, sizeof(void*)*3 + 2);
v___x_302_ = lean_box(v_suppressElabErrors_301_);
v___f_303_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_303_, 0, v___x_302_);
v_ref_304_ = l_Lean_replaceRef(v_ref_215_, v_ref_300_);
v___x_305_ = l_Lean_Syntax_getPos_x3f(v_ref_304_, v___y_297_);
if (lean_obj_tag(v___x_305_) == 0)
{
lean_object* v___x_306_; 
v___x_306_ = lean_unsigned_to_nat(0u);
v___y_287_ = v_suppressElabErrors_301_;
v___y_288_ = v___f_303_;
v___y_289_ = v_toCold_299_;
v___y_290_ = v___y_298_;
v___y_291_ = v_ref_304_;
v___y_292_ = v___y_297_;
v___y_293_ = v___x_306_;
goto v___jp_286_;
}
else
{
lean_object* v_val_307_; 
v_val_307_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_val_307_);
lean_dec_ref_known(v___x_305_, 1);
v___y_287_ = v_suppressElabErrors_301_;
v___y_288_ = v___f_303_;
v___y_289_ = v_toCold_299_;
v___y_290_ = v___y_298_;
v___y_291_ = v_ref_304_;
v___y_292_ = v___y_297_;
v___y_293_ = v_val_307_;
goto v___jp_286_;
}
}
v___jp_309_:
{
uint8_t v___x_311_; uint8_t v___x_312_; 
v___x_311_ = 1;
v___x_312_ = l_Lean_instBEqMessageSeverity_beq(v_severity_217_, v___x_311_);
if (v___x_312_ == 0)
{
v___y_297_ = v___y_310_;
v___y_298_ = v_severity_217_;
goto v___jp_296_;
}
else
{
lean_object* v___x_313_; lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_313_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_219_);
v___x_314_ = l_Lean_warningAsError;
v___x_315_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0_spec__2(v___x_313_, v___x_314_);
lean_dec_ref(v___x_313_);
if (v___x_315_ == 0)
{
v___y_297_ = v___y_310_;
v___y_298_ = v_severity_217_;
goto v___jp_296_;
}
else
{
v___y_297_ = v___y_310_;
v___y_298_ = v___x_308_;
goto v___jp_296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0___boxed(lean_object* v_ref_320_, lean_object* v_msgData_321_, lean_object* v_severity_322_, lean_object* v_isSilent_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
uint8_t v_severity_boxed_327_; uint8_t v_isSilent_boxed_328_; lean_object* v_res_329_; 
v_severity_boxed_327_ = lean_unbox(v_severity_322_);
v_isSilent_boxed_328_ = lean_unbox(v_isSilent_323_);
v_res_329_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0(v_ref_320_, v_msgData_321_, v_severity_boxed_327_, v_isSilent_boxed_328_, v___y_324_, v___y_325_);
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v_ref_320_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(lean_object* v_ref_330_, lean_object* v_msgData_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
uint8_t v___x_335_; uint8_t v___x_336_; lean_object* v___x_337_; 
v___x_335_ = 1;
v___x_336_ = 0;
v___x_337_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0_spec__0(v_ref_330_, v_msgData_331_, v___x_335_, v___x_336_, v___y_332_, v___y_333_);
return v___x_337_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0___boxed(lean_object* v_ref_338_, lean_object* v_msgData_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_338_, v_msgData_339_, v___y_340_, v___y_341_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec(v_ref_338_);
return v_res_343_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__1(void){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__0));
v___x_346_ = l_Lean_stringToMessageData(v___x_345_);
return v___x_346_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__3(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; 
v___x_348_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__2));
v___x_349_ = l_Lean_stringToMessageData(v___x_348_);
return v___x_349_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__5(void){
_start:
{
lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_351_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__4));
v___x_352_ = l_Lean_stringToMessageData(v___x_351_);
return v___x_352_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__7(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__6));
v___x_355_ = l_Lean_stringToMessageData(v___x_354_);
return v___x_355_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__9(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__8));
v___x_358_ = l_Lean_stringToMessageData(v___x_357_);
return v___x_358_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__11(void){
_start:
{
lean_object* v___x_360_; lean_object* v___x_361_; 
v___x_360_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__10));
v___x_361_ = l_Lean_stringToMessageData(v___x_360_);
return v___x_361_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationHints_ensureNone___closed__13(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = ((lean_object*)(l_Lean_Elab_TerminationHints_ensureNone___closed__12));
v___x_364_ = l_Lean_stringToMessageData(v___x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_ensureNone(lean_object* v_hints_365_, lean_object* v_reason_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_ref_370_; lean_object* v_terminationBy_x3f_x3f_371_; lean_object* v_terminationBy_x3f_372_; lean_object* v_partialFixpoint_x3f_373_; lean_object* v_decreasingBy_x3f_374_; uint8_t v_warnIfRedundant_375_; lean_object* v___y_377_; lean_object* v___y_378_; 
v_ref_370_ = lean_ctor_get(v_hints_365_, 0);
lean_inc(v_ref_370_);
v_terminationBy_x3f_x3f_371_ = lean_ctor_get(v_hints_365_, 1);
lean_inc(v_terminationBy_x3f_x3f_371_);
v_terminationBy_x3f_372_ = lean_ctor_get(v_hints_365_, 2);
lean_inc(v_terminationBy_x3f_372_);
v_partialFixpoint_x3f_373_ = lean_ctor_get(v_hints_365_, 3);
lean_inc(v_partialFixpoint_x3f_373_);
v_decreasingBy_x3f_374_ = lean_ctor_get(v_hints_365_, 4);
lean_inc(v_decreasingBy_x3f_374_);
v_warnIfRedundant_375_ = lean_ctor_get_uint8(v_hints_365_, sizeof(void*)*6);
lean_dec_ref(v_hints_365_);
if (v_warnIfRedundant_375_ == 0)
{
lean_object* v___x_383_; lean_object* v___x_384_; 
lean_dec(v_decreasingBy_x3f_374_);
lean_dec(v_partialFixpoint_x3f_373_);
lean_dec(v_terminationBy_x3f_372_);
lean_dec(v_terminationBy_x3f_x3f_371_);
lean_dec(v_ref_370_);
lean_dec_ref(v_reason_366_);
v___x_383_ = lean_box(0);
v___x_384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
return v___x_384_;
}
else
{
if (lean_obj_tag(v_terminationBy_x3f_x3f_371_) == 0)
{
if (lean_obj_tag(v_terminationBy_x3f_372_) == 0)
{
if (lean_obj_tag(v_decreasingBy_x3f_374_) == 0)
{
lean_dec(v_ref_370_);
if (lean_obj_tag(v_partialFixpoint_x3f_373_) == 0)
{
lean_object* v___x_385_; lean_object* v___x_386_; 
lean_dec_ref(v_reason_366_);
v___x_385_ = lean_box(0);
v___x_386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_386_, 0, v___x_385_);
return v___x_386_;
}
else
{
lean_object* v_val_387_; uint8_t v_fixpointType_388_; 
v_val_387_ = lean_ctor_get(v_partialFixpoint_x3f_373_, 0);
lean_inc(v_val_387_);
lean_dec_ref_known(v_partialFixpoint_x3f_373_, 1);
v_fixpointType_388_ = lean_ctor_get_uint8(v_val_387_, sizeof(void*)*2);
switch(v_fixpointType_388_)
{
case 0:
{
lean_object* v_ref_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_ref_389_ = lean_ctor_get(v_val_387_, 0);
lean_inc(v_ref_389_);
lean_dec(v_val_387_);
v___x_390_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__3, &l_Lean_Elab_TerminationHints_ensureNone___closed__3_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__3);
v___x_391_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_392_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_392_, 0, v___x_390_);
lean_ctor_set(v___x_392_, 1, v___x_391_);
v___x_393_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_389_, v___x_392_, v_a_367_, v_a_368_);
lean_dec(v_ref_389_);
return v___x_393_;
}
case 1:
{
lean_object* v_ref_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v_ref_394_ = lean_ctor_get(v_val_387_, 0);
lean_inc(v_ref_394_);
lean_dec(v_val_387_);
v___x_395_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__5, &l_Lean_Elab_TerminationHints_ensureNone___closed__5_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__5);
v___x_396_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_397_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_395_);
lean_ctor_set(v___x_397_, 1, v___x_396_);
v___x_398_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_394_, v___x_397_, v_a_367_, v_a_368_);
lean_dec(v_ref_394_);
return v___x_398_;
}
default: 
{
lean_object* v_ref_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; 
v_ref_399_ = lean_ctor_get(v_val_387_, 0);
lean_inc(v_ref_399_);
lean_dec(v_val_387_);
v___x_400_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__7, &l_Lean_Elab_TerminationHints_ensureNone___closed__7_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__7);
v___x_401_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_402_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_402_, 0, v___x_400_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
v___x_403_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_399_, v___x_402_, v_a_367_, v_a_368_);
lean_dec(v_ref_399_);
return v___x_403_;
}
}
}
}
else
{
if (lean_obj_tag(v_partialFixpoint_x3f_373_) == 0)
{
lean_object* v_val_404_; lean_object* v_ref_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_415_; 
lean_dec(v_ref_370_);
v_val_404_ = lean_ctor_get(v_decreasingBy_x3f_374_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v_decreasingBy_x3f_374_, 1);
v_ref_405_ = lean_ctor_get(v_val_404_, 0);
v_isSharedCheck_415_ = !lean_is_exclusive(v_val_404_);
if (v_isSharedCheck_415_ == 0)
{
lean_object* v_unused_416_; 
v_unused_416_ = lean_ctor_get(v_val_404_, 1);
lean_dec(v_unused_416_);
v___x_407_ = v_val_404_;
v_isShared_408_ = v_isSharedCheck_415_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_ref_405_);
lean_dec(v_val_404_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_415_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_412_; 
v___x_409_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__9, &l_Lean_Elab_TerminationHints_ensureNone___closed__9_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__9);
v___x_410_ = l_Lean_stringToMessageData(v_reason_366_);
if (v_isShared_408_ == 0)
{
lean_ctor_set_tag(v___x_407_, 7);
lean_ctor_set(v___x_407_, 1, v___x_410_);
lean_ctor_set(v___x_407_, 0, v___x_409_);
v___x_412_ = v___x_407_;
goto v_reusejp_411_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v___x_409_);
lean_ctor_set(v_reuseFailAlloc_414_, 1, v___x_410_);
v___x_412_ = v_reuseFailAlloc_414_;
goto v_reusejp_411_;
}
v_reusejp_411_:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_405_, v___x_412_, v_a_367_, v_a_368_);
lean_dec(v_ref_405_);
return v___x_413_;
}
}
}
else
{
lean_dec_ref_known(v_decreasingBy_x3f_374_, 1);
lean_dec(v_partialFixpoint_x3f_373_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
}
else
{
if (lean_obj_tag(v_decreasingBy_x3f_374_) == 0)
{
if (lean_obj_tag(v_partialFixpoint_x3f_373_) == 0)
{
lean_object* v_val_417_; lean_object* v_ref_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
lean_dec(v_ref_370_);
v_val_417_ = lean_ctor_get(v_terminationBy_x3f_372_, 0);
lean_inc(v_val_417_);
lean_dec_ref_known(v_terminationBy_x3f_372_, 1);
v_ref_418_ = lean_ctor_get(v_val_417_, 0);
lean_inc(v_ref_418_);
lean_dec(v_val_417_);
v___x_419_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__11, &l_Lean_Elab_TerminationHints_ensureNone___closed__11_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__11);
v___x_420_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_421_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_419_);
lean_ctor_set(v___x_421_, 1, v___x_420_);
v___x_422_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_418_, v___x_421_, v_a_367_, v_a_368_);
lean_dec(v_ref_418_);
return v___x_422_;
}
else
{
lean_dec_ref_known(v_terminationBy_x3f_372_, 1);
lean_dec(v_partialFixpoint_x3f_373_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
else
{
lean_dec_ref_known(v_terminationBy_x3f_372_, 1);
lean_dec(v_decreasingBy_x3f_374_);
lean_dec(v_partialFixpoint_x3f_373_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
}
else
{
if (lean_obj_tag(v_terminationBy_x3f_372_) == 0)
{
if (lean_obj_tag(v_decreasingBy_x3f_374_) == 0)
{
if (lean_obj_tag(v_partialFixpoint_x3f_373_) == 0)
{
lean_object* v_val_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
lean_dec(v_ref_370_);
v_val_423_ = lean_ctor_get(v_terminationBy_x3f_x3f_371_, 0);
lean_inc(v_val_423_);
lean_dec_ref_known(v_terminationBy_x3f_x3f_371_, 1);
v___x_424_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__13, &l_Lean_Elab_TerminationHints_ensureNone___closed__13_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__13);
v___x_425_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_426_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_424_);
lean_ctor_set(v___x_426_, 1, v___x_425_);
v___x_427_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_val_423_, v___x_426_, v_a_367_, v_a_368_);
lean_dec(v_val_423_);
return v___x_427_;
}
else
{
lean_dec_ref_known(v_terminationBy_x3f_x3f_371_, 1);
lean_dec(v_partialFixpoint_x3f_373_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
else
{
lean_dec_ref_known(v_terminationBy_x3f_x3f_371_, 1);
lean_dec(v_decreasingBy_x3f_374_);
lean_dec(v_partialFixpoint_x3f_373_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
else
{
lean_dec_ref_known(v_terminationBy_x3f_x3f_371_, 1);
lean_dec(v_decreasingBy_x3f_374_);
lean_dec(v_partialFixpoint_x3f_373_);
lean_dec(v_terminationBy_x3f_372_);
v___y_377_ = v_a_367_;
v___y_378_ = v_a_368_;
goto v___jp_376_;
}
}
}
v___jp_376_:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_379_ = lean_obj_once(&l_Lean_Elab_TerminationHints_ensureNone___closed__1, &l_Lean_Elab_TerminationHints_ensureNone___closed__1_once, _init_l_Lean_Elab_TerminationHints_ensureNone___closed__1);
v___x_380_ = l_Lean_stringToMessageData(v_reason_366_);
v___x_381_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_379_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
v___x_382_ = l_Lean_logWarningAt___at___00Lean_Elab_TerminationHints_ensureNone_spec__0(v_ref_370_, v___x_381_, v___y_377_, v___y_378_);
lean_dec(v_ref_370_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_ensureNone___boxed(lean_object* v_hints_428_, lean_object* v_reason_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Lean_Elab_TerminationHints_ensureNone(v_hints_428_, v_reason_429_, v_a_430_, v_a_431_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
return v_res_433_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_TerminationHints_isNotNone(lean_object* v_hints_434_){
_start:
{
lean_object* v_terminationBy_x3f_x3f_435_; 
v_terminationBy_x3f_x3f_435_ = lean_ctor_get(v_hints_434_, 1);
if (lean_obj_tag(v_terminationBy_x3f_x3f_435_) == 0)
{
lean_object* v_terminationBy_x3f_436_; 
v_terminationBy_x3f_436_ = lean_ctor_get(v_hints_434_, 2);
if (lean_obj_tag(v_terminationBy_x3f_436_) == 0)
{
lean_object* v_decreasingBy_x3f_437_; 
v_decreasingBy_x3f_437_ = lean_ctor_get(v_hints_434_, 4);
if (lean_obj_tag(v_decreasingBy_x3f_437_) == 0)
{
lean_object* v_partialFixpoint_x3f_438_; 
v_partialFixpoint_x3f_438_ = lean_ctor_get(v_hints_434_, 3);
if (lean_obj_tag(v_partialFixpoint_x3f_438_) == 0)
{
uint8_t v___x_439_; 
v___x_439_ = 0;
return v___x_439_;
}
else
{
uint8_t v___x_440_; 
v___x_440_ = 1;
return v___x_440_;
}
}
else
{
uint8_t v___x_441_; 
v___x_441_ = 1;
return v___x_441_;
}
}
else
{
uint8_t v___x_442_; 
v___x_442_ = 1;
return v___x_442_;
}
}
else
{
uint8_t v___x_443_; 
v___x_443_ = 1;
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_isNotNone___boxed(lean_object* v_hints_444_){
_start:
{
uint8_t v_res_445_; lean_object* v_r_446_; 
v_res_445_ = l_Lean_Elab_TerminationHints_isNotNone(v_hints_444_);
lean_dec_ref(v_hints_444_);
v_r_446_ = lean_box(v_res_445_);
return v_r_446_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_rememberExtraParams(lean_object* v_headerParams_447_, lean_object* v_hints_448_, lean_object* v_value_449_){
_start:
{
lean_object* v_ref_450_; lean_object* v_terminationBy_x3f_x3f_451_; lean_object* v_terminationBy_x3f_452_; lean_object* v_partialFixpoint_x3f_453_; lean_object* v_decreasingBy_x3f_454_; uint8_t v_warnIfRedundant_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_464_; 
v_ref_450_ = lean_ctor_get(v_hints_448_, 0);
v_terminationBy_x3f_x3f_451_ = lean_ctor_get(v_hints_448_, 1);
v_terminationBy_x3f_452_ = lean_ctor_get(v_hints_448_, 2);
v_partialFixpoint_x3f_453_ = lean_ctor_get(v_hints_448_, 3);
v_decreasingBy_x3f_454_ = lean_ctor_get(v_hints_448_, 4);
v_warnIfRedundant_455_ = lean_ctor_get_uint8(v_hints_448_, sizeof(void*)*6);
v_isSharedCheck_464_ = !lean_is_exclusive(v_hints_448_);
if (v_isSharedCheck_464_ == 0)
{
lean_object* v_unused_465_; 
v_unused_465_ = lean_ctor_get(v_hints_448_, 5);
lean_dec(v_unused_465_);
v___x_457_ = v_hints_448_;
v_isShared_458_ = v_isSharedCheck_464_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_decreasingBy_x3f_454_);
lean_inc(v_partialFixpoint_x3f_453_);
lean_inc(v_terminationBy_x3f_452_);
lean_inc(v_terminationBy_x3f_x3f_451_);
lean_inc(v_ref_450_);
lean_dec(v_hints_448_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_464_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_459_ = l_Lean_Expr_getNumHeadLambdas(v_value_449_);
v___x_460_ = lean_nat_sub(v___x_459_, v_headerParams_447_);
lean_dec(v___x_459_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 5, v___x_460_);
v___x_462_ = v___x_457_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_ref_450_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_terminationBy_x3f_x3f_451_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v_terminationBy_x3f_452_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v_partialFixpoint_x3f_453_);
lean_ctor_set(v_reuseFailAlloc_463_, 4, v_decreasingBy_x3f_454_);
lean_ctor_set(v_reuseFailAlloc_463_, 5, v___x_460_);
lean_ctor_set_uint8(v_reuseFailAlloc_463_, sizeof(void*)*6, v_warnIfRedundant_455_);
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
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationHints_rememberExtraParams___boxed(lean_object* v_headerParams_466_, lean_object* v_hints_467_, lean_object* v_value_468_){
_start:
{
lean_object* v_res_469_; 
v_res_469_ = l_Lean_Elab_TerminationHints_rememberExtraParams(v_headerParams_466_, v_hints_467_, v_value_468_);
lean_dec_ref(v_value_468_);
lean_dec(v_headerParams_466_);
return v_res_469_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__0));
v___x_472_ = l_Lean_stringToMessageData(v___x_471_);
return v___x_472_;
}
}
static lean_object* _init_l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__3));
v___x_477_ = l_Lean_MessageData_ofFormat(v___x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters(lean_object* v_a_478_){
_start:
{
lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_479_ = lean_unsigned_to_nat(1u);
v___x_480_ = lean_nat_dec_eq(v_a_478_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_481_ = l_Nat_reprFast(v_a_478_);
v___x_482_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_482_, 0, v___x_481_);
v___x_483_ = l_Lean_MessageData_ofFormat(v___x_482_);
v___x_484_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1, &l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1_once, _init_l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__1);
v___x_485_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_485_, 0, v___x_483_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
return v___x_485_;
}
else
{
lean_object* v___x_486_; 
v___x_486_ = lean_obj_once(&l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4, &l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4_once, _init_l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___closed__4);
return v___x_486_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters___boxed(lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
v_res_488_ = l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters(v_a_487_);
lean_dec(v_a_487_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1(lean_object* v_msgData_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_){
_start:
{
lean_object* v___x_495_; lean_object* v_env_496_; uint8_t v___x_497_; lean_object* v_env_498_; lean_object* v___x_499_; lean_object* v_toCold_500_; lean_object* v_mctx_501_; lean_object* v_lctx_502_; lean_object* v_options_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_495_ = lean_st_ref_get(v___y_493_);
v_env_496_ = lean_ctor_get(v___x_495_, 0);
lean_inc_ref(v_env_496_);
lean_dec(v___x_495_);
v___x_497_ = 0;
v_env_498_ = l_Lean_Environment_setRecordingDeps(v_env_496_, v___x_497_);
v___x_499_ = lean_st_ref_get(v___y_491_);
v_toCold_500_ = lean_ctor_get(v___y_492_, 0);
v_mctx_501_ = lean_ctor_get(v___x_499_, 0);
lean_inc_ref(v_mctx_501_);
lean_dec(v___x_499_);
v_lctx_502_ = lean_ctor_get(v___y_490_, 2);
v_options_503_ = lean_ctor_get(v_toCold_500_, 2);
lean_inc_ref(v_options_503_);
lean_inc_ref(v_lctx_502_);
v___x_504_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_504_, 0, v_env_498_);
lean_ctor_set(v___x_504_, 1, v_mctx_501_);
lean_ctor_set(v___x_504_, 2, v_lctx_502_);
lean_ctor_set(v___x_504_, 3, v_options_503_);
v___x_505_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
lean_ctor_set(v___x_505_, 1, v_msgData_489_);
v___x_506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1___boxed(lean_object* v_msgData_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
lean_object* v_res_513_; 
v_res_513_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1(v_msgData_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
return v_res_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg(lean_object* v_msg_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_ref_520_; lean_object* v___x_521_; lean_object* v_a_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_530_; 
v_ref_520_ = lean_ctor_get(v___y_517_, 2);
v___x_521_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0_spec__1(v_msg_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_a_522_ = lean_ctor_get(v___x_521_, 0);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_521_);
if (v_isSharedCheck_530_ == 0)
{
v___x_524_ = v___x_521_;
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_a_522_);
lean_dec(v___x_521_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_528_; 
lean_inc(v_ref_520_);
v___x_526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_526_, 0, v_ref_520_);
lean_ctor_set(v___x_526_, 1, v_a_522_);
if (v_isShared_525_ == 0)
{
lean_ctor_set_tag(v___x_524_, 1);
lean_ctor_set(v___x_524_, 0, v___x_526_);
v___x_528_ = v___x_524_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_526_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg___boxed(lean_object* v_msg_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg(v_msg_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(lean_object* v_ref_538_, lean_object* v_msg_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_){
_start:
{
lean_object* v_toCold_545_; lean_object* v_currRecDepth_546_; lean_object* v_ref_547_; uint16_t v_optionFlags_548_; uint8_t v_suppressElabErrors_549_; uint8_t v_checkDeprecated_550_; uint8_t v_isRecordingDeps_551_; lean_object* v_ref_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v_toCold_545_ = lean_ctor_get(v___y_542_, 0);
v_currRecDepth_546_ = lean_ctor_get(v___y_542_, 1);
v_ref_547_ = lean_ctor_get(v___y_542_, 2);
v_optionFlags_548_ = lean_ctor_get_uint16(v___y_542_, sizeof(void*)*3);
v_suppressElabErrors_549_ = lean_ctor_get_uint8(v___y_542_, sizeof(void*)*3 + 2);
v_checkDeprecated_550_ = lean_ctor_get_uint8(v___y_542_, sizeof(void*)*3 + 3);
v_isRecordingDeps_551_ = lean_ctor_get_uint8(v___y_542_, sizeof(void*)*3 + 4);
v_ref_552_ = l_Lean_replaceRef(v_ref_538_, v_ref_547_);
lean_inc(v_currRecDepth_546_);
lean_inc_ref(v_toCold_545_);
v___x_553_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_553_, 0, v_toCold_545_);
lean_ctor_set(v___x_553_, 1, v_currRecDepth_546_);
lean_ctor_set(v___x_553_, 2, v_ref_552_);
lean_ctor_set_uint16(v___x_553_, sizeof(void*)*3, v_optionFlags_548_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*3 + 2, v_suppressElabErrors_549_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*3 + 3, v_checkDeprecated_550_);
lean_ctor_set_uint8(v___x_553_, sizeof(void*)*3 + 4, v_isRecordingDeps_551_);
v___x_554_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg(v_msg_539_, v___y_540_, v___y_541_, v___x_553_, v___y_543_);
lean_dec_ref_known(v___x_553_, 3);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg___boxed(lean_object* v_ref_555_, lean_object* v_msg_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
v_res_562_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(v_ref_555_, v_msg_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v_ref_555_);
return v_res_562_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationBy_checkVars___closed__1(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; 
v___x_564_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__0));
v___x_565_ = l_Lean_stringToMessageData(v___x_564_);
return v___x_565_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationBy_checkVars___closed__3(void){
_start:
{
lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_567_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__2));
v___x_568_ = l_Lean_stringToMessageData(v___x_567_);
return v___x_568_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationBy_checkVars___closed__5(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__4));
v___x_571_ = l_Lean_stringToMessageData(v___x_570_);
return v___x_571_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationBy_checkVars___closed__9(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__8));
v___x_577_ = l_Lean_stringToMessageData(v___x_576_);
return v___x_577_;
}
}
static lean_object* _init_l_Lean_Elab_TerminationBy_checkVars___closed__12(void){
_start:
{
lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_581_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__11));
v___x_582_ = l_Lean_MessageData_ofFormat(v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationBy_checkVars(lean_object* v_funName_583_, lean_object* v_extraParams_584_, lean_object* v_tb_585_, lean_object* v_a_586_, lean_object* v_a_587_, lean_object* v_a_588_, lean_object* v_a_589_){
_start:
{
uint8_t v_synthetic_591_; 
v_synthetic_591_ = lean_ctor_get_uint8(v_tb_585_, sizeof(void*)*3 + 1);
if (v_synthetic_591_ == 0)
{
lean_object* v_ref_592_; lean_object* v_vars_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v_ref_592_ = lean_ctor_get(v_tb_585_, 0);
v_vars_593_ = lean_ctor_get(v_tb_585_, 1);
v___x_594_ = lean_array_get_size(v_vars_593_);
v___x_595_ = lean_nat_dec_lt(v_extraParams_584_, v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; lean_object* v___x_597_; 
lean_dec(v_funName_583_);
v___x_596_ = lean_box(0);
v___x_597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
return v___x_597_;
}
else
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v_msg_608_; lean_object* v___x_609_; lean_object* v_ident_610_; lean_object* v___x_611_; uint8_t v___x_612_; 
v___x_598_ = l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters(v___x_594_);
v___x_599_ = lean_obj_once(&l_Lean_Elab_TerminationBy_checkVars___closed__1, &l_Lean_Elab_TerminationBy_checkVars___closed__1_once, _init_l_Lean_Elab_TerminationBy_checkVars___closed__1);
v___x_600_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_600_, 0, v___x_598_);
lean_ctor_set(v___x_600_, 1, v___x_599_);
lean_inc(v_funName_583_);
v___x_601_ = l_Lean_MessageData_ofName(v_funName_583_);
v___x_602_ = lean_obj_once(&l_Lean_Elab_TerminationBy_checkVars___closed__3, &l_Lean_Elab_TerminationBy_checkVars___closed__3_once, _init_l_Lean_Elab_TerminationBy_checkVars___closed__3);
v___x_603_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_601_);
lean_ctor_set(v___x_603_, 1, v___x_602_);
v___x_604_ = l___private_Lean_Elab_PreDefinition_TerminationHint_0__Lean_Elab_TerminationBy_checkVars_parameters(v_extraParams_584_);
v___x_605_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_605_, 0, v___x_603_);
lean_ctor_set(v___x_605_, 1, v___x_604_);
v___x_606_ = lean_obj_once(&l_Lean_Elab_TerminationBy_checkVars___closed__5, &l_Lean_Elab_TerminationBy_checkVars___closed__5_once, _init_l_Lean_Elab_TerminationBy_checkVars___closed__5);
v___x_607_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_607_, 0, v___x_605_);
lean_ctor_set(v___x_607_, 1, v___x_606_);
v_msg_608_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msg_608_, 0, v___x_600_);
lean_ctor_set(v_msg_608_, 1, v___x_607_);
v___x_609_ = lean_unsigned_to_nat(0u);
v_ident_610_ = lean_array_fget_borrowed(v_vars_593_, v___x_609_);
v___x_611_ = ((lean_object*)(l_Lean_Elab_TerminationBy_checkVars___closed__7));
lean_inc(v_ident_610_);
v___x_612_ = l_Lean_Syntax_isOfKind(v_ident_610_, v___x_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
lean_dec(v_funName_583_);
v___x_613_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(v_ref_592_, v_msg_608_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
return v___x_613_;
}
else
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = l_Lean_TSyntax_getId(v_ident_610_);
v___x_615_ = l_Lean_Name_isSuffixOf(v___x_614_, v_funName_583_);
lean_dec(v_funName_583_);
lean_dec(v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(v_ref_592_, v_msg_608_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
return v___x_616_;
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v_msg_620_; lean_object* v___x_621_; 
v___x_617_ = lean_obj_once(&l_Lean_Elab_TerminationBy_checkVars___closed__9, &l_Lean_Elab_TerminationBy_checkVars___closed__9_once, _init_l_Lean_Elab_TerminationBy_checkVars___closed__9);
v___x_618_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_618_, 0, v_msg_608_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
v___x_619_ = lean_obj_once(&l_Lean_Elab_TerminationBy_checkVars___closed__12, &l_Lean_Elab_TerminationBy_checkVars___closed__12_once, _init_l_Lean_Elab_TerminationBy_checkVars___closed__12);
v_msg_620_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msg_620_, 0, v___x_618_);
lean_ctor_set(v_msg_620_, 1, v___x_619_);
v___x_621_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(v_ref_592_, v_msg_620_, v_a_586_, v_a_587_, v_a_588_, v_a_589_);
return v___x_621_;
}
}
}
}
else
{
lean_object* v___x_622_; lean_object* v___x_623_; 
lean_dec(v_funName_583_);
v___x_622_ = lean_box(0);
v___x_623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
return v___x_623_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TerminationBy_checkVars___boxed(lean_object* v_funName_624_, lean_object* v_extraParams_625_, lean_object* v_tb_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_){
_start:
{
lean_object* v_res_632_; 
v_res_632_ = l_Lean_Elab_TerminationBy_checkVars(v_funName_624_, v_extraParams_625_, v_tb_626_, v_a_627_, v_a_628_, v_a_629_, v_a_630_);
lean_dec(v_a_630_);
lean_dec_ref(v_a_629_);
lean_dec(v_a_628_);
lean_dec_ref(v_a_627_);
lean_dec_ref(v_tb_626_);
lean_dec(v_extraParams_625_);
return v_res_632_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0(lean_object* v_00_u03b1_633_, lean_object* v_ref_634_, lean_object* v_msg_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___redArg(v_ref_634_, v_msg_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0___boxed(lean_object* v_00_u03b1_642_, lean_object* v_ref_643_, lean_object* v_msg_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0(v_00_u03b1_642_, v_ref_643_, v_msg_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v_ref_643_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0(lean_object* v_00_u03b1_651_, lean_object* v_msg_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___redArg(v_msg_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0___boxed(lean_object* v_00_u03b1_659_, lean_object* v_msg_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_TerminationBy_checkVars_spec__0_spec__0(v_00_u03b1_659_, v_msg_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__0(lean_object* v_val_667_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_668_, 0, v_val_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__1(lean_object* v_stx_669_, lean_object* v_terminationBy_x3f_x3f_670_, lean_object* v_terminationBy_x3f_671_, lean_object* v_partialFixpoint_x3f_672_, lean_object* v___x_673_, uint8_t v___x_674_, lean_object* v_toPure_675_, lean_object* v_decreasingBy_x3f_676_){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_677_, 0, v_stx_669_);
lean_ctor_set(v___x_677_, 1, v_terminationBy_x3f_x3f_670_);
lean_ctor_set(v___x_677_, 2, v_terminationBy_x3f_671_);
lean_ctor_set(v___x_677_, 3, v_partialFixpoint_x3f_672_);
lean_ctor_set(v___x_677_, 4, v_decreasingBy_x3f_676_);
lean_ctor_set(v___x_677_, 5, v___x_673_);
lean_ctor_set_uint8(v___x_677_, sizeof(void*)*6, v___x_674_);
v___x_678_ = lean_apply_2(v_toPure_675_, lean_box(0), v___x_677_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__1___boxed(lean_object* v_stx_679_, lean_object* v_terminationBy_x3f_x3f_680_, lean_object* v_terminationBy_x3f_681_, lean_object* v_partialFixpoint_x3f_682_, lean_object* v___x_683_, lean_object* v___x_684_, lean_object* v_toPure_685_, lean_object* v_decreasingBy_x3f_686_){
_start:
{
uint8_t v___x_2906__boxed_687_; lean_object* v_res_688_; 
v___x_2906__boxed_687_ = lean_unbox(v___x_684_);
v_res_688_ = l_Lean_Elab_elabTerminationHints___redArg___lam__1(v_stx_679_, v_terminationBy_x3f_x3f_680_, v_terminationBy_x3f_681_, v_partialFixpoint_x3f_682_, v___x_683_, v___x_2906__boxed_687_, v_toPure_685_, v_decreasingBy_x3f_686_);
return v_res_688_;
}
}
static lean_object* _init_l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__1));
v___x_692_ = l_Lean_stringToMessageData(v___x_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2(lean_object* v_stx_693_, lean_object* v_terminationBy_x3f_x3f_694_, lean_object* v_terminationBy_x3f_695_, lean_object* v___x_696_, uint8_t v___x_697_, lean_object* v_toPure_698_, lean_object* v_d_x3f_699_, lean_object* v_toBind_700_, lean_object* v_toFunctor_701_, lean_object* v___f_702_, lean_object* v___x_703_, lean_object* v___x_704_, lean_object* v___x_705_, lean_object* v_inst_706_, lean_object* v_inst_707_, lean_object* v___x_708_, lean_object* v_partialFixpoint_x3f_709_){
_start:
{
lean_object* v___x_710_; lean_object* v___f_711_; 
v___x_710_ = lean_box(v___x_697_);
lean_inc(v_toPure_698_);
v___f_711_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_711_, 0, v_stx_693_);
lean_closure_set(v___f_711_, 1, v_terminationBy_x3f_x3f_694_);
lean_closure_set(v___f_711_, 2, v_terminationBy_x3f_695_);
lean_closure_set(v___f_711_, 3, v_partialFixpoint_x3f_709_);
lean_closure_set(v___f_711_, 4, v___x_696_);
lean_closure_set(v___f_711_, 5, v___x_710_);
lean_closure_set(v___f_711_, 6, v_toPure_698_);
if (lean_obj_tag(v_d_x3f_699_) == 0)
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
lean_dec_ref(v_inst_707_);
lean_dec_ref(v_inst_706_);
lean_dec_ref(v___x_705_);
lean_dec_ref(v___x_704_);
lean_dec_ref(v___x_703_);
lean_dec_ref(v___f_702_);
lean_dec_ref(v_toFunctor_701_);
v___x_712_ = lean_box(0);
v___x_713_ = lean_apply_2(v_toPure_698_, lean_box(0), v___x_712_);
v___x_714_ = lean_apply_4(v_toBind_700_, lean_box(0), lean_box(0), v___x_713_, v___f_711_);
return v___x_714_;
}
else
{
lean_object* v_val_715_; lean_object* v_map_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_734_; 
v_val_715_ = lean_ctor_get(v_d_x3f_699_, 0);
lean_inc(v_val_715_);
lean_dec_ref_known(v_d_x3f_699_, 1);
v_map_716_ = lean_ctor_get(v_toFunctor_701_, 0);
v_isSharedCheck_734_ = !lean_is_exclusive(v_toFunctor_701_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; 
v_unused_735_ = lean_ctor_get(v_toFunctor_701_, 1);
lean_dec(v_unused_735_);
v___x_718_ = v_toFunctor_701_;
v_isShared_719_ = v_isSharedCheck_734_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_map_716_);
lean_dec(v_toFunctor_701_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_734_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___y_721_; lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_724_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__0));
v___x_725_ = l_Lean_Name_mkStr4(v___x_703_, v___x_704_, v___x_705_, v___x_724_);
lean_inc(v_val_715_);
v___x_726_ = l_Lean_Syntax_isOfKind(v_val_715_, v___x_725_);
lean_dec(v___x_725_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; lean_object* v___x_728_; 
lean_del_object(v___x_718_);
lean_dec(v_toPure_698_);
v___x_727_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2, &l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__2___closed__2);
v___x_728_ = l_Lean_throwErrorAt___redArg(v_inst_706_, v_inst_707_, v_val_715_, v___x_727_);
v___y_721_ = v___x_728_;
goto v___jp_720_;
}
else
{
lean_object* v_tactic_729_; lean_object* v___x_731_; 
lean_dec_ref(v_inst_707_);
lean_dec_ref(v_inst_706_);
v_tactic_729_ = l_Lean_Syntax_getArg(v_val_715_, v___x_708_);
if (v_isShared_719_ == 0)
{
lean_ctor_set(v___x_718_, 1, v_tactic_729_);
lean_ctor_set(v___x_718_, 0, v_val_715_);
v___x_731_ = v___x_718_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_val_715_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_tactic_729_);
v___x_731_ = v_reuseFailAlloc_733_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
lean_object* v___x_732_; 
v___x_732_ = lean_apply_2(v_toPure_698_, lean_box(0), v___x_731_);
v___y_721_ = v___x_732_;
goto v___jp_720_;
}
}
v___jp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_apply_4(v_map_716_, lean_box(0), lean_box(0), v___f_702_, v___y_721_);
v___x_723_ = lean_apply_4(v_toBind_700_, lean_box(0), lean_box(0), v___x_722_, v___f_711_);
return v___x_723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__2___boxed(lean_object** _args){
lean_object* v_stx_736_ = _args[0];
lean_object* v_terminationBy_x3f_x3f_737_ = _args[1];
lean_object* v_terminationBy_x3f_738_ = _args[2];
lean_object* v___x_739_ = _args[3];
lean_object* v___x_740_ = _args[4];
lean_object* v_toPure_741_ = _args[5];
lean_object* v_d_x3f_742_ = _args[6];
lean_object* v_toBind_743_ = _args[7];
lean_object* v_toFunctor_744_ = _args[8];
lean_object* v___f_745_ = _args[9];
lean_object* v___x_746_ = _args[10];
lean_object* v___x_747_ = _args[11];
lean_object* v___x_748_ = _args[12];
lean_object* v_inst_749_ = _args[13];
lean_object* v_inst_750_ = _args[14];
lean_object* v___x_751_ = _args[15];
lean_object* v_partialFixpoint_x3f_752_ = _args[16];
_start:
{
uint8_t v___x_2924__boxed_753_; lean_object* v_res_754_; 
v___x_2924__boxed_753_ = lean_unbox(v___x_740_);
v_res_754_ = l_Lean_Elab_elabTerminationHints___redArg___lam__2(v_stx_736_, v_terminationBy_x3f_x3f_737_, v_terminationBy_x3f_738_, v___x_739_, v___x_2924__boxed_753_, v_toPure_741_, v_d_x3f_742_, v_toBind_743_, v_toFunctor_744_, v___f_745_, v___x_746_, v___x_747_, v___x_748_, v_inst_749_, v_inst_750_, v___x_751_, v_partialFixpoint_x3f_752_);
lean_dec(v___x_751_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__3(lean_object* v___f_755_, lean_object* v_partialFixpoint_x3f_756_){
_start:
{
lean_object* v___x_757_; 
v___x_757_ = lean_apply_1(v___f_755_, v_partialFixpoint_x3f_756_);
return v___x_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11(lean_object* v_stx_761_, lean_object* v_terminationBy_x3f_x3f_762_, lean_object* v___x_763_, uint8_t v___x_764_, lean_object* v_toPure_765_, lean_object* v_d_x3f_766_, lean_object* v_toBind_767_, lean_object* v_toFunctor_768_, lean_object* v___f_769_, lean_object* v___x_770_, lean_object* v___x_771_, lean_object* v___x_772_, lean_object* v_inst_773_, lean_object* v_inst_774_, lean_object* v___x_775_, lean_object* v_t_x3f_776_, lean_object* v_terminationBy_x3f_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___f_779_; 
v___x_778_ = lean_box(v___x_764_);
lean_inc(v___x_775_);
lean_inc_ref(v___x_772_);
lean_inc_ref(v___x_771_);
lean_inc_ref(v___x_770_);
lean_inc(v_toBind_767_);
lean_inc(v_toPure_765_);
v___f_779_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__2___boxed), 17, 16);
lean_closure_set(v___f_779_, 0, v_stx_761_);
lean_closure_set(v___f_779_, 1, v_terminationBy_x3f_x3f_762_);
lean_closure_set(v___f_779_, 2, v_terminationBy_x3f_777_);
lean_closure_set(v___f_779_, 3, v___x_763_);
lean_closure_set(v___f_779_, 4, v___x_778_);
lean_closure_set(v___f_779_, 5, v_toPure_765_);
lean_closure_set(v___f_779_, 6, v_d_x3f_766_);
lean_closure_set(v___f_779_, 7, v_toBind_767_);
lean_closure_set(v___f_779_, 8, v_toFunctor_768_);
lean_closure_set(v___f_779_, 9, v___f_769_);
lean_closure_set(v___f_779_, 10, v___x_770_);
lean_closure_set(v___f_779_, 11, v___x_771_);
lean_closure_set(v___f_779_, 12, v___x_772_);
lean_closure_set(v___f_779_, 13, v_inst_773_);
lean_closure_set(v___f_779_, 14, v_inst_774_);
lean_closure_set(v___f_779_, 15, v___x_775_);
if (lean_obj_tag(v_t_x3f_776_) == 1)
{
lean_object* v_val_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_857_; 
v_val_780_ = lean_ctor_get(v_t_x3f_776_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v_t_x3f_776_);
if (v_isSharedCheck_857_ == 0)
{
v___x_782_ = v_t_x3f_776_;
v_isShared_783_ = v_isSharedCheck_857_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_val_780_);
lean_dec(v_t_x3f_776_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_857_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
lean_object* v___x_784_; lean_object* v___x_785_; uint8_t v___x_786_; 
v___x_784_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__0));
lean_inc_ref(v___x_772_);
lean_inc_ref(v___x_771_);
lean_inc_ref(v___x_770_);
v___x_785_ = l_Lean_Name_mkStr4(v___x_770_, v___x_771_, v___x_772_, v___x_784_);
lean_inc(v_val_780_);
v___x_786_ = l_Lean_Syntax_isOfKind(v_val_780_, v___x_785_);
lean_dec(v___x_785_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; lean_object* v___x_788_; uint8_t v___x_789_; 
v___x_787_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__1));
lean_inc_ref(v___x_772_);
lean_inc_ref(v___x_771_);
lean_inc_ref(v___x_770_);
v___x_788_ = l_Lean_Name_mkStr4(v___x_770_, v___x_771_, v___x_772_, v___x_787_);
lean_inc(v_val_780_);
v___x_789_ = l_Lean_Syntax_isOfKind(v_val_780_, v___x_788_);
lean_dec(v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_790_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__2));
v___x_791_ = l_Lean_Name_mkStr4(v___x_770_, v___x_771_, v___x_772_, v___x_790_);
lean_inc(v_val_780_);
v___x_792_ = l_Lean_Syntax_isOfKind(v_val_780_, v___x_791_);
lean_dec(v___x_791_);
if (v___x_792_ == 0)
{
lean_object* v___f_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
lean_del_object(v___x_782_);
lean_dec(v_val_780_);
lean_dec(v___x_775_);
v___f_793_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__3), 2, 1);
lean_closure_set(v___f_793_, 0, v___f_779_);
v___x_794_ = lean_box(0);
v___x_795_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_794_);
v___x_796_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_795_, v___f_793_);
return v___x_796_;
}
else
{
lean_object* v___f_797_; lean_object* v_term_x3f_799_; lean_object* v___x_807_; uint8_t v___x_808_; 
v___f_797_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__3), 2, 1);
lean_closure_set(v___f_797_, 0, v___f_779_);
v___x_807_ = l_Lean_Syntax_getArg(v_val_780_, v___x_775_);
v___x_808_ = l_Lean_Syntax_isNone(v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; uint8_t v___x_810_; 
v___x_809_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_807_);
v___x_810_ = l_Lean_Syntax_matchesNull(v___x_807_, v___x_809_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
lean_dec(v___x_807_);
lean_del_object(v___x_782_);
lean_dec(v_val_780_);
lean_dec(v___x_775_);
v___x_811_ = lean_box(0);
v___x_812_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_811_);
v___x_813_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_812_, v___f_797_);
return v___x_813_;
}
else
{
lean_object* v_term_x3f_814_; lean_object* v___x_815_; 
v_term_x3f_814_ = l_Lean_Syntax_getArg(v___x_807_, v___x_775_);
lean_dec(v___x_775_);
lean_dec(v___x_807_);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v_term_x3f_814_);
v_term_x3f_799_ = v___x_815_;
goto v___jp_798_;
}
}
else
{
lean_object* v___x_816_; 
lean_dec(v___x_807_);
lean_dec(v___x_775_);
v___x_816_ = lean_box(0);
v_term_x3f_799_ = v___x_816_;
goto v___jp_798_;
}
v___jp_798_:
{
uint8_t v___x_800_; lean_object* v___x_801_; lean_object* v___x_803_; 
v___x_800_ = 2;
v___x_801_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_801_, 0, v_val_780_);
lean_ctor_set(v___x_801_, 1, v_term_x3f_799_);
lean_ctor_set_uint8(v___x_801_, sizeof(void*)*2, v___x_800_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_801_);
v___x_803_ = v___x_782_;
goto v_reusejp_802_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v___x_801_);
v___x_803_ = v_reuseFailAlloc_806_;
goto v_reusejp_802_;
}
v_reusejp_802_:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_803_);
v___x_805_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_804_, v___f_797_);
return v___x_805_;
}
}
}
}
else
{
lean_object* v___f_817_; lean_object* v_term_x3f_819_; lean_object* v___x_827_; uint8_t v___x_828_; 
lean_dec_ref(v___x_772_);
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
v___f_817_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__3), 2, 1);
lean_closure_set(v___f_817_, 0, v___f_779_);
v___x_827_ = l_Lean_Syntax_getArg(v_val_780_, v___x_775_);
v___x_828_ = l_Lean_Syntax_isNone(v___x_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_829_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_827_);
v___x_830_ = l_Lean_Syntax_matchesNull(v___x_827_, v___x_829_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
lean_dec(v___x_827_);
lean_del_object(v___x_782_);
lean_dec(v_val_780_);
lean_dec(v___x_775_);
v___x_831_ = lean_box(0);
v___x_832_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_831_);
v___x_833_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_832_, v___f_817_);
return v___x_833_;
}
else
{
lean_object* v_term_x3f_834_; lean_object* v___x_835_; 
v_term_x3f_834_ = l_Lean_Syntax_getArg(v___x_827_, v___x_775_);
lean_dec(v___x_775_);
lean_dec(v___x_827_);
v___x_835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_835_, 0, v_term_x3f_834_);
v_term_x3f_819_ = v___x_835_;
goto v___jp_818_;
}
}
else
{
lean_object* v___x_836_; 
lean_dec(v___x_827_);
lean_dec(v___x_775_);
v___x_836_ = lean_box(0);
v_term_x3f_819_ = v___x_836_;
goto v___jp_818_;
}
v___jp_818_:
{
uint8_t v___x_820_; lean_object* v___x_821_; lean_object* v___x_823_; 
v___x_820_ = 1;
v___x_821_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_821_, 0, v_val_780_);
lean_ctor_set(v___x_821_, 1, v_term_x3f_819_);
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*2, v___x_820_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_821_);
v___x_823_ = v___x_782_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_821_);
v___x_823_ = v_reuseFailAlloc_826_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_823_);
v___x_825_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_824_, v___f_817_);
return v___x_825_;
}
}
}
}
else
{
lean_object* v___f_837_; lean_object* v_term_x3f_839_; lean_object* v___x_847_; uint8_t v___x_848_; 
lean_dec_ref(v___x_772_);
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
v___f_837_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__3), 2, 1);
lean_closure_set(v___f_837_, 0, v___f_779_);
v___x_847_ = l_Lean_Syntax_getArg(v_val_780_, v___x_775_);
v___x_848_ = l_Lean_Syntax_isNone(v___x_847_);
if (v___x_848_ == 0)
{
lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_849_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_847_);
v___x_850_ = l_Lean_Syntax_matchesNull(v___x_847_, v___x_849_);
if (v___x_850_ == 0)
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
lean_dec(v___x_847_);
lean_del_object(v___x_782_);
lean_dec(v_val_780_);
lean_dec(v___x_775_);
v___x_851_ = lean_box(0);
v___x_852_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_851_);
v___x_853_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_852_, v___f_837_);
return v___x_853_;
}
else
{
lean_object* v_term_x3f_854_; lean_object* v___x_855_; 
v_term_x3f_854_ = l_Lean_Syntax_getArg(v___x_847_, v___x_775_);
lean_dec(v___x_775_);
lean_dec(v___x_847_);
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v_term_x3f_854_);
v_term_x3f_839_ = v___x_855_;
goto v___jp_838_;
}
}
else
{
lean_object* v___x_856_; 
lean_dec(v___x_847_);
lean_dec(v___x_775_);
v___x_856_ = lean_box(0);
v_term_x3f_839_ = v___x_856_;
goto v___jp_838_;
}
v___jp_838_:
{
uint8_t v___x_840_; lean_object* v___x_841_; lean_object* v___x_843_; 
v___x_840_ = 0;
v___x_841_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_841_, 0, v_val_780_);
lean_ctor_set(v___x_841_, 1, v_term_x3f_839_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*2, v___x_840_);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 0, v___x_841_);
v___x_843_ = v___x_782_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v___x_841_);
v___x_843_ = v_reuseFailAlloc_846_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
lean_object* v___x_844_; lean_object* v___x_845_; 
v___x_844_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_843_);
v___x_845_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_844_, v___f_837_);
return v___x_845_;
}
}
}
}
}
else
{
lean_object* v___f_858_; lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; 
lean_dec(v_t_x3f_776_);
lean_dec(v___x_775_);
lean_dec_ref(v___x_772_);
lean_dec_ref(v___x_771_);
lean_dec_ref(v___x_770_);
v___f_858_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__3), 2, 1);
lean_closure_set(v___f_858_, 0, v___f_779_);
v___x_859_ = lean_box(0);
v___x_860_ = lean_apply_2(v_toPure_765_, lean_box(0), v___x_859_);
v___x_861_ = lean_apply_4(v_toBind_767_, lean_box(0), lean_box(0), v___x_860_, v___f_858_);
return v___x_861_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_stx_862_ = _args[0];
lean_object* v_terminationBy_x3f_x3f_863_ = _args[1];
lean_object* v___x_864_ = _args[2];
lean_object* v___x_865_ = _args[3];
lean_object* v_toPure_866_ = _args[4];
lean_object* v_d_x3f_867_ = _args[5];
lean_object* v_toBind_868_ = _args[6];
lean_object* v_toFunctor_869_ = _args[7];
lean_object* v___f_870_ = _args[8];
lean_object* v___x_871_ = _args[9];
lean_object* v___x_872_ = _args[10];
lean_object* v___x_873_ = _args[11];
lean_object* v_inst_874_ = _args[12];
lean_object* v_inst_875_ = _args[13];
lean_object* v___x_876_ = _args[14];
lean_object* v_t_x3f_877_ = _args[15];
lean_object* v_terminationBy_x3f_878_ = _args[16];
_start:
{
uint8_t v___x_3013__boxed_879_; lean_object* v_res_880_; 
v___x_3013__boxed_879_ = lean_unbox(v___x_865_);
v_res_880_ = l_Lean_Elab_elabTerminationHints___redArg___lam__11(v_stx_862_, v_terminationBy_x3f_x3f_863_, v___x_864_, v___x_3013__boxed_879_, v_toPure_866_, v_d_x3f_867_, v_toBind_868_, v_toFunctor_869_, v___f_870_, v___x_871_, v___x_872_, v___x_873_, v_inst_874_, v_inst_875_, v___x_876_, v_t_x3f_877_, v_terminationBy_x3f_878_);
return v_res_880_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__4(lean_object* v___f_881_, lean_object* v_terminationBy_x3f_882_){
_start:
{
lean_object* v___x_883_; 
v___x_883_ = lean_apply_1(v___f_881_, v_terminationBy_x3f_882_);
return v___x_883_;
}
}
static lean_object* _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_887_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__2));
v___x_888_ = l_Lean_stringToMessageData(v___x_887_);
return v___x_888_;
}
}
static lean_object* _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__4));
v___x_891_ = l_Lean_stringToMessageData(v___x_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19(lean_object* v_stx_892_, lean_object* v___x_893_, uint8_t v___x_894_, lean_object* v_toPure_895_, lean_object* v_d_x3f_896_, lean_object* v_toBind_897_, lean_object* v_toFunctor_898_, lean_object* v___f_899_, lean_object* v___x_900_, lean_object* v___x_901_, lean_object* v___x_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v___x_905_, lean_object* v_t_x3f_906_, lean_object* v_terminationBy_x3f_x3f_907_){
_start:
{
lean_object* v___x_908_; lean_object* v___f_909_; 
v___x_908_ = lean_box(v___x_894_);
lean_inc(v_t_x3f_906_);
lean_inc(v___x_905_);
lean_inc_ref(v_inst_904_);
lean_inc_ref(v_inst_903_);
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_901_);
lean_inc_ref(v___x_900_);
lean_inc(v_toBind_897_);
lean_inc(v_toPure_895_);
lean_inc(v___x_893_);
v___f_909_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___boxed), 17, 16);
lean_closure_set(v___f_909_, 0, v_stx_892_);
lean_closure_set(v___f_909_, 1, v_terminationBy_x3f_x3f_907_);
lean_closure_set(v___f_909_, 2, v___x_893_);
lean_closure_set(v___f_909_, 3, v___x_908_);
lean_closure_set(v___f_909_, 4, v_toPure_895_);
lean_closure_set(v___f_909_, 5, v_d_x3f_896_);
lean_closure_set(v___f_909_, 6, v_toBind_897_);
lean_closure_set(v___f_909_, 7, v_toFunctor_898_);
lean_closure_set(v___f_909_, 8, v___f_899_);
lean_closure_set(v___f_909_, 9, v___x_900_);
lean_closure_set(v___f_909_, 10, v___x_901_);
lean_closure_set(v___f_909_, 11, v___x_902_);
lean_closure_set(v___f_909_, 12, v_inst_903_);
lean_closure_set(v___f_909_, 13, v_inst_904_);
lean_closure_set(v___f_909_, 14, v___x_905_);
lean_closure_set(v___f_909_, 15, v_t_x3f_906_);
if (lean_obj_tag(v_t_x3f_906_) == 1)
{
lean_object* v_val_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_1022_; 
v_val_910_ = lean_ctor_get(v_t_x3f_906_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_t_x3f_906_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_912_ = v_t_x3f_906_;
v_isShared_913_ = v_isSharedCheck_1022_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_val_910_);
lean_dec(v_t_x3f_906_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_1022_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v___x_914_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__0));
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_901_);
lean_inc_ref(v___x_900_);
v___x_915_ = l_Lean_Name_mkStr4(v___x_900_, v___x_901_, v___x_902_, v___x_914_);
lean_inc(v_val_910_);
v___x_916_ = l_Lean_Syntax_isOfKind(v_val_910_, v___x_915_);
lean_dec(v___x_915_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
lean_del_object(v___x_912_);
lean_dec(v___x_893_);
v___x_917_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__1));
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_901_);
lean_inc_ref(v___x_900_);
v___x_918_ = l_Lean_Name_mkStr4(v___x_900_, v___x_901_, v___x_902_, v___x_917_);
lean_inc(v_val_910_);
v___x_919_ = l_Lean_Syntax_isOfKind(v_val_910_, v___x_918_);
lean_dec(v___x_918_);
if (v___x_919_ == 0)
{
lean_object* v___x_920_; lean_object* v___x_921_; uint8_t v___x_922_; 
v___x_920_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__0));
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_901_);
lean_inc_ref(v___x_900_);
v___x_921_ = l_Lean_Name_mkStr4(v___x_900_, v___x_901_, v___x_902_, v___x_920_);
lean_inc(v_val_910_);
v___x_922_ = l_Lean_Syntax_isOfKind(v_val_910_, v___x_921_);
lean_dec(v___x_921_);
if (v___x_922_ == 0)
{
lean_object* v___x_923_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_923_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__1));
lean_inc_ref(v___x_902_);
lean_inc_ref(v___x_901_);
lean_inc_ref(v___x_900_);
v___x_924_ = l_Lean_Name_mkStr4(v___x_900_, v___x_901_, v___x_902_, v___x_923_);
lean_inc(v_val_910_);
v___x_925_ = l_Lean_Syntax_isOfKind(v_val_910_, v___x_924_);
lean_dec(v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v___x_928_; 
v___x_926_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___lam__11___closed__2));
v___x_927_ = l_Lean_Name_mkStr4(v___x_900_, v___x_901_, v___x_902_, v___x_926_);
lean_inc(v_val_910_);
v___x_928_ = l_Lean_Syntax_isOfKind(v_val_910_, v___x_927_);
lean_dec(v___x_927_);
if (v___x_928_ == 0)
{
lean_object* v___f_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; 
lean_dec(v___x_905_);
lean_dec(v_toPure_895_);
v___f_929_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_929_, 0, v___f_909_);
v___x_930_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_931_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_930_);
v___x_932_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_931_, v___f_929_);
return v___x_932_;
}
else
{
lean_object* v___f_933_; lean_object* v___x_938_; uint8_t v___x_939_; 
v___f_933_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_933_, 0, v___f_909_);
v___x_938_ = l_Lean_Syntax_getArg(v_val_910_, v___x_905_);
lean_dec(v___x_905_);
v___x_939_ = l_Lean_Syntax_isNone(v___x_938_);
if (v___x_939_ == 0)
{
lean_object* v___x_940_; uint8_t v___x_941_; 
v___x_940_ = lean_unsigned_to_nat(2u);
v___x_941_ = l_Lean_Syntax_matchesNull(v___x_938_, v___x_940_);
if (v___x_941_ == 0)
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
lean_dec(v_toPure_895_);
v___x_942_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_943_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_942_);
v___x_944_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_943_, v___f_933_);
return v___x_944_;
}
else
{
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_934_;
}
}
else
{
lean_dec(v___x_938_);
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_934_;
}
v___jp_934_:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_935_ = lean_box(0);
v___x_936_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_935_);
v___x_937_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_936_, v___f_933_);
return v___x_937_;
}
}
}
else
{
lean_object* v___f_945_; lean_object* v___x_950_; uint8_t v___x_951_; 
lean_dec_ref(v___x_902_);
lean_dec_ref(v___x_901_);
lean_dec_ref(v___x_900_);
v___f_945_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_945_, 0, v___f_909_);
v___x_950_ = l_Lean_Syntax_getArg(v_val_910_, v___x_905_);
lean_dec(v___x_905_);
v___x_951_ = l_Lean_Syntax_isNone(v___x_950_);
if (v___x_951_ == 0)
{
lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_952_ = lean_unsigned_to_nat(2u);
v___x_953_ = l_Lean_Syntax_matchesNull(v___x_950_, v___x_952_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
lean_dec(v_toPure_895_);
v___x_954_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_955_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_954_);
v___x_956_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_955_, v___f_945_);
return v___x_956_;
}
else
{
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_946_;
}
}
else
{
lean_dec(v___x_950_);
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_946_;
}
v___jp_946_:
{
lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_947_ = lean_box(0);
v___x_948_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_947_);
v___x_949_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_948_, v___f_945_);
return v___x_949_;
}
}
}
else
{
lean_object* v___f_957_; lean_object* v___x_962_; uint8_t v___x_963_; 
lean_dec_ref(v___x_902_);
lean_dec_ref(v___x_901_);
lean_dec_ref(v___x_900_);
v___f_957_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_957_, 0, v___f_909_);
v___x_962_ = l_Lean_Syntax_getArg(v_val_910_, v___x_905_);
lean_dec(v___x_905_);
v___x_963_ = l_Lean_Syntax_isNone(v___x_962_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_964_ = lean_unsigned_to_nat(2u);
v___x_965_ = l_Lean_Syntax_matchesNull(v___x_962_, v___x_964_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
lean_dec(v_toPure_895_);
v___x_966_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_967_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_966_);
v___x_968_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_967_, v___f_957_);
return v___x_968_;
}
else
{
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_958_;
}
}
else
{
lean_dec(v___x_962_);
lean_dec(v_val_910_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
goto v___jp_958_;
}
v___jp_958_:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = lean_box(0);
v___x_960_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_959_);
v___x_961_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_960_, v___f_957_);
return v___x_961_;
}
}
}
else
{
lean_object* v___f_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; 
lean_dec(v_val_910_);
lean_dec(v___x_905_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
lean_dec_ref(v___x_902_);
lean_dec_ref(v___x_901_);
lean_dec_ref(v___x_900_);
v___f_969_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_969_, 0, v___f_909_);
v___x_970_ = lean_box(0);
v___x_971_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_970_);
v___x_972_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_971_, v___f_969_);
return v___x_972_;
}
}
else
{
lean_object* v___f_973_; uint8_t v___y_975_; lean_object* v___y_976_; lean_object* v___y_977_; uint8_t v___y_978_; uint8_t v___y_986_; lean_object* v___y_987_; uint8_t v___y_988_; lean_object* v_s_995_; lean_object* v___x_1013_; uint8_t v___x_1014_; 
lean_dec_ref(v___x_902_);
lean_dec_ref(v___x_901_);
lean_dec_ref(v___x_900_);
v___f_973_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_973_, 0, v___f_909_);
v___x_1013_ = l_Lean_Syntax_getArg(v_val_910_, v___x_905_);
v___x_1014_ = l_Lean_Syntax_isNone(v___x_1013_);
if (v___x_1014_ == 0)
{
uint8_t v___x_1015_; 
lean_inc(v___x_1013_);
v___x_1015_ = l_Lean_Syntax_matchesNull(v___x_1013_, v___x_905_);
lean_dec(v___x_905_);
if (v___x_1015_ == 0)
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
lean_dec(v___x_1013_);
lean_del_object(v___x_912_);
lean_dec(v_toPure_895_);
lean_dec(v___x_893_);
v___x_1016_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_1017_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_1016_);
v___x_1018_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_1017_, v___f_973_);
return v___x_1018_;
}
else
{
lean_object* v_s_1019_; lean_object* v___x_1020_; 
v_s_1019_ = l_Lean_Syntax_getArg(v___x_1013_, v___x_893_);
lean_dec(v___x_1013_);
v___x_1020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1020_, 0, v_s_1019_);
v_s_995_ = v___x_1020_;
goto v___jp_994_;
}
}
else
{
lean_object* v___x_1021_; 
lean_dec(v___x_1013_);
lean_dec(v___x_905_);
v___x_1021_ = lean_box(0);
v_s_995_ = v___x_1021_;
goto v___jp_994_;
}
v___jp_974_:
{
lean_object* v___x_979_; lean_object* v___x_981_; 
v___x_979_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_979_, 0, v_val_910_);
lean_ctor_set(v___x_979_, 1, v___y_977_);
lean_ctor_set(v___x_979_, 2, v___y_976_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*3, v___y_978_);
lean_ctor_set_uint8(v___x_979_, sizeof(void*)*3 + 1, v___y_975_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 0, v___x_979_);
v___x_981_ = v___x_912_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v___x_979_);
v___x_981_ = v_reuseFailAlloc_984_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_981_);
v___x_983_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_982_, v___f_973_);
return v___x_983_;
}
}
v___jp_985_:
{
lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_989_ = lean_mk_empty_array_with_capacity(v___x_893_);
lean_dec(v___x_893_);
v___x_990_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_990_, 0, v_val_910_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
lean_ctor_set(v___x_990_, 2, v___y_987_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3, v___y_988_);
lean_ctor_set_uint8(v___x_990_, sizeof(void*)*3 + 1, v___y_986_);
v___x_991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_991_, 0, v___x_990_);
v___x_992_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_991_);
v___x_993_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_992_, v___f_973_);
return v___x_993_;
}
v___jp_994_:
{
lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_996_ = lean_unsigned_to_nat(2u);
v___x_997_ = l_Lean_Syntax_getArg(v_val_910_, v___x_996_);
lean_inc(v___x_997_);
v___x_998_ = l_Lean_Syntax_matchesNull(v___x_997_, v___x_996_);
if (v___x_998_ == 0)
{
uint8_t v___x_999_; 
lean_del_object(v___x_912_);
v___x_999_ = l_Lean_Syntax_matchesNull(v___x_997_, v___x_893_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
lean_dec(v_s_995_);
lean_dec(v_toPure_895_);
lean_dec(v___x_893_);
v___x_1000_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__3);
v___x_1001_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_1000_);
v___x_1002_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_1001_, v___f_973_);
return v___x_1002_;
}
else
{
lean_object* v___x_1003_; lean_object* v_body_1004_; 
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
v___x_1003_ = lean_unsigned_to_nat(3u);
v_body_1004_ = l_Lean_Syntax_getArg(v_val_910_, v___x_1003_);
if (lean_obj_tag(v_s_995_) == 0)
{
v___y_986_ = v___x_998_;
v___y_987_ = v_body_1004_;
v___y_988_ = v___x_998_;
goto v___jp_985_;
}
else
{
lean_dec_ref_known(v_s_995_, 1);
v___y_986_ = v___x_998_;
v___y_987_ = v_body_1004_;
v___y_988_ = v___x_999_;
goto v___jp_985_;
}
}
}
else
{
lean_object* v___x_1005_; uint8_t v___x_1006_; 
v___x_1005_ = l_Lean_Syntax_getArg(v___x_997_, v___x_893_);
lean_dec(v___x_997_);
lean_inc(v___x_1005_);
v___x_1006_ = l_Lean_Syntax_matchesNull(v___x_1005_, v___x_893_);
lean_dec(v___x_893_);
if (v___x_1006_ == 0)
{
lean_object* v___x_1007_; lean_object* v_body_1008_; lean_object* v_vars_1009_; 
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
v___x_1007_ = lean_unsigned_to_nat(3u);
v_body_1008_ = l_Lean_Syntax_getArg(v_val_910_, v___x_1007_);
v_vars_1009_ = l_Lean_Syntax_getArgs(v___x_1005_);
lean_dec(v___x_1005_);
if (lean_obj_tag(v_s_995_) == 0)
{
v___y_975_ = v___x_1006_;
v___y_976_ = v_body_1008_;
v___y_977_ = v_vars_1009_;
v___y_978_ = v___x_1006_;
goto v___jp_974_;
}
else
{
lean_dec_ref_known(v_s_995_, 1);
v___y_975_ = v___x_1006_;
v___y_976_ = v_body_1008_;
v___y_977_ = v_vars_1009_;
v___y_978_ = v___x_998_;
goto v___jp_974_;
}
}
else
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
lean_dec(v___x_1005_);
lean_dec(v_s_995_);
lean_del_object(v___x_912_);
lean_dec(v_toPure_895_);
v___x_1010_ = lean_obj_once(&l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5, &l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5_once, _init_l_Lean_Elab_elabTerminationHints___redArg___lam__19___closed__5);
v___x_1011_ = l_Lean_throwErrorAt___redArg(v_inst_903_, v_inst_904_, v_val_910_, v___x_1010_);
v___x_1012_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_1011_, v___f_973_);
return v___x_1012_;
}
}
}
}
}
}
else
{
lean_object* v___f_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_dec(v_t_x3f_906_);
lean_dec(v___x_905_);
lean_dec_ref(v_inst_904_);
lean_dec_ref(v_inst_903_);
lean_dec_ref(v___x_902_);
lean_dec_ref(v___x_901_);
lean_dec_ref(v___x_900_);
lean_dec(v___x_893_);
v___f_1023_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__4), 2, 1);
lean_closure_set(v___f_1023_, 0, v___f_909_);
v___x_1024_ = lean_box(0);
v___x_1025_ = lean_apply_2(v_toPure_895_, lean_box(0), v___x_1024_);
v___x_1026_ = lean_apply_4(v_toBind_897_, lean_box(0), lean_box(0), v___x_1025_, v___f_1023_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__19___boxed(lean_object* v_stx_1027_, lean_object* v___x_1028_, lean_object* v___x_1029_, lean_object* v_toPure_1030_, lean_object* v_d_x3f_1031_, lean_object* v_toBind_1032_, lean_object* v_toFunctor_1033_, lean_object* v___f_1034_, lean_object* v___x_1035_, lean_object* v___x_1036_, lean_object* v___x_1037_, lean_object* v_inst_1038_, lean_object* v_inst_1039_, lean_object* v___x_1040_, lean_object* v_t_x3f_1041_, lean_object* v_terminationBy_x3f_x3f_1042_){
_start:
{
uint8_t v___x_3237__boxed_1043_; lean_object* v_res_1044_; 
v___x_3237__boxed_1043_ = lean_unbox(v___x_1029_);
v_res_1044_ = l_Lean_Elab_elabTerminationHints___redArg___lam__19(v_stx_1027_, v___x_1028_, v___x_3237__boxed_1043_, v_toPure_1030_, v_d_x3f_1031_, v_toBind_1032_, v_toFunctor_1033_, v___f_1034_, v___x_1035_, v___x_1036_, v___x_1037_, v_inst_1038_, v_inst_1039_, v___x_1040_, v_t_x3f_1041_, v_terminationBy_x3f_x3f_1042_);
return v_res_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg___lam__5(lean_object* v___f_1045_, lean_object* v_terminationBy_x3f_x3f_1046_){
_start:
{
lean_object* v___x_1047_; 
v___x_1047_ = lean_apply_1(v___f_1045_, v_terminationBy_x3f_x3f_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints___redArg(lean_object* v_inst_1070_, lean_object* v_inst_1071_, lean_object* v_stx_1072_){
_start:
{
if (lean_obj_tag(v_stx_1072_) == 0)
{
lean_object* v_toApplicative_1073_; lean_object* v_toPure_1074_; uint8_t v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; 
v_toApplicative_1073_ = lean_ctor_get(v_inst_1070_, 0);
lean_inc_ref(v_toApplicative_1073_);
lean_dec_ref(v_inst_1071_);
lean_dec_ref(v_inst_1070_);
v_toPure_1074_ = lean_ctor_get(v_toApplicative_1073_, 1);
lean_inc(v_toPure_1074_);
lean_dec_ref(v_toApplicative_1073_);
v___x_1075_ = 1;
v___x_1076_ = lean_unsigned_to_nat(0u);
v___x_1077_ = lean_box(0);
v___x_1078_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1078_, 0, v_stx_1072_);
lean_ctor_set(v___x_1078_, 1, v___x_1077_);
lean_ctor_set(v___x_1078_, 2, v___x_1077_);
lean_ctor_set(v___x_1078_, 3, v___x_1077_);
lean_ctor_set(v___x_1078_, 4, v___x_1077_);
lean_ctor_set(v___x_1078_, 5, v___x_1076_);
lean_ctor_set_uint8(v___x_1078_, sizeof(void*)*6, v___x_1075_);
v___x_1079_ = lean_apply_2(v_toPure_1074_, lean_box(0), v___x_1078_);
return v___x_1079_;
}
else
{
lean_object* v_toApplicative_1080_; lean_object* v_toBind_1081_; lean_object* v_toFunctor_1082_; lean_object* v_toPure_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; uint8_t v___x_1088_; 
v_toApplicative_1080_ = lean_ctor_get(v_inst_1070_, 0);
v_toBind_1081_ = lean_ctor_get(v_inst_1070_, 1);
v_toFunctor_1082_ = lean_ctor_get(v_toApplicative_1080_, 0);
v_toPure_1083_ = lean_ctor_get(v_toApplicative_1080_, 1);
v___x_1084_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__0));
v___x_1085_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__1));
v___x_1086_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__2));
v___x_1087_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__4));
lean_inc(v_stx_1072_);
v___x_1088_ = l_Lean_Syntax_isOfKind(v_stx_1072_, v___x_1087_);
if (v___x_1088_ == 0)
{
lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1089_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__5));
v___x_1090_ = lean_box(0);
lean_inc_n(v_stx_1072_, 2);
v___x_1091_ = l_Lean_Syntax_formatStx(v_stx_1072_, v___x_1090_, v___x_1088_);
v___x_1092_ = l_Std_Format_defWidth;
v___x_1093_ = lean_unsigned_to_nat(0u);
v___x_1094_ = l_Std_Format_pretty(v___x_1091_, v___x_1092_, v___x_1093_, v___x_1093_);
v___x_1095_ = lean_string_append(v___x_1089_, v___x_1094_);
lean_dec_ref(v___x_1094_);
v___x_1096_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__6));
v___x_1097_ = lean_string_append(v___x_1095_, v___x_1096_);
v___x_1098_ = l_Lean_Syntax_getKind(v_stx_1072_);
v___x_1099_ = 1;
v___x_1100_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1098_, v___x_1099_);
v___x_1101_ = lean_string_append(v___x_1097_, v___x_1100_);
lean_dec_ref(v___x_1100_);
v___x_1102_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
v___x_1103_ = l_Lean_MessageData_ofFormat(v___x_1102_);
v___x_1104_ = l_Lean_throwErrorAt___redArg(v_inst_1070_, v_inst_1071_, v_stx_1072_, v___x_1103_);
return v___x_1104_;
}
else
{
lean_object* v___f_1105_; lean_object* v___x_1106_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v_d_x3f_1110_; lean_object* v_t_x3f_1135_; lean_object* v___x_1173_; uint8_t v___x_1174_; 
v___f_1105_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__7));
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1173_ = l_Lean_Syntax_getArg(v_stx_1072_, v___x_1106_);
v___x_1174_ = l_Lean_Syntax_isNone(v___x_1173_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; uint8_t v___x_1176_; 
v___x_1175_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1173_);
v___x_1176_ = l_Lean_Syntax_matchesNull(v___x_1173_, v___x_1175_);
if (v___x_1176_ == 0)
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
lean_dec(v___x_1173_);
v___x_1177_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__5));
v___x_1178_ = lean_box(0);
lean_inc_n(v_stx_1072_, 2);
v___x_1179_ = l_Lean_Syntax_formatStx(v_stx_1072_, v___x_1178_, v___x_1176_);
v___x_1180_ = l_Std_Format_defWidth;
v___x_1181_ = l_Std_Format_pretty(v___x_1179_, v___x_1180_, v___x_1106_, v___x_1106_);
v___x_1182_ = lean_string_append(v___x_1177_, v___x_1181_);
lean_dec_ref(v___x_1181_);
v___x_1183_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__6));
v___x_1184_ = lean_string_append(v___x_1182_, v___x_1183_);
v___x_1185_ = l_Lean_Syntax_getKind(v_stx_1072_);
v___x_1186_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1185_, v___x_1088_);
v___x_1187_ = lean_string_append(v___x_1184_, v___x_1186_);
lean_dec_ref(v___x_1186_);
v___x_1188_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___x_1187_);
v___x_1189_ = l_Lean_MessageData_ofFormat(v___x_1188_);
v___x_1190_ = l_Lean_throwErrorAt___redArg(v_inst_1070_, v_inst_1071_, v_stx_1072_, v___x_1189_);
return v___x_1190_;
}
else
{
lean_object* v_t_x3f_1191_; lean_object* v___x_1192_; 
v_t_x3f_1191_ = l_Lean_Syntax_getArg(v___x_1173_, v___x_1106_);
lean_dec(v___x_1173_);
v___x_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1192_, 0, v_t_x3f_1191_);
v_t_x3f_1135_ = v___x_1192_;
goto v___jp_1134_;
}
}
else
{
lean_object* v___x_1193_; 
lean_dec(v___x_1173_);
v___x_1193_ = lean_box(0);
v_t_x3f_1135_ = v___x_1193_;
goto v___jp_1134_;
}
v___jp_1107_:
{
lean_object* v___x_1111_; lean_object* v___f_1112_; 
v___x_1111_ = lean_box(v___x_1088_);
lean_inc(v___y_1109_);
lean_inc(v_toBind_1081_);
lean_inc(v_toPure_1083_);
v___f_1112_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__19___boxed), 16, 15);
lean_closure_set(v___f_1112_, 0, v_stx_1072_);
lean_closure_set(v___f_1112_, 1, v___x_1106_);
lean_closure_set(v___f_1112_, 2, v___x_1111_);
lean_closure_set(v___f_1112_, 3, v_toPure_1083_);
lean_closure_set(v___f_1112_, 4, v_d_x3f_1110_);
lean_closure_set(v___f_1112_, 5, v_toBind_1081_);
lean_closure_set(v___f_1112_, 6, v_toFunctor_1082_);
lean_closure_set(v___f_1112_, 7, v___f_1105_);
lean_closure_set(v___f_1112_, 8, v___x_1084_);
lean_closure_set(v___f_1112_, 9, v___x_1085_);
lean_closure_set(v___f_1112_, 10, v___x_1086_);
lean_closure_set(v___f_1112_, 11, v_inst_1070_);
lean_closure_set(v___f_1112_, 12, v_inst_1071_);
lean_closure_set(v___f_1112_, 13, v___y_1108_);
lean_closure_set(v___f_1112_, 14, v___y_1109_);
if (lean_obj_tag(v___y_1109_) == 1)
{
lean_object* v_val_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1129_; 
v_val_1113_ = lean_ctor_get(v___y_1109_, 0);
v_isSharedCheck_1129_ = !lean_is_exclusive(v___y_1109_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1115_ = v___y_1109_;
v_isShared_1116_ = v_isSharedCheck_1129_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_val_1113_);
lean_dec(v___y_1109_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1129_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__8));
lean_inc(v_val_1113_);
v___x_1118_ = l_Lean_Syntax_isOfKind(v_val_1113_, v___x_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___f_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
lean_del_object(v___x_1115_);
lean_dec(v_val_1113_);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1119_, 0, v___f_1112_);
v___x_1120_ = lean_box(0);
v___x_1121_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1120_);
v___x_1122_ = lean_apply_4(v_toBind_1081_, lean_box(0), lean_box(0), v___x_1121_, v___f_1119_);
return v___x_1122_;
}
else
{
lean_object* v___f_1123_; lean_object* v___x_1125_; 
v___f_1123_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1123_, 0, v___f_1112_);
if (v_isShared_1116_ == 0)
{
v___x_1125_ = v___x_1115_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_val_1113_);
v___x_1125_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1125_);
v___x_1127_ = lean_apply_4(v_toBind_1081_, lean_box(0), lean_box(0), v___x_1126_, v___f_1123_);
return v___x_1127_;
}
}
}
}
else
{
lean_object* v___f_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
lean_dec(v___y_1109_);
v___f_1130_ = lean_alloc_closure((void*)(l_Lean_Elab_elabTerminationHints___redArg___lam__5), 2, 1);
lean_closure_set(v___f_1130_, 0, v___f_1112_);
v___x_1131_ = lean_box(0);
v___x_1132_ = lean_apply_2(v_toPure_1083_, lean_box(0), v___x_1131_);
v___x_1133_ = lean_apply_4(v_toBind_1081_, lean_box(0), lean_box(0), v___x_1132_, v___f_1130_);
return v___x_1133_;
}
}
v___jp_1134_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; uint8_t v___x_1138_; 
v___x_1136_ = lean_unsigned_to_nat(1u);
v___x_1137_ = l_Lean_Syntax_getArg(v_stx_1072_, v___x_1136_);
v___x_1138_ = l_Lean_Syntax_isNone(v___x_1137_);
if (v___x_1138_ == 0)
{
uint8_t v___x_1139_; 
lean_inc(v___x_1137_);
v___x_1139_ = l_Lean_Syntax_matchesNull(v___x_1137_, v___x_1136_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; 
lean_dec(v___x_1137_);
lean_dec(v_t_x3f_1135_);
v___x_1140_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__5));
v___x_1141_ = lean_box(0);
lean_inc_n(v_stx_1072_, 2);
v___x_1142_ = l_Lean_Syntax_formatStx(v_stx_1072_, v___x_1141_, v___x_1139_);
v___x_1143_ = l_Std_Format_defWidth;
v___x_1144_ = l_Std_Format_pretty(v___x_1142_, v___x_1143_, v___x_1106_, v___x_1106_);
v___x_1145_ = lean_string_append(v___x_1140_, v___x_1144_);
lean_dec_ref(v___x_1144_);
v___x_1146_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__6));
v___x_1147_ = lean_string_append(v___x_1145_, v___x_1146_);
v___x_1148_ = l_Lean_Syntax_getKind(v_stx_1072_);
v___x_1149_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1148_, v___x_1088_);
v___x_1150_ = lean_string_append(v___x_1147_, v___x_1149_);
lean_dec_ref(v___x_1149_);
v___x_1151_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
v___x_1152_ = l_Lean_MessageData_ofFormat(v___x_1151_);
v___x_1153_ = l_Lean_throwErrorAt___redArg(v_inst_1070_, v_inst_1071_, v_stx_1072_, v___x_1152_);
return v___x_1153_;
}
else
{
lean_object* v_d_x3f_1154_; lean_object* v___x_1155_; uint8_t v___x_1156_; 
v_d_x3f_1154_ = l_Lean_Syntax_getArg(v___x_1137_, v___x_1106_);
lean_dec(v___x_1137_);
v___x_1155_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__9));
lean_inc(v_d_x3f_1154_);
v___x_1156_ = l_Lean_Syntax_isOfKind(v_d_x3f_1154_, v___x_1155_);
if (v___x_1156_ == 0)
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
lean_dec(v_d_x3f_1154_);
lean_dec(v_t_x3f_1135_);
v___x_1157_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__5));
v___x_1158_ = lean_box(0);
lean_inc_n(v_stx_1072_, 2);
v___x_1159_ = l_Lean_Syntax_formatStx(v_stx_1072_, v___x_1158_, v___x_1138_);
v___x_1160_ = l_Std_Format_defWidth;
v___x_1161_ = l_Std_Format_pretty(v___x_1159_, v___x_1160_, v___x_1106_, v___x_1106_);
v___x_1162_ = lean_string_append(v___x_1157_, v___x_1161_);
lean_dec_ref(v___x_1161_);
v___x_1163_ = ((lean_object*)(l_Lean_Elab_elabTerminationHints___redArg___closed__6));
v___x_1164_ = lean_string_append(v___x_1162_, v___x_1163_);
v___x_1165_ = l_Lean_Syntax_getKind(v_stx_1072_);
v___x_1166_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1165_, v___x_1139_);
v___x_1167_ = lean_string_append(v___x_1164_, v___x_1166_);
lean_dec_ref(v___x_1166_);
v___x_1168_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
v___x_1169_ = l_Lean_MessageData_ofFormat(v___x_1168_);
v___x_1170_ = l_Lean_throwErrorAt___redArg(v_inst_1070_, v_inst_1071_, v_stx_1072_, v___x_1169_);
return v___x_1170_;
}
else
{
lean_object* v___x_1171_; 
lean_inc(v_toPure_1083_);
lean_inc_ref(v_toFunctor_1082_);
lean_inc(v_toBind_1081_);
v___x_1171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1171_, 0, v_d_x3f_1154_);
v___y_1108_ = v___x_1136_;
v___y_1109_ = v_t_x3f_1135_;
v_d_x3f_1110_ = v___x_1171_;
goto v___jp_1107_;
}
}
}
else
{
lean_object* v___x_1172_; 
lean_inc(v_toPure_1083_);
lean_inc_ref(v_toFunctor_1082_);
lean_inc(v_toBind_1081_);
lean_dec(v___x_1137_);
v___x_1172_ = lean_box(0);
v___y_1108_ = v___x_1136_;
v___y_1109_ = v_t_x3f_1135_;
v_d_x3f_1110_ = v___x_1172_;
goto v___jp_1107_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_elabTerminationHints(lean_object* v_m_1194_, lean_object* v_inst_1195_, lean_object* v_inst_1196_, lean_object* v_stx_1197_){
_start:
{
lean_object* v___x_1198_; 
v___x_1198_ = l_Lean_Elab_elabTerminationHints___redArg(v_inst_1195_, v_inst_1196_, v_stx_1197_);
return v___x_1198_;
}
}
lean_object* runtime_initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_TerminationHint(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_instInhabitedPartialFixpointType_default = _init_l_Lean_Elab_instInhabitedPartialFixpointType_default();
l_Lean_Elab_instInhabitedPartialFixpointType = _init_l_Lean_Elab_instInhabitedPartialFixpointType();
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Term(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_TerminationHint(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Lean_Parser_Term(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_TerminationHint(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_TerminationHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_TerminationHint(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_TerminationHint(builtin);
}
#ifdef __cplusplus
}
#endif
