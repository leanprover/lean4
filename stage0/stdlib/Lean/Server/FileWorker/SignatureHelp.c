// Lean compiler output
// Module: Lean.Server.FileWorker.SignatureHelp
// Imports: public import Lean.Elab.InfoTree.Util public import Lean.Data.Lsp public import Init.Data.List.Sort.Basic import Init.Data.List.Sort.Impl import Lean.PrettyPrinter.Delaborator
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
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_lineStart(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRangeWithTrailing_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_instBEqRange_beq(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_hasArgs(lean_object*);
uint8_t l_Lean_Syntax_Range_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Syntax_findStack_x3f(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_smallestInfo_x3f(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_PrettyPrinter_Delaborator_delabForallWithSignature___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_PrettyPrinter_delabCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_PrettyPrinter_ppTerm(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PrettyPrinter_Delaborator_delabForallWithSignature___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "--"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__0 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__1 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__1_value;
static lean_once_cell_t l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2;
static lean_once_cell_t l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "pipeProj"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__3 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__3_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__3_value),LEAN_SCALAR_PTR_LITERAL(104, 78, 204, 170, 128, 130, 207, 24)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "proj"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__5 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__5_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 149, 207, 196, 17, 4, 77, 74)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "dotIdent"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__7 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__7_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__7_value),LEAN_SCALAR_PTR_LITERAL(173, 139, 76, 218, 89, 59, 213, 196)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__10 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__10_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__10_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__12 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__12_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__12_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__13 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__13_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__14 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__14_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value_aux_2),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__14_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_<|_"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__16 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__16_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__16_value),LEAN_SCALAR_PTR_LITERAL(152, 38, 96, 140, 215, 46, 31, 82)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__17 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__17_value;
static const lean_string_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "term_$__"};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__18 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__18_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__18_value),LEAN_SCALAR_PTR_LITERAL(19, 217, 134, 45, 19, 162, 148, 100)}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__19 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__19_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__21 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__21_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__22 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__22_value;
static const lean_ctor_object l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__23 = (const lean_object*)&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__23_value;
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1(uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__1_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0;
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__0_value;
static const lean_array_object l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = l_Lean_Syntax_instBEqRange_beq(v_val_6_, v_val_7_);
return v___x_8_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0___boxed(lean_object* v_x_9_, lean_object* v_x_10_){
_start:
{
uint8_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0(v_x_9_, v_x_10_);
lean_dec(v_x_10_);
lean_dec(v_x_9_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg(lean_object* v_e_13_, lean_object* v___y_14_){
_start:
{
uint8_t v___x_16_; 
v___x_16_ = l_Lean_Expr_hasMVar(v_e_13_);
if (v___x_16_ == 0)
{
uint8_t v_tag_17_; 
v_tag_17_ = 0;
struct lean_results_1 _res = {v_e_13_, v_tag_17_};
return _res;
}
else
{
lean_object* v___x_18_; lean_object* v_mctx_19_; lean_object* v___x_20_; lean_object* v_fst_21_; lean_object* v_snd_22_; lean_object* v___x_23_; lean_object* v_cache_24_; lean_object* v_zetaDeltaFVarIds_25_; lean_object* v_postponed_26_; lean_object* v_diag_27_; lean_object* v___x_29_; uint8_t v_isShared_30_; uint8_t v_isSharedCheck_36_; 
v___x_18_ = lean_st_ref_get(v___y_14_);
v_mctx_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc_ref(v_mctx_19_);
lean_dec(v___x_18_);
v___x_20_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_13_, v_mctx_19_);
v_fst_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc(v_fst_21_);
v_snd_22_ = lean_ctor_get(v___x_20_, 1);
lean_inc(v_snd_22_);
lean_dec_ref(v___x_20_);
v___x_23_ = lean_st_ref_take(v___y_14_);
v_cache_24_ = lean_ctor_get(v___x_23_, 1);
v_zetaDeltaFVarIds_25_ = lean_ctor_get(v___x_23_, 2);
v_postponed_26_ = lean_ctor_get(v___x_23_, 3);
v_diag_27_ = lean_ctor_get(v___x_23_, 4);
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_23_);
if (v_isSharedCheck_36_ == 0)
{
lean_object* v_unused_37_; 
v_unused_37_ = lean_ctor_get(v___x_23_, 0);
lean_dec(v_unused_37_);
v___x_29_ = v___x_23_;
v_isShared_30_ = v_isSharedCheck_36_;
goto v_resetjp_28_;
}
else
{
lean_inc(v_diag_27_);
lean_inc(v_postponed_26_);
lean_inc(v_zetaDeltaFVarIds_25_);
lean_inc(v_cache_24_);
lean_dec(v___x_23_);
v___x_29_ = lean_box(0);
v_isShared_30_ = v_isSharedCheck_36_;
goto v_resetjp_28_;
}
v_resetjp_28_:
{
lean_object* v___x_32_; 
if (v_isShared_30_ == 0)
{
lean_ctor_set(v___x_29_, 0, v_snd_22_);
v___x_32_ = v___x_29_;
goto v_reusejp_31_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v_snd_22_);
lean_ctor_set(v_reuseFailAlloc_35_, 1, v_cache_24_);
lean_ctor_set(v_reuseFailAlloc_35_, 2, v_zetaDeltaFVarIds_25_);
lean_ctor_set(v_reuseFailAlloc_35_, 3, v_postponed_26_);
lean_ctor_set(v_reuseFailAlloc_35_, 4, v_diag_27_);
v___x_32_ = v_reuseFailAlloc_35_;
goto v_reusejp_31_;
}
v_reusejp_31_:
{
lean_object* v___x_33_; uint8_t v_tag_34_; 
v___x_33_ = lean_st_ref_put(v___y_14_, v___x_32_);
v_tag_34_ = 0;
struct lean_results_1 _res = {v_fst_21_, v_tag_34_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg___boxed(lean_object* v_e_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg(v_e_38_, v___y_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v___y_39_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1(lean_object* v_e_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg(v_e_42_, v___y_44_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___boxed(lean_object* v_e_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1(v_e_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0(lean_object* v_appStx_57_, lean_object* v_x_58_){
_start:
{
if (lean_ptr_tag(v_x_58_) == 1)
{
lean_object* v_i_59_; lean_object* v_toElabInfo_60_; lean_object* v_stx_61_; uint8_t v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; uint8_t v___x_65_; 
v_i_59_ = lean_ctor_get(v_x_58_, 0);
v_toElabInfo_60_ = lean_ctor_get(v_i_59_, 0);
v_stx_61_ = lean_ctor_get(v_toElabInfo_60_, 1);
v___x_62_ = 0;
v___x_63_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_61_, v___x_62_);
v___x_64_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_appStx_57_, v___x_62_);
v___x_65_ = l_instBEqOption_beq___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__0(v___x_63_, v___x_64_);
lean_dec(v___x_64_);
lean_dec(v___x_63_);
return v___x_65_;
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0___boxed(lean_object* v_appStx_67_, lean_object* v_x_68_){
_start:
{
uint8_t v_res_69_; lean_object* v_r_70_; 
v_res_69_ = l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0(v_appStx_67_, v_x_68_);
lean_dec_ref(v_x_68_);
lean_dec(v_appStx_67_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1(lean_object* v_expr_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = lean_infer_type(v_expr_72_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
if (lean_ptr_tag(v___x_78_) == 0)
{
lean_object* v_a_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_101_; 
v_a_79_ = lean_ctor_get(v___x_78_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_101_ == 0)
{
v___x_81_ = v___x_78_;
v_isShared_82_ = v_isSharedCheck_101_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_a_79_);
lean_dec(v___x_78_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_101_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___y_83_; uint8_t v___y_84_; uint8_t v___x_85_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp_spec__1___redArg(v_a_79_, v___y_74_);
v___y_83_ = _res.v0;
v___y_84_ = _res.v1;
}
v___x_85_ = l_Lean_Expr_isForall(v___y_83_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; uint8_t v_tag_87_; 
lean_dec(v___y_83_);
lean_del_object(v___x_81_);
v___x_86_ = lean_box(0);
v_tag_87_ = 0;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
else
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___y_90_; uint8_t v___y_91_; 
v___x_88_ = lean_box(1);
v___x_89_ = ((lean_object*)(l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___closed__0));
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_delabCore___redArg(v___y_83_, v___x_88_, v___x_89_, v___y_73_, v___y_74_, v___y_75_, v___y_76_);
v___y_90_ = _res.v0;
v___y_91_ = _res.v1;
}
if (v___y_91_ == 0)
{
lean_object* v_fst_92_; lean_object* v___y_93_; uint8_t v___y_94_; 
v_fst_92_ = lean_ctor_get(v___y_90_, 0);
lean_inc(v_fst_92_);
lean_dec(v___y_90_);
{
struct lean_results_1 _res = l_Lean_PrettyPrinter_ppTerm(v_fst_92_, v___y_75_, v___y_76_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
lean_object* v___x_96_; 
if (v_isShared_82_ == 0)
{
lean_ctor_set_tag(v___x_81_, 1);
lean_ctor_set(v___x_81_, 0, v___y_93_);
v___x_96_ = v___x_81_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_98_; 
v_reuseFailAlloc_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_98_, 0, v___y_93_);
v___x_96_ = v_reuseFailAlloc_98_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
uint8_t v_tag_97_; 
v_tag_97_ = 0;
struct lean_results_1 _res = {v___x_96_, v_tag_97_};
return _res;
}
}
else
{
uint8_t v_tag_99_; 
lean_del_object(v___x_81_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_99_};
return _res;
}
}
else
{
uint8_t v_tag_100_; 
lean_del_object(v___x_81_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___y_90_, v_tag_100_};
return _res;
}
}
}
}
else
{
lean_object* v_a_102_; uint8_t v_tag_103_; 
v_a_102_ = lean_ctor_get(v___x_78_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___x_78_, 1);
v_tag_103_ = 1;
struct lean_results_1 _res = {v_a_102_, v_tag_103_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___boxed(lean_object* v_expr_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_){
_start:
{
lean_object* v_res_110_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1(v_expr_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v_res_110_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_110_, 0, _res.v0);
}
lean_dec(v___y_108_);
lean_dec_ref(v___y_107_);
lean_dec(v___y_106_);
lean_dec_ref(v___y_105_);
return v_res_110_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp(lean_object* v_tree_113_, lean_object* v_appStx_114_){
_start:
{
lean_object* v___f_119_; lean_object* v___x_120_; 
v___f_119_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__0___boxed), 2, 1);
lean_closure_set(v___f_119_, 0, v_appStx_114_);
v___x_120_ = l_Lean_Elab_InfoTree_smallestInfo_x3f(v___f_119_, v_tree_113_);
if (lean_obj_tag(v___x_120_) == 1)
{
lean_object* v_val_121_; lean_object* v_snd_122_; 
v_val_121_ = lean_ctor_get(v___x_120_, 0);
lean_inc(v_val_121_);
lean_dec_ref_known(v___x_120_, 1);
v_snd_122_ = lean_ctor_get(v_val_121_, 1);
if (lean_obj_tag(v_snd_122_) == 1)
{
lean_object* v_i_123_; lean_object* v_fst_124_; lean_object* v_lctx_125_; lean_object* v_expr_126_; lean_object* v___f_127_; lean_object* v___y_128_; uint8_t v___y_129_; 
v_i_123_ = lean_ctor_get(v_snd_122_, 0);
lean_inc_ref(v_i_123_);
v_fst_124_ = lean_ctor_get(v_val_121_, 0);
lean_inc(v_fst_124_);
lean_dec(v_val_121_);
v_lctx_125_ = lean_ctor_get(v_i_123_, 1);
lean_inc_ref(v_lctx_125_);
v_expr_126_ = lean_ctor_get(v_i_123_, 3);
lean_inc_ref(v_expr_126_);
lean_dec_ref(v_i_123_);
v___f_127_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___lam__1___boxed), 6, 1);
lean_closure_set(v___f_127_, 0, v_expr_126_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_fst_124_, v_lctx_125_, v___f_127_);
v___y_128_ = _res.v0;
v___y_129_ = _res.v1;
}
if (v___y_129_ == 0)
{
if (lean_obj_tag(v___y_128_) == 1)
{
lean_object* v_val_130_; lean_object* v___x_132_; uint8_t v_isShared_133_; uint8_t v_isSharedCheck_148_; 
v_val_130_ = lean_ctor_get(v___y_128_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___y_128_);
if (v_isSharedCheck_148_ == 0)
{
v___x_132_ = v___y_128_;
v_isShared_133_ = v_isSharedCheck_148_;
goto v_resetjp_131_;
}
else
{
lean_inc(v_val_130_);
lean_dec(v___y_128_);
v___x_132_ = lean_box(0);
v_isShared_133_ = v_isSharedCheck_148_;
goto v_resetjp_131_;
}
v_resetjp_131_:
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_145_; 
v___x_134_ = l_Std_Format_defWidth;
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = l_Std_Format_pretty(v_val_130_, v___x_134_, v___x_135_, v___x_135_);
v___x_137_ = lean_box(0);
v___x_138_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_138_, 0, v___x_136_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
lean_ctor_set(v___x_138_, 2, v___x_137_);
lean_ctor_set(v___x_138_, 3, v___x_137_);
v___x_139_ = lean_unsigned_to_nat(1u);
v___x_140_ = lean_mk_empty_array_with_capacity(v___x_139_);
v___x_141_ = lean_array_push(v___x_140_, v___x_138_);
v___x_142_ = ((lean_object*)(l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___closed__0));
v___x_143_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_143_, 0, v___x_141_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
lean_ctor_set(v___x_143_, 2, v___x_137_);
if (v_isShared_133_ == 0)
{
lean_ctor_set(v___x_132_, 0, v___x_143_);
v___x_145_ = v___x_132_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v___x_143_);
v___x_145_ = v_reuseFailAlloc_147_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
uint8_t v_tag_146_; 
v_tag_146_ = 0;
struct lean_results_1 _res = {v___x_145_, v_tag_146_};
return _res;
}
}
}
else
{
lean_object* v___x_149_; uint8_t v_tag_150_; 
lean_dec(v___y_128_);
v___x_149_ = lean_box(0);
v_tag_150_ = 0;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
}
else
{
uint8_t v_tag_151_; 
v_tag_151_ = 1;
struct lean_results_1 _res = {v___y_128_, v_tag_151_};
return _res;
}
}
else
{
lean_dec(v_val_121_);
goto v___jp_116_;
}
}
else
{
lean_dec(v___x_120_);
goto v___jp_116_;
}
v___jp_116_:
{
lean_object* v___x_117_; uint8_t v_tag_118_; 
v___x_117_ = lean_box(0);
v_tag_118_ = 0;
struct lean_results_1 _res = {v___x_117_, v_tag_118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp___boxed(lean_object* v_tree_152_, lean_object* v_appStx_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp(v_tree_152_, v_appStx_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorIdx___impl(uint8_t v_x_156_){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = lean_box(v_x_156_);
v___x_158_ = lean_obj_tag_nat(v___x_157_);
lean_dec(v___x_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorIdx___impl___boxed(lean_object* v_x_159_){
_start:
{
uint8_t v_x_4__boxed_160_; lean_object* v_res_161_; 
v_x_4__boxed_160_ = lean_unbox(v_x_159_);
v_res_161_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorIdx___impl(v_x_4__boxed_160_);
return v_res_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___redArg(lean_object* v_k_162_){
_start:
{
lean_inc(v_k_162_);
return v_k_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___redArg___boxed(lean_object* v_k_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___redArg(v_k_163_);
lean_dec(v_k_163_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim(lean_object* v_motive_165_, lean_object* v_ctorIdx_166_, uint8_t v_t_167_, lean_object* v_h_168_, lean_object* v_k_169_){
_start:
{
lean_inc(v_k_169_);
return v_k_169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim___boxed(lean_object* v_motive_170_, lean_object* v_ctorIdx_171_, lean_object* v_t_172_, lean_object* v_h_173_, lean_object* v_k_174_){
_start:
{
uint8_t v_t_boxed_175_; lean_object* v_res_176_; 
v_t_boxed_175_ = lean_unbox(v_t_172_);
v_res_176_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_ctorElim(v_motive_170_, v_ctorIdx_171_, v_t_boxed_175_, v_h_173_, v_k_174_);
lean_dec(v_k_174_);
lean_dec(v_ctorIdx_171_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___redArg(lean_object* v_pipeArg_177_){
_start:
{
lean_inc(v_pipeArg_177_);
return v_pipeArg_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___redArg___boxed(lean_object* v_pipeArg_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___redArg(v_pipeArg_178_);
lean_dec(v_pipeArg_178_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim(lean_object* v_motive_180_, uint8_t v_t_181_, lean_object* v_h_182_, lean_object* v_pipeArg_183_){
_start:
{
lean_inc(v_pipeArg_183_);
return v_pipeArg_183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim___boxed(lean_object* v_motive_184_, lean_object* v_t_185_, lean_object* v_h_186_, lean_object* v_pipeArg_187_){
_start:
{
uint8_t v_t_boxed_188_; lean_object* v_res_189_; 
v_t_boxed_188_ = lean_unbox(v_t_185_);
v_res_189_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_pipeArg_elim(v_motive_184_, v_t_boxed_188_, v_h_186_, v_pipeArg_187_);
lean_dec(v_pipeArg_187_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___redArg(lean_object* v_termArg_190_){
_start:
{
lean_inc(v_termArg_190_);
return v_termArg_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___redArg___boxed(lean_object* v_termArg_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___redArg(v_termArg_191_);
lean_dec(v_termArg_191_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim(lean_object* v_motive_193_, uint8_t v_t_194_, lean_object* v_h_195_, lean_object* v_termArg_196_){
_start:
{
lean_inc(v_termArg_196_);
return v_termArg_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim___boxed(lean_object* v_motive_197_, lean_object* v_t_198_, lean_object* v_h_199_, lean_object* v_termArg_200_){
_start:
{
uint8_t v_t_boxed_201_; lean_object* v_res_202_; 
v_t_boxed_201_ = lean_unbox(v_t_198_);
v_res_202_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_termArg_elim(v_motive_197_, v_t_boxed_201_, v_h_199_, v_termArg_200_);
lean_dec(v_termArg_200_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___redArg(lean_object* v_appArg_203_){
_start:
{
lean_inc(v_appArg_203_);
return v_appArg_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___redArg___boxed(lean_object* v_appArg_204_){
_start:
{
lean_object* v_res_205_; 
v_res_205_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___redArg(v_appArg_204_);
lean_dec(v_appArg_204_);
return v_res_205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim(lean_object* v_motive_206_, uint8_t v_t_207_, lean_object* v_h_208_, lean_object* v_appArg_209_){
_start:
{
lean_inc(v_appArg_209_);
return v_appArg_209_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim___boxed(lean_object* v_motive_210_, lean_object* v_t_211_, lean_object* v_h_212_, lean_object* v_appArg_213_){
_start:
{
uint8_t v_t_boxed_214_; lean_object* v_res_215_; 
v_t_boxed_214_ = lean_unbox(v_t_211_);
v_res_215_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_appArg_elim(v_motive_210_, v_t_boxed_214_, v_h_212_, v_appArg_213_);
lean_dec(v_appArg_213_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(uint8_t v_x_216_){
_start:
{
switch(v_x_216_)
{
case 0:
{
lean_object* v___x_217_; 
v___x_217_ = lean_unsigned_to_nat(0u);
return v___x_217_;
}
case 1:
{
lean_object* v___x_218_; 
v___x_218_ = lean_unsigned_to_nat(1u);
return v___x_218_;
}
case 2:
{
lean_object* v___x_219_; 
v___x_219_ = lean_unsigned_to_nat(2u);
return v___x_219_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio___boxed(lean_object* v_x_220_){
_start:
{
uint8_t v_x_34__boxed_221_; lean_object* v_res_222_; 
v_x_34__boxed_221_ = lean_unbox(v_x_220_);
v_res_222_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(v_x_34__boxed_221_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorIdx___impl(uint8_t v_x_223_){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_box(v_x_223_);
v___x_225_ = lean_obj_tag_nat(v___x_224_);
lean_dec(v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorIdx___impl___boxed(lean_object* v_x_226_){
_start:
{
uint8_t v_x_4__boxed_227_; lean_object* v_res_228_; 
v_x_4__boxed_227_ = lean_unbox(v_x_226_);
v_res_228_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorIdx___impl(v_x_4__boxed_227_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___redArg(lean_object* v_k_229_){
_start:
{
lean_inc(v_k_229_);
return v_k_229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___redArg___boxed(lean_object* v_k_230_){
_start:
{
lean_object* v_res_231_; 
v_res_231_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___redArg(v_k_230_);
lean_dec(v_k_230_);
return v_res_231_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim(lean_object* v_motive_232_, lean_object* v_ctorIdx_233_, uint8_t v_t_234_, lean_object* v_h_235_, lean_object* v_k_236_){
_start:
{
lean_inc(v_k_236_);
return v_k_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim___boxed(lean_object* v_motive_237_, lean_object* v_ctorIdx_238_, lean_object* v_t_239_, lean_object* v_h_240_, lean_object* v_k_241_){
_start:
{
uint8_t v_t_boxed_242_; lean_object* v_res_243_; 
v_t_boxed_242_ = lean_unbox(v_t_239_);
v_res_243_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_ctorElim(v_motive_237_, v_ctorIdx_238_, v_t_boxed_242_, v_h_240_, v_k_241_);
lean_dec(v_k_241_);
lean_dec(v_ctorIdx_238_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___redArg(lean_object* v_continue_244_){
_start:
{
lean_inc(v_continue_244_);
return v_continue_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___redArg___boxed(lean_object* v_continue_245_){
_start:
{
lean_object* v_res_246_; 
v_res_246_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___redArg(v_continue_245_);
lean_dec(v_continue_245_);
return v_res_246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim(lean_object* v_motive_247_, uint8_t v_t_248_, lean_object* v_h_249_, lean_object* v_continue_250_){
_start:
{
lean_inc(v_continue_250_);
return v_continue_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim___boxed(lean_object* v_motive_251_, lean_object* v_t_252_, lean_object* v_h_253_, lean_object* v_continue_254_){
_start:
{
uint8_t v_t_boxed_255_; lean_object* v_res_256_; 
v_t_boxed_255_ = lean_unbox(v_t_252_);
v_res_256_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_continue_elim(v_motive_251_, v_t_boxed_255_, v_h_253_, v_continue_254_);
lean_dec(v_continue_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___redArg(lean_object* v_stop_257_){
_start:
{
lean_inc(v_stop_257_);
return v_stop_257_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___redArg___boxed(lean_object* v_stop_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___redArg(v_stop_258_);
lean_dec(v_stop_258_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim(lean_object* v_motive_260_, uint8_t v_t_261_, lean_object* v_h_262_, lean_object* v_stop_263_){
_start:
{
lean_inc(v_stop_263_);
return v_stop_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim___boxed(lean_object* v_motive_264_, lean_object* v_t_265_, lean_object* v_h_266_, lean_object* v_stop_267_){
_start:
{
uint8_t v_t_boxed_268_; lean_object* v_res_269_; 
v_t_boxed_268_ = lean_unbox(v_t_265_);
v_res_269_ = l_Lean_Server_FileWorker_SignatureHelp_SearchControl_stop_elim(v_motive_264_, v_t_boxed_268_, v_h_266_, v_stop_267_);
lean_dec(v_stop_267_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg(lean_object* v_s_270_, lean_object* v___x_271_, lean_object* v___x_272_, lean_object* v_a_273_, lean_object* v_b_274_){
_start:
{
lean_object* v___x_275_; 
v___x_275_ = lean_box(0);
switch(lean_obj_tag(v_a_273_))
{
case 0:
{
lean_object* v_pos_276_; lean_object* v___x_277_; 
v_pos_276_ = lean_ctor_get(v_a_273_, 0);
lean_inc(v_pos_276_);
lean_dec_ref_known(v_a_273_, 1);
v___x_277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_277_, 0, v_pos_276_);
return v___x_277_;
}
case 1:
{
lean_object* v_pos_278_; lean_object* v___x_280_; uint8_t v_isShared_281_; uint8_t v_isSharedCheck_287_; 
v_pos_278_ = lean_ctor_get(v_a_273_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v_a_273_);
if (v_isSharedCheck_287_ == 0)
{
v___x_280_ = v_a_273_;
v_isShared_281_ = v_isSharedCheck_287_;
goto v_resetjp_279_;
}
else
{
lean_inc(v_pos_278_);
lean_dec(v_a_273_);
v___x_280_ = lean_box(0);
v_isShared_281_ = v_isSharedCheck_287_;
goto v_resetjp_279_;
}
v_resetjp_279_:
{
lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_282_ = lean_string_utf8_next_fast(v_s_270_, v_pos_278_);
lean_dec(v_pos_278_);
if (v_isShared_281_ == 0)
{
lean_ctor_set_tag(v___x_280_, 0);
lean_ctor_set(v___x_280_, 0, v___x_282_);
v___x_284_ = v___x_280_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_282_);
v___x_284_ = v_reuseFailAlloc_286_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
v_a_273_ = v___x_284_;
v_b_274_ = v___x_275_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_288_; lean_object* v_table_289_; lean_object* v_stackPos_290_; lean_object* v_needlePos_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_342_; 
v_needle_288_ = lean_ctor_get(v_a_273_, 0);
v_table_289_ = lean_ctor_get(v_a_273_, 1);
v_stackPos_290_ = lean_ctor_get(v_a_273_, 2);
v_needlePos_291_ = lean_ctor_get(v_a_273_, 3);
v_isSharedCheck_342_ = !lean_is_exclusive(v_a_273_);
if (v_isSharedCheck_342_ == 0)
{
v___x_293_ = v_a_273_;
v_isShared_294_ = v_isSharedCheck_342_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_needlePos_291_);
lean_inc(v_stackPos_290_);
lean_inc(v_table_289_);
lean_inc(v_needle_288_);
lean_dec(v_a_273_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_342_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v_str_295_; lean_object* v_startInclusive_296_; lean_object* v_endExclusive_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v_str_295_ = lean_ctor_get(v_needle_288_, 0);
v_startInclusive_296_ = lean_ctor_get(v_needle_288_, 1);
v_endExclusive_297_ = lean_ctor_get(v_needle_288_, 2);
v___x_298_ = lean_nat_sub(v_stackPos_290_, v_needlePos_291_);
v___x_299_ = lean_nat_sub(v_endExclusive_297_, v_startInclusive_296_);
v___x_300_ = lean_nat_add(v___x_298_, v___x_299_);
v___x_301_ = lean_nat_dec_le(v___x_300_, v___x_272_);
lean_dec(v___x_300_);
if (v___x_301_ == 0)
{
uint8_t v___x_302_; 
lean_dec(v___x_299_);
lean_del_object(v___x_293_);
lean_dec(v_needlePos_291_);
lean_dec(v_stackPos_290_);
lean_dec_ref(v_table_289_);
lean_dec_ref(v_needle_288_);
v___x_302_ = lean_nat_dec_lt(v___x_298_, v___x_272_);
lean_dec(v___x_298_);
if (v___x_302_ == 0)
{
lean_inc(v_b_274_);
return v_b_274_;
}
else
{
lean_object* v___x_303_; 
v___x_303_ = lean_box(3);
v_a_273_ = v___x_303_;
v_b_274_ = v___x_275_;
goto _start;
}
}
else
{
uint8_t v_stackByte_305_; lean_object* v___x_306_; uint8_t v_patByte_307_; uint8_t v___x_308_; 
lean_dec(v___x_298_);
lean_inc(v_stackPos_290_);
v_stackByte_305_ = lean_string_get_byte_fast(v_s_270_, v_stackPos_290_);
v___x_306_ = lean_nat_add(v_startInclusive_296_, v_needlePos_291_);
v_patByte_307_ = lean_string_get_byte_fast(v_str_295_, v___x_306_);
v___x_308_ = lean_uint8_dec_eq(v_stackByte_305_, v_patByte_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; uint8_t v_decide_310_; 
lean_dec(v___x_299_);
v___x_309_ = lean_unsigned_to_nat(0u);
v_decide_310_ = lean_nat_dec_eq(v_needlePos_291_, v___x_309_);
if (v_decide_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v_newNeedlePos_313_; uint8_t v___x_314_; 
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_nat_sub(v_needlePos_291_, v___x_311_);
lean_dec(v_needlePos_291_);
v_newNeedlePos_313_ = lean_array_fget_borrowed(v_table_289_, v___x_312_);
lean_dec(v___x_312_);
v___x_314_ = lean_nat_dec_eq(v_newNeedlePos_313_, v___x_309_);
if (v___x_314_ == 0)
{
lean_object* v___x_316_; 
lean_inc(v_newNeedlePos_313_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v_newNeedlePos_313_);
v___x_316_ = v___x_293_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v_needle_288_);
lean_ctor_set(v_reuseFailAlloc_318_, 1, v_table_289_);
lean_ctor_set(v_reuseFailAlloc_318_, 2, v_stackPos_290_);
lean_ctor_set(v_reuseFailAlloc_318_, 3, v_newNeedlePos_313_);
v___x_316_ = v_reuseFailAlloc_318_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
v_a_273_ = v___x_316_;
v_b_274_ = v___x_275_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_319_; lean_object* v___x_321_; 
v_nextStackPos_319_ = l_String_Slice_posGE___redArg(v___x_271_, v_stackPos_290_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v___x_309_);
lean_ctor_set(v___x_293_, 2, v_nextStackPos_319_);
v___x_321_ = v___x_293_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_needle_288_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_table_289_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v_nextStackPos_319_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v___x_309_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
v_a_273_ = v___x_321_;
v_b_274_ = v___x_275_;
goto _start;
}
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v_nextStackPos_326_; lean_object* v___x_328_; 
lean_dec(v_needlePos_291_);
v___x_324_ = lean_unsigned_to_nat(1u);
v___x_325_ = lean_nat_add(v_stackPos_290_, v___x_324_);
lean_dec(v_stackPos_290_);
v_nextStackPos_326_ = l_String_Slice_posGE___redArg(v___x_271_, v___x_325_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v___x_309_);
lean_ctor_set(v___x_293_, 2, v_nextStackPos_326_);
v___x_328_ = v___x_293_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_needle_288_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_table_289_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_nextStackPos_326_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v___x_309_);
v___x_328_ = v_reuseFailAlloc_330_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
v_a_273_ = v___x_328_;
v_b_274_ = v___x_275_;
goto _start;
}
}
}
else
{
lean_object* v___x_331_; lean_object* v_nextStackPos_332_; lean_object* v_nextNeedlePos_333_; uint8_t v_decide_334_; 
v___x_331_ = lean_unsigned_to_nat(1u);
v_nextStackPos_332_ = lean_nat_add(v_stackPos_290_, v___x_331_);
lean_dec(v_stackPos_290_);
v_nextNeedlePos_333_ = lean_nat_add(v_needlePos_291_, v___x_331_);
lean_dec(v_needlePos_291_);
v_decide_334_ = lean_nat_dec_eq(v_nextNeedlePos_333_, v___x_299_);
lean_dec(v___x_299_);
if (v_decide_334_ == 0)
{
lean_object* v___x_336_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v_nextNeedlePos_333_);
lean_ctor_set(v___x_293_, 2, v_nextStackPos_332_);
v___x_336_ = v___x_293_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v_needle_288_);
lean_ctor_set(v_reuseFailAlloc_338_, 1, v_table_289_);
lean_ctor_set(v_reuseFailAlloc_338_, 2, v_nextStackPos_332_);
lean_ctor_set(v_reuseFailAlloc_338_, 3, v_nextNeedlePos_333_);
v___x_336_ = v_reuseFailAlloc_338_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
v_a_273_ = v___x_336_;
goto _start;
}
}
else
{
lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
lean_del_object(v___x_293_);
lean_dec_ref(v_table_289_);
lean_dec_ref(v_needle_288_);
v___x_339_ = lean_nat_sub(v_nextStackPos_332_, v_nextNeedlePos_333_);
lean_dec(v_nextNeedlePos_333_);
lean_dec(v_nextStackPos_332_);
v___x_340_ = l_String_Slice_pos_x21(v___x_271_, v___x_339_);
lean_dec(v___x_339_);
v___x_341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
return v___x_341_;
}
}
}
}
}
case 3:
{
lean_inc(v_b_274_);
return v_b_274_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg___boxed(lean_object* v_s_343_, lean_object* v___x_344_, lean_object* v___x_345_, lean_object* v_a_346_, lean_object* v_b_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg(v_s_343_, v___x_344_, v___x_345_, v_a_346_, v_b_347_);
lean_dec(v_b_347_);
lean_dec(v___x_345_);
lean_dec_ref(v___x_344_);
lean_dec_ref(v_s_343_);
return v_res_348_;
}
}
static lean_object* _init_l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__1));
v___x_355_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_354_);
return v___x_355_;
}
}
static lean_object* _init_l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3(void){
_start:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_obj_once(&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2, &l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2_once, _init_l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__2);
v___x_358_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__1));
v___x_359_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___x_357_);
lean_ctor_set(v___x_359_, 2, v___x_356_);
lean_ctor_set(v___x_359_, 3, v___x_356_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f(lean_object* v_s_360_){
_start:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = lean_string_utf8_byte_size(v_s_360_);
lean_inc_ref(v_s_360_);
v___x_363_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_363_, 0, v_s_360_);
lean_ctor_set(v___x_363_, 1, v___x_361_);
lean_ctor_set(v___x_363_, 2, v___x_362_);
v___x_364_ = lean_obj_once(&l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3, &l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3_once, _init_l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f___closed__3);
v___x_365_ = lean_box(0);
v___x_366_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg(v_s_360_, v___x_363_, v___x_362_, v___x_364_, v___x_365_);
lean_dec_ref_known(v___x_363_, 3);
lean_dec_ref(v_s_360_);
if (!lean_is_scalar(v___x_366_))
{
lean_object* v_val_367_; lean_object* v___x_369_; uint8_t v_isShared_370_; uint8_t v_isSharedCheck_374_; 
v_val_367_ = lean_ctor_get(v___x_366_, 0);
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_366_);
if (v_isSharedCheck_374_ == 0)
{
v___x_369_ = v___x_366_;
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
else
{
lean_inc(v_val_367_);
lean_dec(v___x_366_);
v___x_369_ = lean_box(0);
v_isShared_370_ = v_isSharedCheck_374_;
goto v_resetjp_368_;
}
v_resetjp_368_:
{
lean_object* v___x_372_; 
if (v_isShared_370_ == 0)
{
v___x_372_ = v___x_369_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_val_367_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
else
{
return v___x_365_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0(lean_object* v_s_375_, lean_object* v___x_376_, lean_object* v___x_377_, lean_object* v_inst_378_, lean_object* v_R_379_, lean_object* v_a_380_, lean_object* v_b_381_, lean_object* v_c_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___redArg(v_s_375_, v___x_376_, v___x_377_, v_a_380_, v_b_381_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0___boxed(lean_object* v_s_384_, lean_object* v___x_385_, lean_object* v___x_386_, lean_object* v_inst_387_, lean_object* v_R_388_, lean_object* v_a_389_, lean_object* v_b_390_, lean_object* v_c_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f_spec__0(v_s_384_, v___x_385_, v___x_386_, v_inst_387_, v_R_388_, v_a_389_, v_b_390_, v_c_391_);
lean_dec(v_b_390_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_385_);
lean_dec_ref(v_s_384_);
return v_res_392_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment(lean_object* v_text_393_, lean_object* v_pos_394_){
_start:
{
lean_object* v___x_395_; lean_object* v_line_396_; lean_object* v_source_397_; lean_object* v_lineStartPos_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v_lineEndPos_401_; lean_object* v_line_402_; lean_object* v___x_403_; 
lean_inc_ref(v_text_393_);
v___x_395_ = l_Lean_FileMap_toPosition(v_text_393_, v_pos_394_);
v_line_396_ = lean_ctor_get(v___x_395_, 0);
lean_inc(v_line_396_);
lean_dec_ref(v___x_395_);
v_source_397_ = lean_ctor_get(v_text_393_, 0);
lean_inc_ref(v_source_397_);
v_lineStartPos_398_ = l_Lean_FileMap_lineStart(v_text_393_, v_line_396_);
v___x_399_ = lean_unsigned_to_nat(1u);
v___x_400_ = lean_nat_add(v_line_396_, v___x_399_);
lean_dec(v_line_396_);
v_lineEndPos_401_ = l_Lean_FileMap_lineStart(v_text_393_, v___x_400_);
lean_dec(v___x_400_);
lean_dec_ref(v_text_393_);
v_line_402_ = lean_string_utf8_extract(v_source_397_, v_lineStartPos_398_, v_lineEndPos_401_);
lean_dec(v_lineEndPos_401_);
lean_dec_ref(v_source_397_);
v___x_403_ = l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_lineCommentPosition_x3f(v_line_402_);
if (lean_obj_tag(v___x_403_) == 1)
{
lean_object* v_val_404_; lean_object* v___x_405_; uint8_t v___x_406_; 
v_val_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_val_404_);
lean_dec_ref_known(v___x_403_, 1);
v___x_405_ = lean_nat_add(v_lineStartPos_398_, v_val_404_);
lean_dec(v_val_404_);
lean_dec(v_lineStartPos_398_);
v___x_406_ = lean_nat_dec_le(v___x_405_, v_pos_394_);
lean_dec(v___x_405_);
return v___x_406_;
}
else
{
uint8_t v___x_407_; 
lean_dec(v___x_403_);
lean_dec(v_lineStartPos_398_);
v___x_407_ = 0;
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment___boxed(lean_object* v_text_408_, lean_object* v_pos_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment(v_text_408_, v_pos_409_);
lean_dec(v_pos_409_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind(lean_object* v_text_468_, lean_object* v_ctx_x3f_469_, lean_object* v_requestedPos_470_, lean_object* v_stx_471_, lean_object* v_parent_472_){
_start:
{
lean_object* v_kind_x3f_474_; uint8_t v___y_573_; uint8_t v___y_574_; uint8_t v___y_575_; uint8_t v___x_577_; lean_object* v___x_578_; 
v___x_577_ = 1;
v___x_578_ = l_Lean_Syntax_getTailPos_x3f(v_stx_471_, v___x_577_);
if (lean_obj_tag(v___x_578_) == 1)
{
lean_object* v_val_579_; uint8_t v___x_580_; uint8_t v___y_582_; uint8_t v___y_583_; uint8_t v___y_590_; 
v_val_579_ = lean_ctor_get(v___x_578_, 0);
lean_inc(v_val_579_);
lean_dec_ref_known(v___x_578_, 1);
v___x_580_ = lean_nat_dec_lt(v_requestedPos_470_, v_val_579_);
if (v___x_580_ == 0)
{
if (!lean_is_scalar(v_ctx_x3f_469_))
{
lean_object* v_val_593_; uint8_t v_triggerKind_594_; 
v_val_593_ = lean_ctor_get(v_ctx_x3f_469_, 0);
v_triggerKind_594_ = lean_ctor_get_uint8(v_val_593_, sizeof(void*)*2);
if (v_triggerKind_594_ == 0)
{
v___y_590_ = v___x_577_;
goto v___jp_589_;
}
else
{
v___y_590_ = v___x_580_;
goto v___jp_589_;
}
}
else
{
v___y_590_ = v___x_580_;
goto v___jp_589_;
}
}
else
{
lean_object* v___x_595_; 
lean_dec(v_val_579_);
lean_dec(v_parent_472_);
lean_dec(v_stx_471_);
lean_dec_ref(v_text_468_);
v___x_595_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__23));
return v___x_595_;
}
v___jp_581_:
{
lean_object* v___x_584_; lean_object* v_line_585_; lean_object* v___x_586_; lean_object* v_line_587_; uint8_t v___x_588_; 
lean_inc_ref(v_text_468_);
v___x_584_ = l_Lean_FileMap_toPosition(v_text_468_, v_requestedPos_470_);
v_line_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_line_585_);
lean_dec_ref(v___x_584_);
v___x_586_ = l_Lean_FileMap_toPosition(v_text_468_, v_val_579_);
lean_dec(v_val_579_);
v_line_587_ = lean_ctor_get(v___x_586_, 0);
lean_inc(v_line_587_);
lean_dec_ref(v___x_586_);
v___x_588_ = lean_nat_dec_eq(v_line_585_, v_line_587_);
lean_dec(v_line_587_);
lean_dec(v_line_585_);
if (v___x_588_ == 0)
{
v___y_573_ = v___y_582_;
v___y_574_ = v___y_583_;
v___y_575_ = v___x_577_;
goto v___jp_572_;
}
else
{
v___y_573_ = v___y_582_;
v___y_574_ = v___y_583_;
v___y_575_ = v___x_580_;
goto v___jp_572_;
}
}
v___jp_589_:
{
if (!lean_is_scalar(v_ctx_x3f_469_))
{
lean_object* v_val_591_; uint8_t v_isRetrigger_592_; 
v_val_591_ = lean_ctor_get(v_ctx_x3f_469_, 0);
v_isRetrigger_592_ = lean_ctor_get_uint8(v_val_591_, sizeof(void*)*2 + 1);
v___y_582_ = v___y_590_;
v___y_583_ = v_isRetrigger_592_;
goto v___jp_581_;
}
else
{
v___y_582_ = v___y_590_;
v___y_583_ = v___x_580_;
goto v___jp_581_;
}
}
}
else
{
lean_object* v___x_596_; 
lean_dec(v___x_578_);
lean_dec(v_parent_472_);
lean_dec(v_stx_471_);
lean_dec_ref(v_text_468_);
v___x_596_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__22));
return v___x_596_;
}
v___jp_473_:
{
uint8_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = 0;
v___x_476_ = lean_box(v___x_475_);
lean_inc(v_kind_x3f_474_);
v___x_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_477_, 0, v_kind_x3f_474_);
lean_ctor_set(v___x_477_, 1, v___x_476_);
return v___x_477_;
}
v___jp_478_:
{
if (lean_obj_tag(v_stx_471_) == 3)
{
lean_object* v___x_479_; uint8_t v___x_480_; 
lean_dec_ref_known(v_stx_471_, 4);
v___x_479_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4));
lean_inc(v_parent_472_);
v___x_480_ = l_Lean_Syntax_isOfKind(v_parent_472_, v___x_479_);
if (v___x_480_ == 0)
{
lean_object* v___x_481_; uint8_t v___x_482_; 
v___x_481_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6));
lean_inc(v_parent_472_);
v___x_482_ = l_Lean_Syntax_isOfKind(v_parent_472_, v___x_481_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8));
lean_inc(v_parent_472_);
v___x_484_ = l_Lean_Syntax_isOfKind(v_parent_472_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; 
lean_dec(v_parent_472_);
v___x_485_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_485_;
goto v___jp_473_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v___x_489_; 
v___x_486_ = lean_unsigned_to_nat(1u);
v___x_487_ = l_Lean_Syntax_getArg(v_parent_472_, v___x_486_);
lean_dec(v_parent_472_);
v___x_488_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_489_ = l_Lean_Syntax_isOfKind(v___x_487_, v___x_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; 
v___x_490_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_490_;
goto v___jp_473_;
}
else
{
lean_object* v___x_491_; 
v___x_491_ = lean_box(0);
v_kind_x3f_474_ = v___x_491_;
goto v___jp_473_;
}
}
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_492_ = lean_unsigned_to_nat(2u);
v___x_493_ = l_Lean_Syntax_getArg(v_parent_472_, v___x_492_);
lean_dec(v_parent_472_);
v___x_494_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_495_ = l_Lean_Syntax_isOfKind(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; 
v___x_496_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_496_;
goto v___jp_473_;
}
else
{
lean_object* v___x_497_; 
v___x_497_ = lean_box(0);
v_kind_x3f_474_ = v___x_497_;
goto v___jp_473_;
}
}
}
else
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_498_ = lean_unsigned_to_nat(2u);
v___x_499_ = l_Lean_Syntax_getArg(v_parent_472_, v___x_498_);
v___x_500_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_501_ = l_Lean_Syntax_isOfKind(v___x_499_, v___x_500_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; 
lean_dec(v_parent_472_);
v___x_502_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_502_;
goto v___jp_473_;
}
else
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v___x_503_ = lean_unsigned_to_nat(0u);
v___x_504_ = lean_unsigned_to_nat(3u);
v___x_505_ = l_Lean_Syntax_getArg(v_parent_472_, v___x_504_);
lean_dec(v_parent_472_);
v___x_506_ = l_Lean_Syntax_matchesNull(v___x_505_, v___x_503_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; 
v___x_507_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_507_;
goto v___jp_473_;
}
else
{
lean_object* v___x_508_; 
v___x_508_ = lean_box(0);
v_kind_x3f_474_ = v___x_508_;
goto v___jp_473_;
}
}
}
}
else
{
lean_dec(v_parent_472_);
if (lean_obj_tag(v_stx_471_) == 1)
{
lean_object* v_kind_509_; lean_object* v_args_510_; lean_object* v___x_511_; uint8_t v___x_512_; 
v_kind_509_ = lean_ctor_get(v_stx_471_, 1);
v_args_510_ = lean_ctor_get(v_stx_471_, 2);
lean_inc_ref(v_args_510_);
v___x_511_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__13));
v___x_512_ = lean_name_eq(v_kind_509_, v___x_511_);
if (v___x_512_ == 0)
{
lean_object* v___x_513_; uint8_t v___x_514_; 
v___x_513_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__15));
v___x_514_ = lean_name_eq(v_kind_509_, v___x_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_515_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__17));
lean_inc_ref(v_stx_471_);
v___x_516_ = l_Lean_Syntax_isOfKind(v_stx_471_, v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_517_; uint8_t v___x_518_; 
v___x_517_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__19));
lean_inc_ref(v_stx_471_);
v___x_518_ = l_Lean_Syntax_isOfKind(v_stx_471_, v___x_517_);
if (v___x_518_ == 0)
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__4));
lean_inc_ref(v_stx_471_);
v___x_520_ = l_Lean_Syntax_isOfKind(v_stx_471_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__8));
lean_inc_ref(v_stx_471_);
v___x_522_ = l_Lean_Syntax_isOfKind(v_stx_471_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; uint8_t v___x_524_; 
v___x_523_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__6));
lean_inc_ref(v_stx_471_);
v___x_524_ = l_Lean_Syntax_isOfKind(v_stx_471_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; uint8_t v___x_527_; 
lean_dec_ref_known(v_stx_471_, 3);
v___x_525_ = lean_array_get_size(v_args_510_);
lean_dec_ref(v_args_510_);
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_nat_dec_le(v___x_525_, v___x_526_);
if (v___x_527_ == 0)
{
lean_object* v___x_528_; 
v___x_528_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_528_;
goto v___jp_473_;
}
else
{
lean_object* v___x_529_; 
v___x_529_ = lean_box(0);
v_kind_x3f_474_ = v___x_529_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v___x_530_ = lean_unsigned_to_nat(2u);
v___x_531_ = l_Lean_Syntax_getArg(v_stx_471_, v___x_530_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_532_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_533_ = l_Lean_Syntax_isOfKind(v___x_531_, v___x_532_);
if (v___x_533_ == 0)
{
lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_534_ = lean_unsigned_to_nat(1u);
v___x_535_ = lean_array_get_size(v_args_510_);
lean_dec_ref(v_args_510_);
v___x_536_ = lean_nat_dec_le(v___x_535_, v___x_534_);
if (v___x_536_ == 0)
{
lean_object* v___x_537_; 
v___x_537_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_537_;
goto v___jp_473_;
}
else
{
lean_object* v___x_538_; 
v___x_538_ = lean_box(0);
v_kind_x3f_474_ = v___x_538_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_539_; 
lean_dec_ref(v_args_510_);
v___x_539_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_539_;
goto v___jp_473_;
}
}
}
else
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = l_Lean_Syntax_getArg(v_stx_471_, v___x_540_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_542_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_543_ = l_Lean_Syntax_isOfKind(v___x_541_, v___x_542_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; uint8_t v___x_545_; 
v___x_544_ = lean_array_get_size(v_args_510_);
lean_dec_ref(v_args_510_);
v___x_545_ = lean_nat_dec_le(v___x_544_, v___x_540_);
if (v___x_545_ == 0)
{
lean_object* v___x_546_; 
v___x_546_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_546_;
goto v___jp_473_;
}
else
{
lean_object* v___x_547_; 
v___x_547_ = lean_box(0);
v_kind_x3f_474_ = v___x_547_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_548_; 
lean_dec_ref(v_args_510_);
v___x_548_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_548_;
goto v___jp_473_;
}
}
}
else
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_550_ = lean_unsigned_to_nat(2u);
v___x_551_ = l_Lean_Syntax_getArg(v_stx_471_, v___x_550_);
v___x_552_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__11));
v___x_553_ = l_Lean_Syntax_isOfKind(v___x_551_, v___x_552_);
if (v___x_553_ == 0)
{
lean_object* v___x_554_; uint8_t v___x_555_; 
lean_dec_ref_known(v_stx_471_, 3);
v___x_554_ = lean_array_get_size(v_args_510_);
lean_dec_ref(v_args_510_);
v___x_555_ = lean_nat_dec_le(v___x_554_, v___x_549_);
if (v___x_555_ == 0)
{
lean_object* v___x_556_; 
v___x_556_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_556_;
goto v___jp_473_;
}
else
{
lean_object* v___x_557_; 
v___x_557_ = lean_box(0);
v_kind_x3f_474_ = v___x_557_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v___x_558_ = lean_unsigned_to_nat(0u);
v___x_559_ = lean_unsigned_to_nat(3u);
v___x_560_ = l_Lean_Syntax_getArg(v_stx_471_, v___x_559_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_561_ = l_Lean_Syntax_matchesNull(v___x_560_, v___x_558_);
if (v___x_561_ == 0)
{
lean_object* v___x_562_; uint8_t v___x_563_; 
v___x_562_ = lean_array_get_size(v_args_510_);
lean_dec_ref(v_args_510_);
v___x_563_ = lean_nat_dec_le(v___x_562_, v___x_549_);
if (v___x_563_ == 0)
{
lean_object* v___x_564_; 
v___x_564_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__9));
v_kind_x3f_474_ = v___x_564_;
goto v___jp_473_;
}
else
{
lean_object* v___x_565_; 
v___x_565_ = lean_box(0);
v_kind_x3f_474_ = v___x_565_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_566_; 
lean_dec_ref(v_args_510_);
v___x_566_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20));
v_kind_x3f_474_ = v___x_566_;
goto v___jp_473_;
}
}
}
}
else
{
lean_object* v___x_567_; 
lean_dec_ref(v_args_510_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_567_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20));
v_kind_x3f_474_ = v___x_567_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_568_; 
lean_dec_ref(v_args_510_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_568_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__20));
v_kind_x3f_474_ = v___x_568_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_569_; 
lean_dec_ref(v_args_510_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_569_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__21));
v_kind_x3f_474_ = v___x_569_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_570_; 
lean_dec_ref(v_args_510_);
lean_dec_ref_known(v_stx_471_, 3);
v___x_570_ = lean_box(0);
v_kind_x3f_474_ = v___x_570_;
goto v___jp_473_;
}
}
else
{
lean_object* v___x_571_; 
lean_dec(v_stx_471_);
v___x_571_ = lean_box(0);
v_kind_x3f_474_ = v___x_571_;
goto v___jp_473_;
}
}
}
v___jp_572_:
{
if (v___y_573_ == 0)
{
if (v___y_574_ == 0)
{
if (v___y_575_ == 0)
{
goto v___jp_478_;
}
else
{
lean_object* v___x_576_; 
lean_dec(v_parent_472_);
lean_dec(v_stx_471_);
v___x_576_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___closed__22));
return v___x_576_;
}
}
else
{
goto v___jp_478_;
}
}
else
{
goto v___jp_478_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind___boxed(lean_object* v_text_597_, lean_object* v_ctx_x3f_598_, lean_object* v_requestedPos_599_, lean_object* v_stx_600_, lean_object* v_parent_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind(v_text_597_, v_ctx_x3f_598_, v_requestedPos_599_, v_stx_600_, v_parent_601_);
lean_dec(v_requestedPos_599_);
lean_dec(v_ctx_x3f_598_);
return v_res_602_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0(uint8_t v___x_603_, lean_object* v_stx_604_){
_start:
{
uint8_t v___x_605_; 
v___x_605_ = l_Lean_Syntax_hasArgs(v_stx_604_);
if (v___x_605_ == 0)
{
uint8_t v___x_606_; 
v___x_606_ = 1;
return v___x_606_;
}
else
{
return v___x_603_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0___boxed(lean_object* v___x_607_, lean_object* v_stx_608_){
_start:
{
uint8_t v___x_2113__boxed_609_; uint8_t v_res_610_; lean_object* v_r_611_; 
v___x_2113__boxed_609_ = lean_unbox(v___x_607_);
v_res_610_ = l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0(v___x_2113__boxed_609_, v_stx_608_);
lean_dec(v_stx_608_);
v_r_611_ = lean_box(v_res_610_);
return v_r_611_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1(uint8_t v___x_612_, lean_object* v_requestedPos_613_, uint8_t v___x_614_, lean_object* v_stx_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Lean_Syntax_getRangeWithTrailing_x3f(v_stx_615_, v___x_612_);
if (lean_obj_tag(v___x_616_) == 1)
{
lean_object* v_val_617_; uint8_t v___x_618_; 
v_val_617_ = lean_ctor_get(v___x_616_, 0);
lean_inc(v_val_617_);
lean_dec_ref_known(v___x_616_, 1);
v___x_618_ = l_Lean_Syntax_Range_contains(v_val_617_, v_requestedPos_613_, v___x_612_);
lean_dec(v_val_617_);
return v___x_618_;
}
else
{
lean_dec(v___x_616_);
return v___x_614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1___boxed(lean_object* v___x_619_, lean_object* v_requestedPos_620_, lean_object* v___x_621_, lean_object* v_stx_622_){
_start:
{
uint8_t v___x_2120__boxed_623_; uint8_t v___x_2121__boxed_624_; uint8_t v_res_625_; lean_object* v_r_626_; 
v___x_2120__boxed_623_ = lean_unbox(v___x_619_);
v___x_2121__boxed_624_ = lean_unbox(v___x_621_);
v_res_625_ = l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1(v___x_2120__boxed_623_, v_requestedPos_620_, v___x_2121__boxed_624_, v_stx_622_);
lean_dec(v_stx_622_);
lean_dec(v_requestedPos_620_);
v_r_626_ = lean_box(v_res_625_);
return v_r_626_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2(lean_object* v_c1_627_, lean_object* v_c2_628_){
_start:
{
uint8_t v_kind_629_; uint8_t v_kind_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; 
v_kind_629_ = lean_ctor_get_uint8(v_c2_628_, sizeof(void*)*1);
v_kind_630_ = lean_ctor_get_uint8(v_c1_627_, sizeof(void*)*1);
v___x_631_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(v_kind_629_);
v___x_632_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(v_kind_630_);
v___x_633_ = lean_nat_dec_le(v___x_631_, v___x_632_);
lean_dec(v___x_632_);
lean_dec(v___x_631_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2___boxed(lean_object* v_c1_634_, lean_object* v_c2_635_){
_start:
{
uint8_t v_res_636_; lean_object* v_r_637_; 
v_res_636_ = l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__2(v_c1_634_, v_c2_635_);
lean_dec_ref(v_c2_635_);
lean_dec_ref(v_c1_634_);
v_r_637_ = lean_box(v_res_636_);
return v_r_637_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2(size_t v_sz_638_, size_t v_i_639_, lean_object* v_bs_640_){
_start:
{
uint8_t v___x_641_; 
v___x_641_ = lean_usize_dec_lt(v_i_639_, v_sz_638_);
if (v___x_641_ == 0)
{
return v_bs_640_;
}
else
{
lean_object* v_v_642_; lean_object* v_fst_643_; lean_object* v___x_644_; lean_object* v_bs_x27_645_; size_t v___x_646_; size_t v___x_647_; lean_object* v___x_648_; 
v_v_642_ = lean_array_uget_borrowed(v_bs_640_, v_i_639_);
v_fst_643_ = lean_ctor_get(v_v_642_, 0);
lean_inc(v_fst_643_);
v___x_644_ = lean_unsigned_to_nat(0u);
v_bs_x27_645_ = lean_array_uset(v_bs_640_, v_i_639_, v___x_644_);
v___x_646_ = ((size_t)1ULL);
v___x_647_ = lean_usize_add(v_i_639_, v___x_646_);
v___x_648_ = lean_array_uset(v_bs_x27_645_, v_i_639_, v_fst_643_);
v_i_639_ = v___x_647_;
v_bs_640_ = v___x_648_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2___boxed(lean_object* v_sz_650_, lean_object* v_i_651_, lean_object* v_bs_652_){
_start:
{
size_t v_sz_boxed_653_; size_t v_i_boxed_654_; lean_object* v_res_655_; 
v_sz_boxed_653_ = lean_unbox_usize(v_sz_650_);
lean_dec(v_sz_650_);
v_i_boxed_654_ = lean_unbox_usize(v_i_651_);
lean_dec(v_i_651_);
v_res_655_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2(v_sz_boxed_653_, v_i_boxed_654_, v_bs_652_);
return v_res_655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0(lean_object* v_tree_664_, uint8_t v___y_665_, lean_object* v_as_666_, size_t v_sz_667_, size_t v_i_668_, lean_object* v_b_669_){
_start:
{
uint8_t v___x_671_; 
v___x_671_ = lean_usize_dec_lt(v_i_668_, v_sz_667_);
if (v___x_671_ == 0)
{
uint8_t v_tag_672_; 
lean_dec_ref(v_tree_664_);
v_tag_672_ = 0;
struct lean_results_1 _res = {v_b_669_, v_tag_672_};
return _res;
}
else
{
lean_object* v_a_673_; uint8_t v_kind_674_; lean_object* v_appStx_675_; lean_object* v___x_676_; lean_object* v___x_677_; 
lean_dec_ref(v_b_669_);
v_a_673_ = lean_array_uget_borrowed(v_as_666_, v_i_668_);
v_kind_674_ = lean_ctor_get_uint8(v_a_673_, sizeof(void*)*1);
v_appStx_675_ = lean_ctor_get(v_a_673_, 0);
v___x_676_ = lean_box(0);
v___x_677_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__0));
if (v_kind_674_ == 1)
{
if (v___y_665_ == 0)
{
goto v___jp_678_;
}
else
{
lean_object* v___x_689_; uint8_t v_tag_690_; 
lean_dec_ref(v_tree_664_);
v___x_689_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__2));
v_tag_690_ = 0;
struct lean_results_1 _res = {v___x_689_, v_tag_690_};
return _res;
}
}
else
{
goto v___jp_678_;
}
v___jp_678_:
{
lean_object* v___y_679_; uint8_t v___y_680_; 
lean_inc(v_appStx_675_);
lean_inc_ref(v_tree_664_);
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_SignatureHelp_determineSignatureHelp(v_tree_664_, v_appStx_675_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
if (lean_obj_tag(v___y_679_) == 1)
{
lean_object* v___x_681_; lean_object* v___x_682_; uint8_t v_tag_683_; 
lean_dec_ref(v_tree_664_);
v___x_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_681_, 0, v___y_679_);
v___x_682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_681_);
lean_ctor_set(v___x_682_, 1, v___x_676_);
v_tag_683_ = 0;
struct lean_results_1 _res = {v___x_682_, v_tag_683_};
return _res;
}
else
{
size_t v___x_684_; size_t v___x_685_; 
lean_dec(v___y_679_);
v___x_684_ = ((size_t)1ULL);
v___x_685_ = lean_usize_add(v_i_668_, v___x_684_);
v_i_668_ = v___x_685_;
v_b_669_ = v___x_677_;
goto _start;
}
}
else
{
uint8_t v_tag_688_; 
lean_dec_ref(v_tree_664_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_679_, v_tag_688_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___boxed(lean_object* v_tree_691_, lean_object* v___y_692_, lean_object* v_as_693_, lean_object* v_sz_694_, lean_object* v_i_695_, lean_object* v_b_696_, lean_object* v___y_697_){
_start:
{
uint8_t v___y_2174__boxed_698_; size_t v_sz_boxed_699_; size_t v_i_boxed_700_; lean_object* v_res_701_; 
v___y_2174__boxed_698_ = lean_unbox(v___y_692_);
v_sz_boxed_699_ = lean_unbox_usize(v_sz_694_);
lean_dec(v_sz_694_);
v_i_boxed_700_ = lean_unbox_usize(v_i_695_);
lean_dec(v_i_695_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0(v_tree_691_, v___y_2174__boxed_698_, v_as_693_, v_sz_boxed_699_, v_i_boxed_700_, v_b_696_);
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
lean_dec_ref(v_as_693_);
return v_res_701_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0(void){
_start:
{
uint8_t v___x_702_; lean_object* v___x_703_; 
v___x_702_ = 1;
v___x_703_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(v___x_702_);
return v___x_703_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1(lean_object* v_as_704_, size_t v_i_705_, size_t v_stop_706_){
_start:
{
uint8_t v___x_707_; 
v___x_707_ = lean_usize_dec_eq(v_i_705_, v_stop_706_);
if (v___x_707_ == 0)
{
lean_object* v___x_708_; uint8_t v_kind_709_; lean_object* v___x_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v___x_708_ = lean_array_uget_borrowed(v_as_704_, v_i_705_);
v_kind_709_ = lean_ctor_get_uint8(v___x_708_, sizeof(void*)*1);
v___x_710_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___closed__0);
v___x_711_ = l_Lean_Server_FileWorker_SignatureHelp_CandidateKind_prio(v_kind_709_);
v___x_712_ = lean_nat_dec_lt(v___x_710_, v___x_711_);
lean_dec(v___x_711_);
if (v___x_712_ == 0)
{
size_t v___x_713_; size_t v___x_714_; 
v___x_713_ = ((size_t)1ULL);
v___x_714_ = lean_usize_add(v_i_705_, v___x_713_);
v_i_705_ = v___x_714_;
goto _start;
}
else
{
return v___x_712_;
}
}
else
{
uint8_t v___x_716_; 
v___x_716_ = 0;
return v___x_716_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1___boxed(lean_object* v_as_717_, lean_object* v_i_718_, lean_object* v_stop_719_){
_start:
{
size_t v_i_boxed_720_; size_t v_stop_boxed_721_; uint8_t v_res_722_; lean_object* v_r_723_; 
v_i_boxed_720_ = lean_unbox_usize(v_i_718_);
lean_dec(v_i_718_);
v_stop_boxed_721_ = lean_unbox_usize(v_stop_719_);
lean_dec(v_stop_719_);
v_res_722_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1(v_as_717_, v_i_boxed_720_, v_stop_boxed_721_);
lean_dec_ref(v_as_717_);
v_r_723_ = lean_box(v_res_722_);
return v_r_723_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0(uint8_t v_snd_724_, lean_object* v_____r_725_, lean_object* v_candidates_726_){
_start:
{
if (v_snd_724_ == 1)
{
lean_object* v___x_728_; uint8_t v_tag_729_; 
v___x_728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_728_, 0, v_candidates_726_);
v_tag_729_ = 0;
struct lean_results_1 _res = {v___x_728_, v_tag_729_};
return _res;
}
else
{
lean_object* v___x_730_; uint8_t v_tag_731_; 
v___x_730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_730_, 0, v_candidates_726_);
v_tag_731_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_731_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0___boxed(lean_object* v_snd_732_, lean_object* v_____r_733_, lean_object* v_candidates_734_, lean_object* v___y_735_){
_start:
{
uint8_t v_snd_2249__boxed_736_; lean_object* v_res_737_; 
v_snd_2249__boxed_736_ = lean_unbox(v_snd_732_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0(v_snd_2249__boxed_736_, v_____r_733_, v_candidates_734_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg(lean_object* v_upperBound_738_, lean_object* v_stack_739_, lean_object* v_text_740_, lean_object* v_ctx_x3f_741_, lean_object* v_requestedPos_742_, lean_object* v_a_743_, lean_object* v_b_744_){
_start:
{
lean_object* v___y_747_; uint8_t v___x_758_; 
v___x_758_ = lean_nat_dec_lt(v_a_743_, v_upperBound_738_);
if (v___x_758_ == 0)
{
uint8_t v_tag_759_; 
lean_dec(v_a_743_);
lean_dec_ref(v_text_740_);
v_tag_759_ = 0;
struct lean_results_1 _res = {v_b_744_, v_tag_759_};
return _res;
}
else
{
lean_object* v___x_760_; lean_object* v___y_762_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_760_ = lean_array_fget_borrowed(v_stack_739_, v_a_743_);
v___x_777_ = lean_unsigned_to_nat(1u);
v___x_778_ = lean_nat_add(v_a_743_, v___x_777_);
v___x_779_ = lean_array_get_size(v_stack_739_);
v___x_780_ = lean_nat_dec_lt(v___x_778_, v___x_779_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; 
lean_dec(v___x_778_);
v___x_781_ = lean_box(0);
v___y_762_ = v___x_781_;
goto v___jp_761_;
}
else
{
lean_object* v___x_782_; 
v___x_782_ = lean_array_fget_borrowed(v_stack_739_, v___x_778_);
lean_dec(v___x_778_);
lean_inc(v___x_782_);
v___y_762_ = v___x_782_;
goto v___jp_761_;
}
v___jp_761_:
{
lean_object* v___x_763_; lean_object* v_fst_764_; 
lean_inc(v___x_760_);
lean_inc_ref(v_text_740_);
v___x_763_ = l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_determineCandidateKind(v_text_740_, v_ctx_x3f_741_, v_requestedPos_742_, v___x_760_, v___y_762_);
v_fst_764_ = lean_ctor_get(v___x_763_, 0);
if (lean_obj_tag(v_fst_764_) == 1)
{
lean_object* v_snd_765_; lean_object* v_val_766_; lean_object* v___x_767_; uint8_t v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; uint8_t v___x_771_; lean_object* v___x_772_; 
lean_inc_ref(v_fst_764_);
v_snd_765_ = lean_ctor_get(v___x_763_, 1);
lean_inc(v_snd_765_);
lean_dec_ref(v___x_763_);
v_val_766_ = lean_ctor_get(v_fst_764_, 0);
lean_inc(v_val_766_);
lean_dec_ref_known(v_fst_764_, 1);
lean_inc(v___x_760_);
v___x_767_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_767_, 0, v___x_760_);
v___x_768_ = lean_unbox(v_val_766_);
lean_dec(v_val_766_);
lean_ctor_set_uint8(v___x_767_, sizeof(void*)*1, v___x_768_);
v___x_769_ = lean_array_push(v_b_744_, v___x_767_);
v___x_770_ = lean_box(0);
v___x_771_ = lean_unbox(v_snd_765_);
lean_dec(v_snd_765_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0(v___x_771_, v___x_770_, v___x_769_);
v___x_772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_772_, 0, _res.v0);
}
v___y_747_ = v___x_772_;
goto v___jp_746_;
}
else
{
lean_object* v_snd_773_; lean_object* v___x_774_; uint8_t v___x_775_; lean_object* v___x_776_; 
v_snd_773_ = lean_ctor_get(v___x_763_, 1);
lean_inc(v_snd_773_);
lean_dec_ref(v___x_763_);
v___x_774_ = lean_box(0);
v___x_775_ = lean_unbox(v_snd_773_);
lean_dec(v_snd_773_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___lam__0(v___x_775_, v___x_774_, v_b_744_);
v___x_776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_776_, 0, _res.v0);
}
v___y_747_ = v___x_776_;
goto v___jp_746_;
}
}
}
v___jp_746_:
{
if (lean_ptr_tag(v___y_747_) == 0)
{
lean_object* v_a_748_; 
v_a_748_ = lean_ctor_get(v___y_747_, 0);
lean_inc(v_a_748_);
lean_dec_ref_known(v___y_747_, 1);
if (lean_obj_tag(v_a_748_) == 0)
{
lean_object* v_a_749_; uint8_t v_tag_750_; 
lean_dec(v_a_743_);
lean_dec_ref(v_text_740_);
v_a_749_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_749_);
lean_dec_ref_known(v_a_748_, 1);
v_tag_750_ = 0;
struct lean_results_1 _res = {v_a_749_, v_tag_750_};
return _res;
}
else
{
lean_object* v_a_751_; lean_object* v___x_752_; lean_object* v___x_753_; 
v_a_751_ = lean_ctor_get(v_a_748_, 0);
lean_inc(v_a_751_);
lean_dec_ref_known(v_a_748_, 1);
v___x_752_ = lean_unsigned_to_nat(1u);
v___x_753_ = lean_nat_add(v_a_743_, v___x_752_);
lean_dec(v_a_743_);
v_a_743_ = v___x_753_;
v_b_744_ = v_a_751_;
goto _start;
}
}
else
{
lean_object* v_a_756_; uint8_t v_tag_757_; 
lean_dec(v_a_743_);
lean_dec_ref(v_text_740_);
v_a_756_ = lean_ctor_get(v___y_747_, 0);
lean_inc(v_a_756_);
lean_dec_ref_known(v___y_747_, 1);
v_tag_757_ = 1;
struct lean_results_1 _res = {v_a_756_, v_tag_757_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg___boxed(lean_object* v_upperBound_783_, lean_object* v_stack_784_, lean_object* v_text_785_, lean_object* v_ctx_x3f_786_, lean_object* v_requestedPos_787_, lean_object* v_a_788_, lean_object* v_b_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_res_791_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg(v_upperBound_783_, v_stack_784_, v_text_785_, v_ctx_x3f_786_, v_requestedPos_787_, v_a_788_, v_b_789_);
v_res_791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_791_, 0, _res.v0);
}
lean_dec(v_requestedPos_787_);
lean_dec(v_ctx_x3f_786_);
lean_dec_ref(v_stack_784_);
lean_dec(v_upperBound_783_);
return v_res_791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f(lean_object* v_text_795_, lean_object* v_ctx_x3f_796_, lean_object* v_cmdStx_797_, lean_object* v_tree_798_, lean_object* v_requestedPos_799_){
_start:
{
uint8_t v___x_801_; 
lean_inc_ref(v_text_795_);
v___x_801_ = l___private_Lean_Server_FileWorker_SignatureHelp_0__Lean_Server_FileWorker_SignatureHelp_isPositionInLineComment(v_text_795_, v_requestedPos_799_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___f_803_; uint8_t v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___f_807_; lean_object* v_stack_x3f_808_; 
v___x_802_ = lean_box(v___x_801_);
v___f_803_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__0___boxed), 2, 1);
lean_closure_set(v___f_803_, 0, v___x_802_);
v___x_804_ = 1;
v___x_805_ = lean_box(v___x_804_);
v___x_806_ = lean_box(v___x_801_);
lean_inc(v_requestedPos_799_);
v___f_807_ = lean_alloc_closure((void*)(l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___lam__1___boxed), 4, 3);
lean_closure_set(v___f_807_, 0, v___x_805_);
lean_closure_set(v___f_807_, 1, v_requestedPos_799_);
lean_closure_set(v___f_807_, 2, v___x_806_);
v_stack_x3f_808_ = l_Lean_Syntax_findStack_x3f(v_cmdStx_797_, v___f_807_, v___f_803_);
if (lean_obj_tag(v_stack_x3f_808_) == 1)
{
lean_object* v_val_809_; lean_object* v___f_810_; lean_object* v___x_811_; size_t v_sz_812_; size_t v___x_813_; lean_object* v_stack_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v_candidates_817_; lean_object* v___y_818_; uint8_t v___y_819_; 
v_val_809_ = lean_ctor_get(v_stack_x3f_808_, 0);
lean_inc(v_val_809_);
lean_dec_ref_known(v_stack_x3f_808_, 1);
v___f_810_ = ((lean_object*)(l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__0));
v___x_811_ = lean_array_mk(v_val_809_);
v_sz_812_ = lean_array_size(v___x_811_);
v___x_813_ = ((size_t)0ULL);
v_stack_814_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__2(v_sz_812_, v___x_813_, v___x_811_);
v___x_815_ = lean_array_get_size(v_stack_814_);
v___x_816_ = lean_unsigned_to_nat(0u);
v_candidates_817_ = ((lean_object*)(l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___closed__1));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg(v___x_815_, v_stack_814_, v_text_795_, v_ctx_x3f_796_, v_requestedPos_799_, v___x_816_, v_candidates_817_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
lean_dec(v_requestedPos_799_);
lean_dec_ref(v_stack_814_);
if (v___y_819_ == 0)
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; uint8_t v___y_824_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_820_ = lean_array_to_list(v___y_818_);
v___x_821_ = l_List_MergeSort_Internal_mergeSortTR_u2082___redArg(v___x_820_, v___f_810_);
v___x_822_ = lean_array_mk(v___x_821_);
v___x_835_ = lean_array_get_size(v___x_822_);
v___x_836_ = lean_nat_dec_lt(v___x_816_, v___x_835_);
if (v___x_836_ == 0)
{
v___y_824_ = v___x_836_;
goto v___jp_823_;
}
else
{
if (v___x_836_ == 0)
{
v___y_824_ = v___x_836_;
goto v___jp_823_;
}
else
{
size_t v___x_837_; uint8_t v___x_838_; 
v___x_837_ = lean_usize_of_nat(v___x_835_);
v___x_838_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__1(v___x_822_, v___x_813_, v___x_837_);
v___y_824_ = v___x_838_;
goto v___jp_823_;
}
}
v___jp_823_:
{
lean_object* v___x_825_; lean_object* v___x_826_; size_t v_sz_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v___x_825_ = lean_box(0);
v___x_826_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0___closed__0));
v_sz_827_ = lean_array_size(v___x_822_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__0(v_tree_798_, v___y_824_, v___x_822_, v_sz_827_, v___x_813_, v___x_826_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
lean_dec_ref(v___x_822_);
if (v___y_829_ == 0)
{
lean_object* v_fst_830_; 
v_fst_830_ = lean_ctor_get(v___y_828_, 0);
lean_inc(v_fst_830_);
lean_dec(v___y_828_);
if (!lean_is_scalar(v_fst_830_))
{
lean_object* v_val_832_; uint8_t v_tag_833_; 
v_val_832_ = lean_ctor_get(v_fst_830_, 0);
lean_inc(v_val_832_);
lean_dec_ref_known(v_fst_830_, 1);
v_tag_833_ = 0;
struct lean_results_1 _res = {v_val_832_, v_tag_833_};
return _res;
}
else
{
uint8_t v_tag_831_; 
v_tag_831_ = 0;
struct lean_results_1 _res = {v___x_825_, v_tag_831_};
return _res;
}
}
else
{
uint8_t v_tag_834_; 
v_tag_834_ = 1;
struct lean_results_1 _res = {v___y_828_, v_tag_834_};
return _res;
}
}
}
else
{
uint8_t v_tag_839_; 
lean_dec_ref(v_tree_798_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_839_};
return _res;
}
}
else
{
lean_object* v___x_840_; uint8_t v_tag_841_; 
lean_dec(v_stack_x3f_808_);
lean_dec(v_requestedPos_799_);
lean_dec_ref(v_tree_798_);
lean_dec_ref(v_text_795_);
v___x_840_ = lean_box(0);
v_tag_841_ = 0;
struct lean_results_1 _res = {v___x_840_, v_tag_841_};
return _res;
}
}
else
{
lean_object* v___x_842_; uint8_t v_tag_843_; 
lean_dec(v_requestedPos_799_);
lean_dec_ref(v_tree_798_);
lean_dec(v_cmdStx_797_);
lean_dec_ref(v_text_795_);
v___x_842_ = lean_box(0);
v_tag_843_ = 0;
struct lean_results_1 _res = {v___x_842_, v_tag_843_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f___boxed(lean_object* v_text_844_, lean_object* v_ctx_x3f_845_, lean_object* v_cmdStx_846_, lean_object* v_tree_847_, lean_object* v_requestedPos_848_, lean_object* v_a_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f(v_text_844_, v_ctx_x3f_845_, v_cmdStx_846_, v_tree_847_, v_requestedPos_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v_ctx_x3f_845_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3(lean_object* v_upperBound_851_, lean_object* v_stack_852_, lean_object* v_text_853_, lean_object* v_ctx_x3f_854_, lean_object* v_requestedPos_855_, lean_object* v_inst_856_, lean_object* v_R_857_, lean_object* v_a_858_, lean_object* v_b_859_, lean_object* v_c_860_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___redArg(v_upperBound_851_, v_stack_852_, v_text_853_, v_ctx_x3f_854_, v_requestedPos_855_, v_a_858_, v_b_859_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3___boxed(lean_object* v_upperBound_864_, lean_object* v_stack_865_, lean_object* v_text_866_, lean_object* v_ctx_x3f_867_, lean_object* v_requestedPos_868_, lean_object* v_inst_869_, lean_object* v_R_870_, lean_object* v_a_871_, lean_object* v_b_872_, lean_object* v_c_873_, lean_object* v___y_874_){
_start:
{
lean_object* v_res_875_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Server_FileWorker_SignatureHelp_findSignatureHelp_x3f_spec__3(v_upperBound_864_, v_stack_865_, v_text_866_, v_ctx_x3f_867_, v_requestedPos_868_, v_inst_869_, v_R_870_, v_a_871_, v_b_872_, v_c_873_);
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
lean_dec(v_requestedPos_868_);
lean_dec(v_ctx_x3f_867_);
lean_dec_ref(v_stack_865_);
lean_dec(v_upperBound_864_);
return v_res_875_;
}
}
lean_object* runtime_initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sort_Impl(uint8_t builtin);
lean_object* runtime_initialize_Lean_PrettyPrinter_Delaborator(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_FileWorker_SignatureHelp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrettyPrinter_Delaborator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_FileWorker_SignatureHelp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sort_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sort_Impl(uint8_t builtin);
lean_object* initialize_Lean_PrettyPrinter_Delaborator(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_FileWorker_SignatureHelp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sort_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sort_Impl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_PrettyPrinter_Delaborator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker_SignatureHelp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_FileWorker_SignatureHelp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_FileWorker_SignatureHelp(builtin);
}
#ifdef __cplusplus
}
#endif
