// Lean compiler output
// Module: Lean.Widget.InteractiveDiagnostic
// Imports: public import Lean.Server.Utils public import Lean.Widget.InteractiveGoal public import Init.Data.Array.Subarray.Split import Lean.Linter.UnusedVariables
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_MonadExcept_ofExcept___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_getNat_x3f(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromNat(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Server_WithRpcRef_mk___redArg(lean_object*);
lean_object* l_Lean_Widget_instRpcEncodableSubexprInfo_enc_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1_(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Widget_instRpcEncodableInteractiveGoal_enc_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_(lean_object*, lean_object*);
lean_object* l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_parseCtorFields(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Widget_instRpcEncodableSubexprInfo_dec_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1____boxed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Widget_instRpcEncodableInteractiveGoal_dec_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(lean_object*);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getBool_x3f(lean_object*);
struct lean_results_1 l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_Widget_TaggedText_stripTags___redArg(lean_object*);
lean_object* l_Lean_MessageData_format(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Lean_Widget_TaggedText_prettyTagged(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Widget_TaggedText_rewrite___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedFileMap_default;
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Subarray_drop___redArg(lean_object*, lean_object*);
lean_object* l_Subarray_take___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
extern lean_object* l_Lean_MessageData_maxTraceChildren;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
uint8_t lean_float_beq(double, double);
double lean_float_sub(double, double);
lean_object* lean_float_to_string(double);
lean_object* l_Lean_TraceResult_toEmoji(uint8_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Format_join(lean_object*);
extern lean_object* l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_;
lean_object* l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_Widget_tagCodeInfos(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Widget_instInhabitedTaggedText_default___redArg();
struct lean_results_1 l_Lean_Widget_goalToInteractive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_ExceptT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonDiagnosticRelatedInformation_fromJson(lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Widget_InteractiveGoal_pretty(lean_object*);
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
lean_object* l_Lean_Lsp_instToJsonDiagnosticRelatedInformation_toJson(lean_object*);
lean_object* l_Lean_Lsp_instToJsonRange_toJson(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Array_toJson___redArg(lean_object*, lean_object*);
lean_object* l_Lean_JsonNumber_fromInt(lean_object*);
lean_object* l_ExceptT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfExceptTOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_ExceptT_tryCatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonRange_fromJson(lean_object*);
lean_object* l_Lean_instFromJsonJson___lam__0___boxed(lean_object*);
struct lean_results_1 l_Lean_Array_fromJson_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_kind(lean_object*);
lean_object* l_Lean_errorNameOfKind_x3f(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_io_error_to_string(lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_isDeprecationWarning(lean_object*);
uint8_t l_Lean_MessageData_isUnusedVariableWarning(lean_object*);
lean_object* l_Lean_FileMap_leanPosToLspPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_strict_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_strict_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_lazy_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_lazy_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy_default___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy_default(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_strict_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_strict_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_lazy_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_lazy_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lazy"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "strict"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_24__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_24_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_24__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_24_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_24__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_49__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_49_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_49__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_49_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_49__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instImpl___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Widget_instImpl___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Widget_instImpl___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
static const lean_string_object l_Lean_Widget_instImpl___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Widget"};
static const lean_object* l_Lean_Widget_instImpl___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Widget_instImpl___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
static const lean_string_object l_Lean_Widget_instImpl___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "LazyTraceChildren"};
static const lean_object* l_Lean_Widget_instImpl___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Widget_instImpl___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
static const lean_ctor_object l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instImpl___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value_aux_0),((lean_object*)&l_Lean_Widget_instImpl___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value_aux_1),((lean_object*)&l_Lean_Widget_instImpl___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(165, 137, 18, 43, 57, 42, 78, 138)}};
static const lean_object* l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instImpl_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_ = (const lean_object*)&l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instTypeNameLazyTraceChildren = (const lean_object*)&l_Lean_Widget_instImpl___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value;
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_expr_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_expr_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_goal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_goal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_widget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_widget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_trace_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_trace_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0;
static lean_once_cell_t l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedMsgEmbed_default;
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedMsgEmbed;
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_expr_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_expr_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_goal_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_goal_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_widget_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_widget_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_trace_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_trace_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "goal"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "expr"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "widget"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "indent"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(206, 200, 13, 200, 175, 144, 184, 75)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "cls"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(28, 113, 141, 155, 240, 79, 69, 244)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "msg"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(178, 178, 148, 59, 81, 15, 45, 82)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "collapsed"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(45, 139, 238, 225, 47, 187, 208, 208)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "children"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(207, 29, 161, 81, 49, 98, 4, 106)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_array_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 246}, .m_size = 5, .m_capacity = 5, .m_data = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wi"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(66, 175, 87, 75, 42, 99, 172, 2)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "alt"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),LEAN_SCALAR_PTR_LITERAL(242, 128, 245, 49, 225, 62, 36, 86)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_array_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 246}, .m_size = 2, .m_capacity = 2, .m_data = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value),((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
static const lean_ctor_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value)}};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_46__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_46_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_46__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_46_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_46__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_78__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_78_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_78__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_78_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_78__value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5(lean_object*);
static const lean_string_object l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "text"};
static const lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__0_value;
static const lean_string_object l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "append"};
static const lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__1 = (const lean_object*)&l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__1_value;
static const lean_string_object l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tag"};
static const lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__2 = (const lean_object*)&l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableMsgEmbed_enc___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableSubexprInfo_enc_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_enc___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed_enc___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__0_value;
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17__value)}};
static const lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__1 = (const lean_object*)&l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12(size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableMsgEmbed_dec___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableSubexprInfo_dec_00___x40_Lean_Widget_InteractiveCode_3233133395____hygCtx___hyg_1____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_dec___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed_dec___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableMsgEmbed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed___closed__0 = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__0_value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableMsgEmbed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed___closed__1 = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableMsgEmbed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__0_value),((lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__1_value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed___closed__2 = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed = (const lean_object*)&l_Lean_Widget_instRpcEncodableMsgEmbed___closed__2_value;
static const lean_string_object l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "InteractiveMessage"};
static const lean_object* l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__0 = (const lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instImpl___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Widget_instImpl___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13__value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(228, 166, 162, 6, 136, 116, 159, 57)}};
static const lean_object* l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1 = (const lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1 = (const lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instTypeNameInteractiveMessage = (const lean_object*)&l_Lean_Widget_instTypeNameInteractiveMessage_unsafe__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "range"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "fullRange"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "severity"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "isSilent"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "code"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "source"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "message"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tags"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "leanTags"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "relatedInformation"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_34__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_34_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_34__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_34_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_34__value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__1(lean_object*, lean_object*);
static const lean_array_object l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_57__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_57_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_57__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_57_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_57__value;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__1, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__4, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__7, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_instMonad___redArg___lam__9, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_map, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_pure, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__19_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateT_bind, .m_arity = 8, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__21_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "unknown LeanDiagnosticTag"};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unknown DiagnosticTag"};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static lean_once_cell_t l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_;
static const lean_closure_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instFromJsonJson___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_string_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "expected string or integer diagnostic code, got '"};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_string_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "unknown DiagnosticSeverity '"};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_ = (const lean_object*)&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "(trace)"};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_InteractiveDiagnostic_toDiagnostic(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_code_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_code_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_goal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_goal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_widget_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_widget_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_trace_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_trace_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0;
static lean_once_cell_t l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1;
static lean_once_cell_t l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2;
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedEmbedFmt_default;
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_instInhabitedEmbedFmt;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(lean_object*);
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "_diag"};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__0 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__0_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 80, 229, 227, 38, 203, 204, 166)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__1 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__1_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__2 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__2_value;
static const lean_array_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__3 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0___redArg(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__0 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__0_value;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__1 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__1_value;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " more entries..."};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__2 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__2_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__2_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__3 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "goal "};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__0 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__0_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__1 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__1_value;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__2 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__2_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__3 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__3_value;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "] "};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__4 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__4_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__5 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__5_value;
static lean_once_cell_t l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__7 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__7_value;
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__7_value)}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__8 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__8_value;
static const lean_string_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "MessageData.ofLazy: expected MessageData in Dynamic"};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__9 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__9_value;
static lean_once_cell_t l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__0 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__0_value;
static const lean_array_object l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__1 = (const lean_object*)&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_msgToInteractive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_msgToInteractive___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_msgToInteractive___closed__0 = (const lean_object*)&l_Lean_Widget_msgToInteractive___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_msgToInteractive(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__0 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__0_value;
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__1 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 205, 46, 93, 234, 75, 44, 75)}};
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(83, 55, 102, 232, 177, 170, 100, 130)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2_value;
LEAN_EXPORT uint8_t l_Lean_Widget_msgToInteractiveDiagnostic___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "goalsAccomplished"};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__0 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(101, 125, 130, 173, 238, 104, 164, 108)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__1 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Widget_msgToInteractiveDiagnostic___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___boxed(lean_object*);
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "[error when printing message: "};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__0 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__0_value;
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__1 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__1_value;
static const lean_closure_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__2 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__2_value;
static const lean_closure_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__3 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__3_value;
static const lean_array_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__4 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__4_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__4_value)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__5 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__5_value;
static const lean_array_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__6 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__6_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__6_value)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__7 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__7_value;
static const lean_string_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Lean 4"};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__8 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__8_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__8_value)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__9 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__9_value;
static const lean_array_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__10 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__10_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__10_value)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__11 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__11_value;
static const lean_array_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__12 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__12_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__12_value)}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__13 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__13_value;
static const lean_ctor_object l_Lean_Widget_msgToInteractiveDiagnostic___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___closed__14 = (const lean_object*)&l_Lean_Widget_msgToInteractiveDiagnostic___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___redArg(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___redArg___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Widget_StrictOrLazy_ctorIdx___impl___redArg(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl(lean_object* v_00_u03b1_5_, lean_object* v_00_u03b2_6_, lean_object* v_x_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = lean_obj_tag_nat(v_x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorIdx___impl___boxed(lean_object* v_00_u03b1_9_, lean_object* v_00_u03b2_10_, lean_object* v_x_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_Widget_StrictOrLazy_ctorIdx___impl(v_00_u03b1_9_, v_00_u03b2_10_, v_x_11_);
lean_dec_ref(v_x_11_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim___redArg(lean_object* v_t_13_, lean_object* v_k_14_){
_start:
{
lean_object* v_a_15_; lean_object* v___x_16_; 
v_a_15_ = lean_ctor_get(v_t_13_, 0);
lean_inc(v_a_15_);
lean_dec_ref(v_t_13_);
v___x_16_ = lean_apply_1(v_k_14_, v_a_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim(lean_object* v_00_u03b1_17_, lean_object* v_00_u03b2_18_, lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Lean_Widget_StrictOrLazy_ctorElim___redArg(v_t_21_, v_k_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_ctorElim___boxed(lean_object* v_00_u03b1_25_, lean_object* v_00_u03b2_26_, lean_object* v_motive_27_, lean_object* v_ctorIdx_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_k_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Widget_StrictOrLazy_ctorElim(v_00_u03b1_25_, v_00_u03b2_26_, v_motive_27_, v_ctorIdx_28_, v_t_29_, v_h_30_, v_k_31_);
lean_dec(v_ctorIdx_28_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_strict_elim___redArg(lean_object* v_t_33_, lean_object* v_strict_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Widget_StrictOrLazy_ctorElim___redArg(v_t_33_, v_strict_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_strict_elim(lean_object* v_00_u03b1_36_, lean_object* v_00_u03b2_37_, lean_object* v_motive_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_strict_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Widget_StrictOrLazy_ctorElim___redArg(v_t_39_, v_strict_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_lazy_elim___redArg(lean_object* v_t_43_, lean_object* v_lazy_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Widget_StrictOrLazy_ctorElim___redArg(v_t_43_, v_lazy_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_StrictOrLazy_lazy_elim(lean_object* v_00_u03b1_46_, lean_object* v_00_u03b2_47_, lean_object* v_motive_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_lazy_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Widget_StrictOrLazy_ctorElim___redArg(v_t_49_, v_lazy_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy_default___redArg(lean_object* v_inst_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_54_, 0, v_inst_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy_default(lean_object* v_00_u03b1_55_, lean_object* v_00_u03b2_56_, lean_object* v_inst_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_58_, 0, v_inst_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy___redArg(lean_object* v_inst_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_60_, 0, v_inst_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instInhabitedStrictOrLazy(lean_object* v_a_61_, lean_object* v_inst_62_, lean_object* v_a_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_64_, 0, v_inst_62_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorIdx___impl(lean_object* v_x_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = lean_obj_tag_nat(v_x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorIdx___impl___boxed(lean_object* v_x_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorIdx___impl(v_x_67_);
lean_dec_ref(v_x_67_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(lean_object* v_t_69_, lean_object* v_k_70_){
_start:
{
lean_object* v_a_71_; lean_object* v___x_72_; 
v_a_71_ = lean_ctor_get(v_t_69_, 0);
lean_inc(v_a_71_);
lean_dec_ref(v_t_69_);
v___x_72_ = lean_apply_1(v_k_70_, v_a_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim(lean_object* v_motive_73_, lean_object* v_ctorIdx_74_, lean_object* v_t_75_, lean_object* v_h_76_, lean_object* v_k_77_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(v_t_75_, v_k_77_);
return v___x_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___boxed(lean_object* v_motive_79_, lean_object* v_ctorIdx_80_, lean_object* v_t_81_, lean_object* v_h_82_, lean_object* v_k_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim(v_motive_79_, v_ctorIdx_80_, v_t_81_, v_h_82_, v_k_83_);
lean_dec(v_ctorIdx_80_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_strict_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim___redArg(lean_object* v_t_85_, lean_object* v_Lean_Widget_RpcEncodablePacket_strict_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(v_t_85_, v_Lean_Widget_RpcEncodablePacket_strict_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_strict_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim(lean_object* v_motive_88_, lean_object* v_t_89_, lean_object* v_h_90_, lean_object* v_Lean_Widget_RpcEncodablePacket_strict_91_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(v_t_89_, v_Lean_Widget_RpcEncodablePacket_strict_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_lazy_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim___redArg(lean_object* v_t_93_, lean_object* v_Lean_Widget_RpcEncodablePacket_lazy_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(v_t_93_, v_Lean_Widget_RpcEncodablePacket_lazy_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_lazy_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__elim(lean_object* v_motive_96_, lean_object* v_t_97_, lean_object* v_h_98_, lean_object* v_Lean_Widget_RpcEncodablePacket_lazy_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1__ctorElim___redArg(v_t_97_, v_Lean_Widget_RpcEncodablePacket_lazy_99_);
return v___x_100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_(lean_object* v_json_109_){
_start:
{
lean_object* v___x_110_; 
lean_inc(v_json_109_);
v___x_110_ = l_Lean_Json_getTag_x3f(v_json_109_);
if (!lean_is_scalar(v___x_110_))
{
lean_object* v_val_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_144_; 
v_val_112_ = lean_ctor_get(v___x_110_, 0);
v_isSharedCheck_144_ = !lean_is_exclusive(v___x_110_);
if (v_isSharedCheck_144_ == 0)
{
v___x_114_ = v___x_110_;
v_isShared_115_ = v_isSharedCheck_144_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_val_112_);
lean_dec(v___x_110_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_144_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_116_ = lean_box(0);
v___x_117_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
v___x_118_ = lean_string_dec_eq(v_val_112_, v___x_117_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_119_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
v___x_120_ = lean_string_dec_eq(v_val_112_, v___x_119_);
lean_dec(v_val_112_);
if (v___x_120_ == 0)
{
lean_object* v___x_121_; 
lean_del_object(v___x_114_);
lean_dec(v_json_109_);
v___x_121_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_121_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_121_);
lean_dec_ref(v___x_121_);
return _res;
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___y_124_; uint8_t v___y_125_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_109_, v___x_119_, v___x_122_, v___x_123_);
v___y_124_ = _res.v0;
v___y_125_ = _res.v1;
}
lean_dec(v_json_109_);
if (v___y_125_ == 0)
{
uint8_t v_tag_126_; 
lean_del_object(v___x_114_);
v_tag_126_ = 0;
struct lean_results_1 _res = {v___y_124_, v_tag_126_};
return _res;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_130_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_array_get(v___x_116_, v___y_124_, v___x_127_);
lean_dec(v___y_124_);
if (v_isShared_115_ == 0)
{
lean_ctor_set_tag(v___x_114_, 0);
lean_ctor_set(v___x_114_, 0, v___x_128_);
v___x_130_ = v___x_114_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v___x_128_);
v___x_130_ = v_reuseFailAlloc_132_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
uint8_t v_tag_131_; 
v_tag_131_ = 1;
struct lean_results_1 _res = {v___x_130_, v_tag_131_};
return _res;
}
}
}
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___y_135_; uint8_t v___y_136_; 
lean_dec(v_val_112_);
v___x_133_ = lean_unsigned_to_nat(1u);
v___x_134_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_109_, v___x_117_, v___x_133_, v___x_134_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
lean_dec(v_json_109_);
if (v___y_136_ == 0)
{
uint8_t v_tag_137_; 
lean_del_object(v___x_114_);
v_tag_137_ = 0;
struct lean_results_1 _res = {v___y_135_, v_tag_137_};
return _res;
}
else
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_138_ = lean_unsigned_to_nat(0u);
v___x_139_ = lean_array_get(v___x_116_, v___y_135_, v___x_138_);
lean_dec(v___y_135_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 0, v___x_139_);
v___x_141_ = v___x_114_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_143_; 
v_reuseFailAlloc_143_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_143_, 0, v___x_139_);
v___x_141_ = v_reuseFailAlloc_143_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
uint8_t v_tag_142_; 
v_tag_142_ = 1;
struct lean_results_1 _res = {v___x_141_, v_tag_142_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_111_; 
lean_dec(v_json_109_);
v___x_111_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_111_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_111_);
lean_dec_ref(v___x_111_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17____boxed(lean_object* v_json_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_(v_json_145_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(lean_object* v_x_149_){
_start:
{
if (lean_ptr_tag(v_x_149_) == 0)
{
lean_object* v_a_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v_a_150_ = lean_ctor_get(v_x_149_, 0);
v___x_151_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
lean_inc(v_a_150_);
v___x_152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_152_, 0, v___x_151_);
lean_ctor_set(v___x_152_, 1, v_a_150_);
v___x_153_ = lean_box(0);
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_152_);
lean_ctor_set(v___x_154_, 1, v___x_153_);
v___x_155_ = l_Lean_Json_mkObj(v___x_154_);
lean_dec_ref_known(v___x_154_, 2);
return v___x_155_;
}
else
{
lean_object* v_a_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v_a_156_ = lean_ctor_get(v_x_149_, 0);
v___x_157_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_));
lean_inc(v_a_156_);
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_a_156_);
v___x_159_ = lean_box(0);
v___x_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_160_, 0, v___x_158_);
lean_ctor_set(v___x_160_, 1, v___x_159_);
v___x_161_ = l_Lean_Json_mkObj(v___x_160_);
lean_dec_ref_known(v___x_160_, 2);
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41____boxed(lean_object* v_x_162_){
_start:
{
lean_object* v_res_163_; 
v_res_163_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(v_x_162_);
lean_dec_ref(v_x_162_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object* v_inst_166_, lean_object* v_inst_167_, lean_object* v_x_168_, lean_object* v_a_169_){
_start:
{
if (lean_ptr_tag(v_x_168_) == 0)
{
lean_object* v_a_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_189_; 
lean_dec_ref(v_inst_167_);
v_a_170_ = lean_ctor_get(v_x_168_, 0);
v_isSharedCheck_189_ = !lean_is_exclusive(v_x_168_);
if (v_isSharedCheck_189_ == 0)
{
v___x_172_ = v_x_168_;
v_isShared_173_ = v_isSharedCheck_189_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_a_170_);
lean_dec(v_x_168_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_189_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v_rpcEncode_174_; lean_object* v___x_175_; lean_object* v_fst_176_; lean_object* v_snd_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_188_; 
v_rpcEncode_174_ = lean_ctor_get(v_inst_166_, 0);
lean_inc_ref(v_rpcEncode_174_);
lean_dec_ref(v_inst_166_);
v___x_175_ = lean_apply_2(v_rpcEncode_174_, v_a_170_, v_a_169_);
v_fst_176_ = lean_ctor_get(v___x_175_, 0);
v_snd_177_ = lean_ctor_get(v___x_175_, 1);
v_isSharedCheck_188_ = !lean_is_exclusive(v___x_175_);
if (v_isSharedCheck_188_ == 0)
{
v___x_179_ = v___x_175_;
v_isShared_180_ = v_isSharedCheck_188_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_snd_177_);
lean_inc(v_fst_176_);
lean_dec(v___x_175_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_188_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_182_; 
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 0, v_fst_176_);
v___x_182_ = v___x_172_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_187_; 
v_reuseFailAlloc_187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_187_, 0, v_fst_176_);
v___x_182_ = v_reuseFailAlloc_187_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(v___x_182_);
lean_dec_ref(v___x_182_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 0, v___x_183_);
v___x_185_ = v___x_179_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_snd_177_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
}
}
else
{
lean_object* v_a_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_209_; 
lean_dec_ref(v_inst_166_);
v_a_190_ = lean_ctor_get(v_x_168_, 0);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_168_);
if (v_isSharedCheck_209_ == 0)
{
v___x_192_ = v_x_168_;
v_isShared_193_ = v_isSharedCheck_209_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_a_190_);
lean_dec(v_x_168_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_209_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v_rpcEncode_194_; lean_object* v___x_195_; lean_object* v_fst_196_; lean_object* v_snd_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_208_; 
v_rpcEncode_194_ = lean_ctor_get(v_inst_167_, 0);
lean_inc_ref(v_rpcEncode_194_);
lean_dec_ref(v_inst_167_);
v___x_195_ = lean_apply_2(v_rpcEncode_194_, v_a_190_, v_a_169_);
v_fst_196_ = lean_ctor_get(v___x_195_, 0);
v_snd_197_ = lean_ctor_get(v___x_195_, 1);
v_isSharedCheck_208_ = !lean_is_exclusive(v___x_195_);
if (v_isSharedCheck_208_ == 0)
{
v___x_199_ = v___x_195_;
v_isShared_200_ = v_isSharedCheck_208_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_snd_197_);
lean_inc(v_fst_196_);
lean_dec(v___x_195_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_208_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_202_; 
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 0, v_fst_196_);
v___x_202_ = v___x_192_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_fst_196_);
v___x_202_ = v_reuseFailAlloc_207_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_203_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(v___x_202_);
lean_dec_ref(v___x_202_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v___x_203_);
v___x_205_ = v___x_199_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_snd_197_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object* v_00_u03b1_210_, lean_object* v_00_u03b2_211_, lean_object* v_inst_212_, lean_object* v_inst_213_, lean_object* v_x_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Widget_instRpcEncodableStrictOrLazy_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(v_inst_212_, v_inst_213_, v_x_214_, v_a_215_);
return v___x_216_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object* v_inst_217_, lean_object* v_inst_218_, lean_object* v_j_219_, lean_object* v_a_220_){
_start:
{
lean_object* v___y_221_; uint8_t v___y_222_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_(v_j_219_);
v___y_221_ = _res.v0;
v___y_222_ = _res.v1;
}
if (v___y_222_ == 0)
{
uint8_t v_tag_223_; 
lean_dec_ref(v_inst_218_);
lean_dec_ref(v_inst_217_);
v_tag_223_ = 0;
struct lean_results_1 _res = {v___y_221_, v_tag_223_};
return _res;
}
else
{
if (lean_obj_tag(v___y_221_) == 0)
{
lean_object* v_a_224_; lean_object* v_rpcDecode_225_; lean_object* v___x_226_; 
lean_dec_ref(v_inst_218_);
v_a_224_ = lean_ctor_get(v___y_221_, 0);
lean_inc(v_a_224_);
lean_dec_ref_known(v___y_221_, 1);
v_rpcDecode_225_ = lean_ctor_get(v_inst_217_, 1);
lean_inc_ref(v_rpcDecode_225_);
lean_dec_ref(v_inst_217_);
lean_inc_ref(v_a_220_);
v___x_226_ = lean_apply_2(v_rpcDecode_225_, v_a_224_, v_a_220_);
if (lean_ptr_tag(v___x_226_) == 0)
{
lean_object* v_a_227_; uint8_t v_tag_228_; 
v_a_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_a_227_);
lean_dec_ref_known(v___x_226_, 1);
v_tag_228_ = 0;
struct lean_results_1 _res = {v_a_227_, v_tag_228_};
return _res;
}
else
{
lean_object* v_a_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_237_; 
v_a_229_ = lean_ctor_get(v___x_226_, 0);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_226_);
if (v_isSharedCheck_237_ == 0)
{
v___x_231_ = v___x_226_;
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_a_229_);
lean_dec(v___x_226_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_237_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_234_; 
if (v_isShared_232_ == 0)
{
lean_ctor_set_tag(v___x_231_, 0);
v___x_234_ = v___x_231_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_a_229_);
v___x_234_ = v_reuseFailAlloc_236_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
uint8_t v_tag_235_; 
v_tag_235_ = 1;
struct lean_results_1 _res = {v___x_234_, v_tag_235_};
return _res;
}
}
}
}
else
{
lean_object* v_a_238_; lean_object* v_rpcDecode_239_; lean_object* v___x_240_; 
lean_dec_ref(v_inst_217_);
v_a_238_ = lean_ctor_get(v___y_221_, 0);
lean_inc(v_a_238_);
lean_dec_ref_known(v___y_221_, 1);
v_rpcDecode_239_ = lean_ctor_get(v_inst_218_, 1);
lean_inc_ref(v_rpcDecode_239_);
lean_dec_ref(v_inst_218_);
lean_inc_ref(v_a_220_);
v___x_240_ = lean_apply_2(v_rpcDecode_239_, v_a_238_, v_a_220_);
if (lean_ptr_tag(v___x_240_) == 0)
{
lean_object* v_a_241_; uint8_t v_tag_242_; 
v_a_241_ = lean_ctor_get(v___x_240_, 0);
lean_inc(v_a_241_);
lean_dec_ref_known(v___x_240_, 1);
v_tag_242_ = 0;
struct lean_results_1 _res = {v_a_241_, v_tag_242_};
return _res;
}
else
{
lean_object* v_a_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_251_; 
v_a_243_ = lean_ctor_get(v___x_240_, 0);
v_isSharedCheck_251_ = !lean_is_exclusive(v___x_240_);
if (v_isSharedCheck_251_ == 0)
{
v___x_245_ = v___x_240_;
v_isShared_246_ = v_isSharedCheck_251_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_a_243_);
lean_dec(v___x_240_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_251_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_248_; 
if (v_isShared_246_ == 0)
{
v___x_248_ = v___x_245_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_250_; 
v_reuseFailAlloc_250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_250_, 0, v_a_243_);
v___x_248_ = v_reuseFailAlloc_250_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
uint8_t v_tag_249_; 
v_tag_249_ = 1;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed(lean_object* v_inst_252_, lean_object* v_inst_253_, lean_object* v_j_254_, lean_object* v_a_255_){
_start:
{
lean_object* v_res_256_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(v_inst_252_, v_inst_253_, v_j_254_, v_a_255_);
v_res_256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_256_, 0, _res.v0);
}
lean_dec_ref(v_a_255_);
return v_res_256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(lean_object* v_00_u03b1_257_, lean_object* v_00_u03b2_258_, lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_j_261_, lean_object* v_a_262_){
_start:
{
return l_Lean_Widget_instRpcEncodableStrictOrLazy_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(v_inst_259_, v_inst_260_, v_j_261_, v_a_262_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed(lean_object* v_00_u03b1_265_, lean_object* v_00_u03b2_266_, lean_object* v_inst_267_, lean_object* v_inst_268_, lean_object* v_j_269_, lean_object* v_a_270_){
_start:
{
lean_object* v_res_271_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_(v_00_u03b1_265_, v_00_u03b2_266_, v_inst_267_, v_inst_268_, v_j_269_, v_a_270_);
v_res_271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_271_, 0, _res.v0);
}
lean_dec_ref(v_a_270_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy___redArg(lean_object* v_inst_272_, lean_object* v_inst_273_){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
lean_inc_ref(v_inst_273_);
lean_inc_ref(v_inst_272_);
v___x_274_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1_), 6, 4);
lean_closure_set(v___x_274_, 0, lean_box(0));
lean_closure_set(v___x_274_, 1, lean_box(0));
lean_closure_set(v___x_274_, 2, v_inst_272_);
lean_closure_set(v___x_274_, 3, v_inst_273_);
v___x_275_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____boxed), 6, 4);
lean_closure_set(v___x_275_, 0, lean_box(0));
lean_closure_set(v___x_275_, 1, lean_box(0));
lean_closure_set(v___x_275_, 2, v_inst_272_);
lean_closure_set(v___x_275_, 3, v_inst_273_);
v___x_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_274_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
return v___x_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy(lean_object* v_00_u03b1_277_, lean_object* v_00_u03b2_278_, lean_object* v_inst_279_, lean_object* v_inst_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Lean_Widget_instRpcEncodableStrictOrLazy___redArg(v_inst_279_, v_inst_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorIdx___impl(lean_object* v_x_291_){
_start:
{
lean_object* v___x_292_; 
v___x_292_ = lean_obj_tag_nat(v_x_291_);
return v___x_292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorIdx___impl___boxed(lean_object* v_x_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_Widget_MsgEmbed_ctorIdx___impl(v_x_293_);
lean_dec_ref(v_x_293_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim___redArg(lean_object* v_t_295_, lean_object* v_k_296_){
_start:
{
switch(lean_ptr_tag(v_t_295_))
{
case 2:
{
lean_object* v_wi_297_; lean_object* v_alt_298_; lean_object* v___x_299_; 
v_wi_297_ = lean_ctor_get(v_t_295_, 0);
lean_inc_ref(v_wi_297_);
v_alt_298_ = lean_ctor_get(v_t_295_, 1);
lean_inc_ref(v_alt_298_);
lean_dec_ref_known(v_t_295_, 2);
v___x_299_ = lean_apply_2(v_k_296_, v_wi_297_, v_alt_298_);
return v___x_299_;
}
case 3:
{
lean_object* v_indent_300_; lean_object* v_cls_301_; lean_object* v_msg_302_; uint8_t v_collapsed_303_; lean_object* v_children_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_indent_300_ = lean_ctor_get(v_t_295_, 0);
lean_inc(v_indent_300_);
v_cls_301_ = lean_ctor_get(v_t_295_, 1);
lean_inc(v_cls_301_);
v_msg_302_ = lean_ctor_get(v_t_295_, 2);
lean_inc_ref(v_msg_302_);
v_collapsed_303_ = lean_ctor_get_uint8(v_t_295_, sizeof(void*)*4);
v_children_304_ = lean_ctor_get(v_t_295_, 3);
lean_inc_ref(v_children_304_);
lean_dec_ref_known(v_t_295_, 4);
v___x_305_ = lean_box(v_collapsed_303_);
v___x_306_ = lean_apply_5(v_k_296_, v_indent_300_, v_cls_301_, v_msg_302_, v___x_305_, v_children_304_);
return v___x_306_;
}
default: 
{
lean_object* v_a_307_; lean_object* v___x_308_; 
v_a_307_ = lean_ctor_get(v_t_295_, 0);
lean_inc_ref(v_a_307_);
lean_dec_ref(v_t_295_);
v___x_308_ = lean_apply_1(v_k_296_, v_a_307_);
return v___x_308_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim(lean_object* v_motive__1_309_, lean_object* v_ctorIdx_310_, lean_object* v_t_311_, lean_object* v_h_312_, lean_object* v_k_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_311_, v_k_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_ctorElim___boxed(lean_object* v_motive__1_315_, lean_object* v_ctorIdx_316_, lean_object* v_t_317_, lean_object* v_h_318_, lean_object* v_k_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lean_Widget_MsgEmbed_ctorElim(v_motive__1_315_, v_ctorIdx_316_, v_t_317_, v_h_318_, v_k_319_);
lean_dec(v_ctorIdx_316_);
return v_res_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_expr_elim___redArg(lean_object* v_t_321_, lean_object* v_expr_322_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_321_, v_expr_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_expr_elim(lean_object* v_motive__1_324_, lean_object* v_t_325_, lean_object* v_h_326_, lean_object* v_expr_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_325_, v_expr_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_goal_elim___redArg(lean_object* v_t_329_, lean_object* v_goal_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_329_, v_goal_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_goal_elim(lean_object* v_motive__1_332_, lean_object* v_t_333_, lean_object* v_h_334_, lean_object* v_goal_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_333_, v_goal_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_widget_elim___redArg(lean_object* v_t_337_, lean_object* v_widget_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_337_, v_widget_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_widget_elim(lean_object* v_motive__1_340_, lean_object* v_t_341_, lean_object* v_h_342_, lean_object* v_widget_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_341_, v_widget_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_trace_elim___redArg(lean_object* v_t_345_, lean_object* v_trace_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_345_, v_trace_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_MsgEmbed_trace_elim(lean_object* v_motive__1_348_, lean_object* v_t_349_, lean_object* v_h_350_, lean_object* v_trace_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Lean_Widget_MsgEmbed_ctorElim___redArg(v_t_349_, v_trace_351_);
return v___x_352_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0(void){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l_Lean_Widget_instInhabitedTaggedText_default___redArg();
return v___x_353_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_354_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0);
v___x_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
return v___x_355_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedMsgEmbed_default(void){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__1);
return v___x_356_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedMsgEmbed(void){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Lean_Widget_instInhabitedMsgEmbed_default;
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorIdx___impl(lean_object* v_x_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = lean_obj_tag_nat(v_x_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorIdx___impl___boxed(lean_object* v_x_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorIdx___impl(v_x_360_);
lean_dec_ref(v_x_360_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(lean_object* v_t_362_, lean_object* v_k_363_){
_start:
{
switch(lean_ptr_tag(v_t_362_))
{
case 2:
{
lean_object* v_wi_364_; lean_object* v_alt_365_; lean_object* v___x_366_; 
v_wi_364_ = lean_ctor_get(v_t_362_, 0);
lean_inc(v_wi_364_);
v_alt_365_ = lean_ctor_get(v_t_362_, 1);
lean_inc(v_alt_365_);
lean_dec_ref_known(v_t_362_, 2);
v___x_366_ = lean_apply_2(v_k_363_, v_wi_364_, v_alt_365_);
return v___x_366_;
}
case 3:
{
lean_object* v_indent_367_; lean_object* v_cls_368_; lean_object* v_msg_369_; lean_object* v_collapsed_370_; lean_object* v_children_371_; lean_object* v___x_372_; 
v_indent_367_ = lean_ctor_get(v_t_362_, 0);
lean_inc(v_indent_367_);
v_cls_368_ = lean_ctor_get(v_t_362_, 1);
lean_inc(v_cls_368_);
v_msg_369_ = lean_ctor_get(v_t_362_, 2);
lean_inc(v_msg_369_);
v_collapsed_370_ = lean_ctor_get(v_t_362_, 3);
lean_inc(v_collapsed_370_);
v_children_371_ = lean_ctor_get(v_t_362_, 4);
lean_inc(v_children_371_);
lean_dec_ref_known(v_t_362_, 5);
v___x_372_ = lean_apply_5(v_k_363_, v_indent_367_, v_cls_368_, v_msg_369_, v_collapsed_370_, v_children_371_);
return v___x_372_;
}
default: 
{
lean_object* v_a_373_; lean_object* v___x_374_; 
v_a_373_ = lean_ctor_get(v_t_362_, 0);
lean_inc(v_a_373_);
lean_dec_ref(v_t_362_);
v___x_374_ = lean_apply_1(v_k_363_, v_a_373_);
return v___x_374_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim(lean_object* v_motive_375_, lean_object* v_ctorIdx_376_, lean_object* v_t_377_, lean_object* v_h_378_, lean_object* v_k_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_377_, v_k_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___boxed(lean_object* v_motive_381_, lean_object* v_ctorIdx_382_, lean_object* v_t_383_, lean_object* v_h_384_, lean_object* v_k_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim(v_motive_381_, v_ctorIdx_382_, v_t_383_, v_h_384_, v_k_385_);
lean_dec(v_ctorIdx_382_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_expr_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object* v_t_387_, lean_object* v_Lean_Widget_RpcEncodablePacket_expr_388_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_387_, v_Lean_Widget_RpcEncodablePacket_expr_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_expr_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object* v_motive_390_, lean_object* v_t_391_, lean_object* v_h_392_, lean_object* v_Lean_Widget_RpcEncodablePacket_expr_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_391_, v_Lean_Widget_RpcEncodablePacket_expr_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_goal_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object* v_t_395_, lean_object* v_Lean_Widget_RpcEncodablePacket_goal_396_){
_start:
{
lean_object* v___x_397_; 
v___x_397_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_395_, v_Lean_Widget_RpcEncodablePacket_goal_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_goal_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object* v_motive_398_, lean_object* v_t_399_, lean_object* v_h_400_, lean_object* v_Lean_Widget_RpcEncodablePacket_goal_401_){
_start:
{
lean_object* v___x_402_; 
v___x_402_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_399_, v_Lean_Widget_RpcEncodablePacket_goal_401_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_widget_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object* v_t_403_, lean_object* v_Lean_Widget_RpcEncodablePacket_widget_404_){
_start:
{
lean_object* v___x_405_; 
v___x_405_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_403_, v_Lean_Widget_RpcEncodablePacket_widget_404_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_widget_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object* v_motive_406_, lean_object* v_t_407_, lean_object* v_h_408_, lean_object* v_Lean_Widget_RpcEncodablePacket_widget_409_){
_start:
{
lean_object* v___x_410_; 
v___x_410_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_407_, v_Lean_Widget_RpcEncodablePacket_widget_409_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_trace_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim___redArg(lean_object* v_t_411_, lean_object* v_Lean_Widget_RpcEncodablePacket_trace_412_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_411_, v_Lean_Widget_RpcEncodablePacket_trace_412_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_RpcEncodablePacket_trace_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__elim(lean_object* v_motive_414_, lean_object* v_t_415_, lean_object* v_h_416_, lean_object* v_Lean_Widget_RpcEncodablePacket_trace_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = l_Lean_Widget_RpcEncodablePacket_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__ctorElim___redArg(v_t_415_, v_Lean_Widget_RpcEncodablePacket_trace_417_);
return v___x_418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_(lean_object* v_json_470_){
_start:
{
lean_object* v___x_471_; 
lean_inc(v_json_470_);
v___x_471_ = l_Lean_Json_getTag_x3f(v_json_470_);
if (!lean_is_scalar(v___x_471_))
{
lean_object* v_val_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_537_; 
v_val_473_ = lean_ctor_get(v___x_471_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_537_ == 0)
{
v___x_475_ = v___x_471_;
v_isShared_476_ = v_isSharedCheck_537_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_val_473_);
lean_dec(v___x_471_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_537_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v___x_479_; 
v___x_477_ = lean_box(0);
v___x_478_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_479_ = lean_string_dec_eq(v_val_473_, v___x_478_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; uint8_t v___x_481_; 
v___x_480_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_481_ = lean_string_dec_eq(v_val_473_, v___x_480_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; uint8_t v___x_483_; 
lean_del_object(v___x_475_);
v___x_482_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_483_ = lean_string_dec_eq(v_val_473_, v___x_482_);
if (v___x_483_ == 0)
{
lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_484_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_485_ = lean_string_dec_eq(v_val_473_, v___x_484_);
lean_dec(v_val_473_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; 
lean_dec(v_json_470_);
v___x_486_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_486_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_486_);
lean_dec_ref(v___x_486_);
return _res;
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___y_489_; uint8_t v___y_490_; 
v___x_487_ = lean_unsigned_to_nat(5u);
v___x_488_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_470_, v___x_484_, v___x_487_, v___x_488_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
lean_dec(v_json_470_);
if (v___y_490_ == 0)
{
uint8_t v_tag_491_; 
v_tag_491_ = 0;
struct lean_results_1 _res = {v___y_489_, v_tag_491_};
return _res;
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; uint8_t v_tag_503_; 
v___x_492_ = lean_unsigned_to_nat(0u);
v___x_493_ = lean_array_get(v___x_477_, v___y_489_, v___x_492_);
v___x_494_ = lean_unsigned_to_nat(1u);
v___x_495_ = lean_array_get(v___x_477_, v___y_489_, v___x_494_);
v___x_496_ = lean_unsigned_to_nat(2u);
v___x_497_ = lean_array_get(v___x_477_, v___y_489_, v___x_496_);
v___x_498_ = lean_unsigned_to_nat(3u);
v___x_499_ = lean_array_get(v___x_477_, v___y_489_, v___x_498_);
v___x_500_ = lean_unsigned_to_nat(4u);
v___x_501_ = lean_array_get(v___x_477_, v___y_489_, v___x_500_);
lean_dec(v___y_489_);
v___x_502_ = lean_alloc_ctor(3, 5, 0);
lean_ctor_set(v___x_502_, 0, v___x_493_);
lean_ctor_set(v___x_502_, 1, v___x_495_);
lean_ctor_set(v___x_502_, 2, v___x_497_);
lean_ctor_set(v___x_502_, 3, v___x_499_);
lean_ctor_set(v___x_502_, 4, v___x_501_);
v_tag_503_ = 1;
struct lean_results_1 _res = {v___x_502_, v_tag_503_};
return _res;
}
}
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___y_506_; uint8_t v___y_507_; 
lean_dec(v_val_473_);
v___x_504_ = lean_unsigned_to_nat(2u);
v___x_505_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_470_, v___x_482_, v___x_504_, v___x_505_);
v___y_506_ = _res.v0;
v___y_507_ = _res.v1;
}
lean_dec(v_json_470_);
if (v___y_507_ == 0)
{
uint8_t v_tag_508_; 
v_tag_508_ = 0;
struct lean_results_1 _res = {v___y_506_, v_tag_508_};
return _res;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v_tag_514_; 
v___x_509_ = lean_unsigned_to_nat(0u);
v___x_510_ = lean_array_get(v___x_477_, v___y_506_, v___x_509_);
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = lean_array_get(v___x_477_, v___y_506_, v___x_511_);
lean_dec(v___y_506_);
v___x_513_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_513_, 0, v___x_510_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
v_tag_514_ = 1;
struct lean_results_1 _res = {v___x_513_, v_tag_514_};
return _res;
}
}
}
else
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
lean_dec(v_val_473_);
v___x_515_ = lean_unsigned_to_nat(1u);
v___x_516_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_470_, v___x_480_, v___x_515_, v___x_516_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
lean_dec(v_json_470_);
if (v___y_518_ == 0)
{
uint8_t v_tag_519_; 
lean_del_object(v___x_475_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v___y_517_, v_tag_519_};
return _res;
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_520_ = lean_unsigned_to_nat(0u);
v___x_521_ = lean_array_get(v___x_477_, v___y_517_, v___x_520_);
lean_dec(v___y_517_);
if (v_isShared_476_ == 0)
{
lean_ctor_set_tag(v___x_475_, 0);
lean_ctor_set(v___x_475_, 0, v___x_521_);
v___x_523_ = v___x_475_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_521_);
v___x_523_ = v_reuseFailAlloc_525_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
uint8_t v_tag_524_; 
v_tag_524_ = 1;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
}
}
}
else
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___y_528_; uint8_t v___y_529_; 
lean_dec(v_val_473_);
v___x_526_ = lean_unsigned_to_nat(1u);
v___x_527_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_470_, v___x_478_, v___x_526_, v___x_527_);
v___y_528_ = _res.v0;
v___y_529_ = _res.v1;
}
lean_dec(v_json_470_);
if (v___y_529_ == 0)
{
uint8_t v_tag_530_; 
lean_del_object(v___x_475_);
v_tag_530_ = 0;
struct lean_results_1 _res = {v___y_528_, v_tag_530_};
return _res;
}
else
{
lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_534_; 
v___x_531_ = lean_unsigned_to_nat(0u);
v___x_532_ = lean_array_get(v___x_477_, v___y_528_, v___x_531_);
lean_dec(v___y_528_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 0, v___x_532_);
v___x_534_ = v___x_475_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_532_);
v___x_534_ = v_reuseFailAlloc_536_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
uint8_t v_tag_535_; 
v_tag_535_ = 1;
struct lean_results_1 _res = {v___x_534_, v_tag_535_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_472_; 
lean_dec(v_json_470_);
v___x_472_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_472_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_472_);
lean_dec_ref(v___x_472_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32____boxed(lean_object* v_json_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_(v_json_538_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(lean_object* v_x_542_){
_start:
{
switch(lean_ptr_tag(v_x_542_))
{
case 0:
{
lean_object* v_a_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_a_543_ = lean_ctor_get(v_x_542_, 0);
lean_inc(v_a_543_);
lean_dec_ref_known(v_x_542_, 1);
v___x_544_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_545_, 0, v___x_544_);
lean_ctor_set(v___x_545_, 1, v_a_543_);
v___x_546_ = lean_box(0);
v___x_547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_547_, 0, v___x_545_);
lean_ctor_set(v___x_547_, 1, v___x_546_);
v___x_548_ = l_Lean_Json_mkObj(v___x_547_);
lean_dec_ref_known(v___x_547_, 2);
return v___x_548_;
}
case 1:
{
lean_object* v_a_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; 
v_a_549_ = lean_ctor_get(v_x_542_, 0);
lean_inc(v_a_549_);
lean_dec_ref_known(v_x_542_, 1);
v___x_550_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
lean_ctor_set(v___x_551_, 1, v_a_549_);
v___x_552_ = lean_box(0);
v___x_553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_551_);
lean_ctor_set(v___x_553_, 1, v___x_552_);
v___x_554_ = l_Lean_Json_mkObj(v___x_553_);
lean_dec_ref_known(v___x_553_, 2);
return v___x_554_;
}
case 2:
{
lean_object* v_wi_555_; lean_object* v_alt_556_; lean_object* v___x_558_; uint8_t v_isShared_559_; uint8_t v_isSharedCheck_574_; 
v_wi_555_ = lean_ctor_get(v_x_542_, 0);
v_alt_556_ = lean_ctor_get(v_x_542_, 1);
v_isSharedCheck_574_ = !lean_is_exclusive(v_x_542_);
if (v_isSharedCheck_574_ == 0)
{
v___x_558_ = v_x_542_;
v_isShared_559_ = v_isSharedCheck_574_;
goto v_resetjp_557_;
}
else
{
lean_inc(v_alt_556_);
lean_inc(v_wi_555_);
lean_dec(v_x_542_);
v___x_558_ = lean_box(0);
v_isShared_559_ = v_isSharedCheck_574_;
goto v_resetjp_557_;
}
v_resetjp_557_:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_560_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_561_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
if (v_isShared_559_ == 0)
{
lean_ctor_set_tag(v___x_558_, 0);
lean_ctor_set(v___x_558_, 1, v_wi_555_);
lean_ctor_set(v___x_558_, 0, v___x_561_);
v___x_563_ = v___x_558_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_573_; 
v_reuseFailAlloc_573_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_573_, 0, v___x_561_);
lean_ctor_set(v_reuseFailAlloc_573_, 1, v_wi_555_);
v___x_563_ = v_reuseFailAlloc_573_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_564_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__20_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_565_, 0, v___x_564_);
lean_ctor_set(v___x_565_, 1, v_alt_556_);
v___x_566_ = lean_box(0);
v___x_567_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
v___x_568_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_563_);
lean_ctor_set(v___x_568_, 1, v___x_567_);
v___x_569_ = l_Lean_Json_mkObj(v___x_568_);
lean_dec_ref_known(v___x_568_, 2);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_560_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
v___x_571_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_571_, 0, v___x_570_);
lean_ctor_set(v___x_571_, 1, v___x_566_);
v___x_572_ = l_Lean_Json_mkObj(v___x_571_);
lean_dec_ref_known(v___x_571_, 2);
return v___x_572_;
}
}
}
case 3:
{
lean_object* v_indent_575_; lean_object* v_cls_576_; lean_object* v_msg_577_; lean_object* v_collapsed_578_; lean_object* v_children_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; 
v_indent_575_ = lean_ctor_get(v_x_542_, 0);
lean_inc(v_indent_575_);
v_cls_576_ = lean_ctor_get(v_x_542_, 1);
lean_inc(v_cls_576_);
v_msg_577_ = lean_ctor_get(v_x_542_, 2);
lean_inc(v_msg_577_);
v_collapsed_578_ = lean_ctor_get(v_x_542_, 3);
lean_inc(v_collapsed_578_);
v_children_579_ = lean_ctor_get(v_x_542_, 4);
lean_inc(v_children_579_);
lean_dec_ref_known(v_x_542_, 5);
v___x_580_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_581_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v_indent_575_);
v___x_583_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_584_, 0, v___x_583_);
lean_ctor_set(v___x_584_, 1, v_cls_576_);
v___x_585_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v_msg_577_);
v___x_587_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_588_, 0, v___x_587_);
lean_ctor_set(v___x_588_, 1, v_collapsed_578_);
v___x_589_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_));
v___x_590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
lean_ctor_set(v___x_590_, 1, v_children_579_);
v___x_591_ = lean_box(0);
v___x_592_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_590_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
v___x_593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_593_, 0, v___x_588_);
lean_ctor_set(v___x_593_, 1, v___x_592_);
v___x_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_586_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
v___x_595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_584_);
lean_ctor_set(v___x_595_, 1, v___x_594_);
v___x_596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_582_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
v___x_597_ = l_Lean_Json_mkObj(v___x_596_);
lean_dec_ref_known(v___x_596_, 2);
v___x_598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_598_, 0, v___x_580_);
lean_ctor_set(v___x_598_, 1, v___x_597_);
v___x_599_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_598_);
lean_ctor_set(v___x_599_, 1, v___x_591_);
v___x_600_ = l_Lean_Json_mkObj(v___x_599_);
lean_dec_ref_known(v___x_599_, 2);
return v___x_600_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9(size_t v_sz_603_, size_t v_i_604_, lean_object* v_bs_605_){
_start:
{
uint8_t v___x_606_; 
v___x_606_ = lean_usize_dec_lt(v_i_604_, v_sz_603_);
if (v___x_606_ == 0)
{
return v_bs_605_;
}
else
{
lean_object* v_v_607_; lean_object* v___x_608_; lean_object* v_bs_x27_609_; size_t v___x_610_; size_t v___x_611_; lean_object* v___x_612_; 
v_v_607_ = lean_array_uget(v_bs_605_, v_i_604_);
v___x_608_ = lean_unsigned_to_nat(0u);
v_bs_x27_609_ = lean_array_uset(v_bs_605_, v_i_604_, v___x_608_);
v___x_610_ = ((size_t)1ULL);
v___x_611_ = lean_usize_add(v_i_604_, v___x_610_);
v___x_612_ = lean_array_uset(v_bs_x27_609_, v_i_604_, v_v_607_);
v_i_604_ = v___x_611_;
v_bs_605_ = v___x_612_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9___boxed(lean_object* v_sz_614_, lean_object* v_i_615_, lean_object* v_bs_616_){
_start:
{
size_t v_sz_boxed_617_; size_t v_i_boxed_618_; lean_object* v_res_619_; 
v_sz_boxed_617_ = lean_unbox_usize(v_sz_614_);
lean_dec(v_sz_614_);
v_i_boxed_618_ = lean_unbox_usize(v_i_615_);
lean_dec(v_i_615_);
v_res_619_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9(v_sz_boxed_617_, v_i_boxed_618_, v_bs_616_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5(lean_object* v_a_620_){
_start:
{
size_t v_sz_621_; size_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v_sz_621_ = lean_array_size(v_a_620_);
v___x_622_ = ((size_t)0ULL);
v___x_623_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5_spec__9(v_sz_621_, v___x_622_, v_a_620_);
v___x_624_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(lean_object* v_x_628_){
_start:
{
switch(lean_ptr_tag(v_x_628_))
{
case 0:
{
lean_object* v_a_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_641_; 
v_a_629_ = lean_ctor_get(v_x_628_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_641_ == 0)
{
v___x_631_ = v_x_628_;
v_isShared_632_ = v_isSharedCheck_641_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_a_629_);
lean_dec(v_x_628_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_641_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_633_; lean_object* v___x_635_; 
v___x_633_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__0));
if (v_isShared_632_ == 0)
{
lean_ctor_set_tag(v___x_631_, 3);
v___x_635_ = v___x_631_;
goto v_reusejp_634_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_a_629_);
v___x_635_ = v_reuseFailAlloc_640_;
goto v_reusejp_634_;
}
v_reusejp_634_:
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_633_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
v___x_637_ = lean_box(0);
v___x_638_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_638_, 0, v___x_636_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
v___x_639_ = l_Lean_Json_mkObj(v___x_638_);
lean_dec_ref_known(v___x_638_, 2);
return v___x_639_;
}
}
}
case 1:
{
lean_object* v_a_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_a_642_ = lean_ctor_get(v_x_628_, 0);
lean_inc_ref(v_a_642_);
lean_dec_ref_known(v_x_628_, 1);
v___x_643_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__1));
v___x_644_ = l_Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2(v_a_642_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_643_);
lean_ctor_set(v___x_645_, 1, v___x_644_);
v___x_646_ = lean_box(0);
v___x_647_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_647_, 0, v___x_645_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v___x_648_ = l_Lean_Json_mkObj(v___x_647_);
lean_dec_ref_known(v___x_647_, 2);
return v___x_648_;
}
case 2:
{
lean_object* v_a_649_; lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_667_; 
v_a_649_ = lean_ctor_get(v_x_628_, 0);
v_a_650_ = lean_ctor_get(v_x_628_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v_x_628_);
if (v_isSharedCheck_667_ == 0)
{
v___x_652_ = v_x_628_;
v_isShared_653_ = v_isSharedCheck_667_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_inc(v_a_649_);
lean_dec(v_x_628_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_667_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_654_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__2));
v___x_655_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_a_650_);
v___x_656_ = lean_unsigned_to_nat(2u);
v___x_657_ = lean_mk_empty_array_with_capacity(v___x_656_);
v___x_658_ = lean_array_push(v___x_657_, v_a_649_);
v___x_659_ = lean_array_push(v___x_658_, v___x_655_);
v___x_660_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
if (v_isShared_653_ == 0)
{
lean_ctor_set_tag(v___x_652_, 0);
lean_ctor_set(v___x_652_, 1, v___x_660_);
lean_ctor_set(v___x_652_, 0, v___x_654_);
v___x_662_ = v___x_652_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_654_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___x_660_);
v___x_662_ = v_reuseFailAlloc_666_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v___x_663_ = lean_box(0);
v___x_664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
v___x_665_ = l_Lean_Json_mkObj(v___x_664_);
lean_dec_ref_known(v___x_664_, 2);
return v___x_665_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5(size_t v_sz_668_, size_t v_i_669_, lean_object* v_bs_670_){
_start:
{
uint8_t v___x_671_; 
v___x_671_ = lean_usize_dec_lt(v_i_669_, v_sz_668_);
if (v___x_671_ == 0)
{
return v_bs_670_;
}
else
{
lean_object* v_v_672_; lean_object* v___x_673_; lean_object* v_bs_x27_674_; lean_object* v___x_675_; size_t v___x_676_; size_t v___x_677_; lean_object* v___x_678_; 
v_v_672_ = lean_array_uget(v_bs_670_, v_i_669_);
v___x_673_ = lean_unsigned_to_nat(0u);
v_bs_x27_674_ = lean_array_uset(v_bs_670_, v_i_669_, v___x_673_);
v___x_675_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_v_672_);
v___x_676_ = ((size_t)1ULL);
v___x_677_ = lean_usize_add(v_i_669_, v___x_676_);
v___x_678_ = lean_array_uset(v_bs_x27_674_, v_i_669_, v___x_675_);
v_i_669_ = v___x_677_;
v_bs_670_ = v___x_678_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2(lean_object* v_a_680_){
_start:
{
size_t v_sz_681_; size_t v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_sz_681_ = lean_array_size(v_a_680_);
v___x_682_ = ((size_t)0ULL);
v___x_683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5(v_sz_681_, v___x_682_, v_a_680_);
v___x_684_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5___boxed(lean_object* v_sz_685_, lean_object* v_i_686_, lean_object* v_bs_687_){
_start:
{
size_t v_sz_boxed_688_; size_t v_i_boxed_689_; lean_object* v_res_690_; 
v_sz_boxed_688_ = lean_unbox_usize(v_sz_685_);
lean_dec(v_sz_685_);
v_i_boxed_689_ = lean_unbox_usize(v_i_686_);
lean_dec(v_i_686_);
v_res_690_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1_spec__2_spec__5(v_sz_boxed_688_, v_i_boxed_689_, v_bs_687_);
return v_res_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(lean_object* v_f_691_, lean_object* v_x_692_, lean_object* v___y_693_){
_start:
{
switch(lean_ptr_tag(v_x_692_))
{
case 0:
{
lean_object* v_a_694_; lean_object* v___x_696_; uint8_t v_isShared_697_; uint8_t v_isSharedCheck_702_; 
lean_dec_ref(v_f_691_);
v_a_694_ = lean_ctor_get(v_x_692_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v_x_692_);
if (v_isSharedCheck_702_ == 0)
{
v___x_696_ = v_x_692_;
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
else
{
lean_inc(v_a_694_);
lean_dec(v_x_692_);
v___x_696_ = lean_box(0);
v_isShared_697_ = v_isSharedCheck_702_;
goto v_resetjp_695_;
}
v_resetjp_695_:
{
lean_object* v___x_699_; 
if (v_isShared_697_ == 0)
{
v___x_699_ = v___x_696_;
goto v_reusejp_698_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_a_694_);
v___x_699_ = v_reuseFailAlloc_701_;
goto v_reusejp_698_;
}
v_reusejp_698_:
{
lean_object* v___x_700_; 
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v___y_693_);
return v___x_700_;
}
}
}
case 1:
{
lean_object* v_a_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_722_; 
v_a_703_ = lean_ctor_get(v_x_692_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v_x_692_);
if (v_isSharedCheck_722_ == 0)
{
v___x_705_ = v_x_692_;
v_isShared_706_ = v_isSharedCheck_722_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_a_703_);
lean_dec(v_x_692_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_722_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
size_t v_sz_707_; size_t v___x_708_; lean_object* v___x_709_; lean_object* v_fst_710_; lean_object* v_snd_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_721_; 
v_sz_707_ = lean_array_size(v_a_703_);
v___x_708_ = ((size_t)0ULL);
v___x_709_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg(v_f_691_, v_sz_707_, v___x_708_, v_a_703_, v___y_693_);
v_fst_710_ = lean_ctor_get(v___x_709_, 0);
v_snd_711_ = lean_ctor_get(v___x_709_, 1);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_709_);
if (v_isSharedCheck_721_ == 0)
{
v___x_713_ = v___x_709_;
v_isShared_714_ = v_isSharedCheck_721_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_snd_711_);
lean_inc(v_fst_710_);
lean_dec(v___x_709_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_721_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_716_; 
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 0, v_fst_710_);
v___x_716_ = v___x_705_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_fst_710_);
v___x_716_ = v_reuseFailAlloc_720_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_718_; 
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v___x_716_);
v___x_718_ = v___x_713_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___x_716_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_snd_711_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
}
}
}
case 2:
{
lean_object* v_a_723_; lean_object* v_a_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_744_; 
v_a_723_ = lean_ctor_get(v_x_692_, 0);
v_a_724_ = lean_ctor_get(v_x_692_, 1);
v_isSharedCheck_744_ = !lean_is_exclusive(v_x_692_);
if (v_isSharedCheck_744_ == 0)
{
v___x_726_ = v_x_692_;
v_isShared_727_ = v_isSharedCheck_744_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_a_724_);
lean_inc(v_a_723_);
lean_dec(v_x_692_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_744_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_728_; lean_object* v_fst_729_; lean_object* v_snd_730_; lean_object* v___x_731_; lean_object* v_fst_732_; lean_object* v_snd_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_743_; 
lean_inc_ref(v_f_691_);
v___x_728_ = lean_apply_2(v_f_691_, v_a_723_, v___y_693_);
v_fst_729_ = lean_ctor_get(v___x_728_, 0);
lean_inc(v_fst_729_);
v_snd_730_ = lean_ctor_get(v___x_728_, 1);
lean_inc(v_snd_730_);
lean_dec_ref(v___x_728_);
v___x_731_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v_f_691_, v_a_724_, v_snd_730_);
v_fst_732_ = lean_ctor_get(v___x_731_, 0);
v_snd_733_ = lean_ctor_get(v___x_731_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v___x_731_);
if (v_isSharedCheck_743_ == 0)
{
v___x_735_ = v___x_731_;
v_isShared_736_ = v_isSharedCheck_743_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_snd_733_);
lean_inc(v_fst_732_);
lean_dec(v___x_731_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_743_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_738_; 
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 1, v_fst_732_);
lean_ctor_set(v___x_726_, 0, v_fst_729_);
v___x_738_ = v___x_726_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v_fst_729_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v_fst_732_);
v___x_738_ = v_reuseFailAlloc_742_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_740_; 
if (v_isShared_736_ == 0)
{
lean_ctor_set(v___x_735_, 0, v___x_738_);
v___x_740_ = v___x_735_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
lean_ctor_set(v_reuseFailAlloc_741_, 1, v_snd_733_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg(lean_object* v_f_745_, size_t v_sz_746_, size_t v_i_747_, lean_object* v_bs_748_, lean_object* v___y_749_){
_start:
{
uint8_t v___x_750_; 
v___x_750_ = lean_usize_dec_lt(v_i_747_, v_sz_746_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; 
lean_dec_ref(v_f_745_);
v___x_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_751_, 0, v_bs_748_);
lean_ctor_set(v___x_751_, 1, v___y_749_);
return v___x_751_;
}
else
{
lean_object* v_v_752_; lean_object* v___x_753_; lean_object* v_fst_754_; lean_object* v_snd_755_; lean_object* v___x_756_; lean_object* v_bs_x27_757_; size_t v___x_758_; size_t v___x_759_; lean_object* v___x_760_; 
v_v_752_ = lean_array_uget_borrowed(v_bs_748_, v_i_747_);
lean_inc(v_v_752_);
lean_inc_ref(v_f_745_);
v___x_753_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v_f_745_, v_v_752_, v___y_749_);
v_fst_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_fst_754_);
v_snd_755_ = lean_ctor_get(v___x_753_, 1);
lean_inc(v_snd_755_);
lean_dec_ref(v___x_753_);
v___x_756_ = lean_unsigned_to_nat(0u);
v_bs_x27_757_ = lean_array_uset(v_bs_748_, v_i_747_, v___x_756_);
v___x_758_ = ((size_t)1ULL);
v___x_759_ = lean_usize_add(v_i_747_, v___x_758_);
v___x_760_ = lean_array_uset(v_bs_x27_757_, v_i_747_, v_fst_754_);
v_i_747_ = v___x_759_;
v_bs_748_ = v___x_760_;
v___y_749_ = v_snd_755_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg___boxed(lean_object* v_f_762_, lean_object* v_sz_763_, lean_object* v_i_764_, lean_object* v_bs_765_, lean_object* v___y_766_){
_start:
{
size_t v_sz_boxed_767_; size_t v_i_boxed_768_; lean_object* v_res_769_; 
v_sz_boxed_767_ = lean_unbox_usize(v_sz_763_);
lean_dec(v_sz_763_);
v_i_boxed_768_ = lean_unbox_usize(v_i_764_);
lean_dec(v_i_764_);
v_res_769_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg(v_f_762_, v_sz_boxed_767_, v_i_boxed_768_, v_bs_765_, v___y_766_);
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2(lean_object* v_x_771_, lean_object* v_a_772_){
_start:
{
if (lean_ptr_tag(v_x_771_) == 0)
{
lean_object* v_a_773_; lean_object* v___x_775_; uint8_t v_isShared_776_; uint8_t v_isSharedCheck_794_; 
v_a_773_ = lean_ctor_get(v_x_771_, 0);
v_isSharedCheck_794_ = !lean_is_exclusive(v_x_771_);
if (v_isSharedCheck_794_ == 0)
{
v___x_775_ = v_x_771_;
v_isShared_776_ = v_isSharedCheck_794_;
goto v_resetjp_774_;
}
else
{
lean_inc(v_a_773_);
lean_dec(v_x_771_);
v___x_775_ = lean_box(0);
v_isShared_776_ = v_isSharedCheck_794_;
goto v_resetjp_774_;
}
v_resetjp_774_:
{
size_t v_sz_777_; size_t v___x_778_; lean_object* v___x_779_; lean_object* v_fst_780_; lean_object* v_snd_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_793_; 
v_sz_777_ = lean_array_size(v_a_773_);
v___x_778_ = ((size_t)0ULL);
v___x_779_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4(v_sz_777_, v___x_778_, v_a_773_, v_a_772_);
v_fst_780_ = lean_ctor_get(v___x_779_, 0);
v_snd_781_ = lean_ctor_get(v___x_779_, 1);
v_isSharedCheck_793_ = !lean_is_exclusive(v___x_779_);
if (v_isSharedCheck_793_ == 0)
{
v___x_783_ = v___x_779_;
v_isShared_784_ = v_isSharedCheck_793_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_snd_781_);
lean_inc(v_fst_780_);
lean_dec(v___x_779_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_793_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_785_; lean_object* v___x_787_; 
v___x_785_ = l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__5(v_fst_780_);
if (v_isShared_776_ == 0)
{
lean_ctor_set(v___x_775_, 0, v___x_785_);
v___x_787_ = v___x_775_;
goto v_reusejp_786_;
}
else
{
lean_object* v_reuseFailAlloc_792_; 
v_reuseFailAlloc_792_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_792_, 0, v___x_785_);
v___x_787_ = v_reuseFailAlloc_792_;
goto v_reusejp_786_;
}
v_reusejp_786_:
{
lean_object* v___x_788_; lean_object* v___x_790_; 
v___x_788_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(v___x_787_);
lean_dec_ref(v___x_787_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v___x_788_);
v___x_790_ = v___x_783_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v___x_788_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_snd_781_);
v___x_790_ = v_reuseFailAlloc_791_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
return v___x_790_;
}
}
}
}
}
else
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_814_; 
v_a_795_ = lean_ctor_get(v_x_771_, 0);
v_isSharedCheck_814_ = !lean_is_exclusive(v_x_771_);
if (v_isSharedCheck_814_ == 0)
{
v___x_797_ = v_x_771_;
v_isShared_798_ = v_isSharedCheck_814_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v_x_771_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_814_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v_fst_801_; lean_object* v_snd_802_; lean_object* v___x_804_; uint8_t v_isShared_805_; uint8_t v_isSharedCheck_813_; 
v___x_799_ = ((lean_object*)(l_Lean_Widget_instImpl_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_));
v___x_800_ = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcEncode___redArg(v___x_799_, v_a_795_, v_a_772_);
lean_dec(v_a_795_);
v_fst_801_ = lean_ctor_get(v___x_800_, 0);
v_snd_802_ = lean_ctor_get(v___x_800_, 1);
v_isSharedCheck_813_ = !lean_is_exclusive(v___x_800_);
if (v_isSharedCheck_813_ == 0)
{
v___x_804_ = v___x_800_;
v_isShared_805_ = v_isSharedCheck_813_;
goto v_resetjp_803_;
}
else
{
lean_inc(v_snd_802_);
lean_inc(v_fst_801_);
lean_dec(v___x_800_);
v___x_804_ = lean_box(0);
v_isShared_805_ = v_isSharedCheck_813_;
goto v_resetjp_803_;
}
v_resetjp_803_:
{
lean_object* v___x_807_; 
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 0, v_fst_801_);
v___x_807_ = v___x_797_;
goto v_reusejp_806_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_fst_801_);
v___x_807_ = v_reuseFailAlloc_812_;
goto v_reusejp_806_;
}
v_reusejp_806_:
{
lean_object* v___x_808_; lean_object* v___x_810_; 
v___x_808_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_41_(v___x_807_);
lean_dec_ref(v___x_807_);
if (v_isShared_805_ == 0)
{
lean_ctor_set(v___x_804_, 0, v___x_808_);
v___x_810_ = v___x_804_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_808_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_snd_802_);
v___x_810_ = v_reuseFailAlloc_811_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
return v___x_810_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_(lean_object* v_x_815_, lean_object* v_a_816_){
_start:
{
lean_object* v___x_817_; 
v___x_817_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_), 2, 0);
switch(lean_ptr_tag(v_x_815_))
{
case 0:
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_838_; 
lean_dec_ref(v___x_817_);
v_a_818_ = lean_ctor_get(v_x_815_, 0);
v_isSharedCheck_838_ = !lean_is_exclusive(v_x_815_);
if (v_isSharedCheck_838_ == 0)
{
v___x_820_ = v_x_815_;
v_isShared_821_ = v_isSharedCheck_838_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v_x_815_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_838_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v_fst_824_; lean_object* v_snd_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_837_; 
v___x_822_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableMsgEmbed_enc___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_));
v___x_823_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v___x_822_, v_a_818_, v_a_816_);
v_fst_824_ = lean_ctor_get(v___x_823_, 0);
v_snd_825_ = lean_ctor_get(v___x_823_, 1);
v_isSharedCheck_837_ = !lean_is_exclusive(v___x_823_);
if (v_isSharedCheck_837_ == 0)
{
v___x_827_ = v___x_823_;
v_isShared_828_ = v_isSharedCheck_837_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_snd_825_);
lean_inc(v_fst_824_);
lean_dec(v___x_823_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_837_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_829_; lean_object* v___x_831_; 
v___x_829_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_fst_824_);
if (v_isShared_821_ == 0)
{
lean_ctor_set(v___x_820_, 0, v___x_829_);
v___x_831_ = v___x_820_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_829_);
v___x_831_ = v_reuseFailAlloc_836_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_832_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(v___x_831_);
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v___x_832_);
v___x_834_ = v___x_827_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v_snd_825_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
}
}
}
case 1:
{
lean_object* v_a_839_; lean_object* v___x_841_; uint8_t v_isShared_842_; uint8_t v_isSharedCheck_857_; 
lean_dec_ref(v___x_817_);
v_a_839_ = lean_ctor_get(v_x_815_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v_x_815_);
if (v_isSharedCheck_857_ == 0)
{
v___x_841_ = v_x_815_;
v_isShared_842_ = v_isSharedCheck_857_;
goto v_resetjp_840_;
}
else
{
lean_inc(v_a_839_);
lean_dec(v_x_815_);
v___x_841_ = lean_box(0);
v_isShared_842_ = v_isSharedCheck_857_;
goto v_resetjp_840_;
}
v_resetjp_840_:
{
lean_object* v___x_843_; lean_object* v_fst_844_; lean_object* v_snd_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_856_; 
v___x_843_ = l_Lean_Widget_instRpcEncodableInteractiveGoal_enc_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_(v_a_839_, v_a_816_);
v_fst_844_ = lean_ctor_get(v___x_843_, 0);
v_snd_845_ = lean_ctor_get(v___x_843_, 1);
v_isSharedCheck_856_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_856_ == 0)
{
v___x_847_ = v___x_843_;
v_isShared_848_ = v_isSharedCheck_856_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_snd_845_);
lean_inc(v_fst_844_);
lean_dec(v___x_843_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_856_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v___x_850_; 
if (v_isShared_842_ == 0)
{
lean_ctor_set(v___x_841_, 0, v_fst_844_);
v___x_850_ = v___x_841_;
goto v_reusejp_849_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_fst_844_);
v___x_850_ = v_reuseFailAlloc_855_;
goto v_reusejp_849_;
}
v_reusejp_849_:
{
lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_851_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(v___x_850_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 0, v___x_851_);
v___x_853_ = v___x_847_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_snd_845_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
}
case 2:
{
lean_object* v_wi_858_; lean_object* v_alt_859_; lean_object* v___x_860_; lean_object* v_fst_861_; lean_object* v_snd_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_881_; 
v_wi_858_ = lean_ctor_get(v_x_815_, 0);
lean_inc_ref(v_wi_858_);
v_alt_859_ = lean_ctor_get(v_x_815_, 1);
lean_inc_ref(v_alt_859_);
lean_dec_ref_known(v_x_815_, 2);
v___x_860_ = l_Lean_Widget_instRpcEncodableWidgetInstance_enc_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(v_wi_858_, v_a_816_);
v_fst_861_ = lean_ctor_get(v___x_860_, 0);
v_snd_862_ = lean_ctor_get(v___x_860_, 1);
v_isSharedCheck_881_ = !lean_is_exclusive(v___x_860_);
if (v_isSharedCheck_881_ == 0)
{
v___x_864_ = v___x_860_;
v_isShared_865_ = v_isSharedCheck_881_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_snd_862_);
lean_inc(v_fst_861_);
lean_dec(v___x_860_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_881_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_866_; lean_object* v_fst_867_; lean_object* v_snd_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_880_; 
v___x_866_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v___x_817_, v_alt_859_, v_snd_862_);
v_fst_867_ = lean_ctor_get(v___x_866_, 0);
v_snd_868_ = lean_ctor_get(v___x_866_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_866_);
if (v_isSharedCheck_880_ == 0)
{
v___x_870_ = v___x_866_;
v_isShared_871_ = v_isSharedCheck_880_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_snd_868_);
lean_inc(v_fst_867_);
lean_dec(v___x_866_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_880_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; lean_object* v___x_874_; 
v___x_872_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_fst_867_);
if (v_isShared_865_ == 0)
{
lean_ctor_set_tag(v___x_864_, 2);
lean_ctor_set(v___x_864_, 1, v___x_872_);
v___x_874_ = v___x_864_;
goto v_reusejp_873_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_fst_861_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___x_872_);
v___x_874_ = v_reuseFailAlloc_879_;
goto v_reusejp_873_;
}
v_reusejp_873_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(v___x_874_);
if (v_isShared_871_ == 0)
{
lean_ctor_set(v___x_870_, 0, v___x_875_);
v___x_877_ = v___x_870_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_snd_868_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
}
case 3:
{
lean_object* v_indent_882_; lean_object* v_cls_883_; lean_object* v_msg_884_; uint8_t v_collapsed_885_; lean_object* v_children_886_; lean_object* v___x_887_; lean_object* v_fst_888_; lean_object* v_snd_889_; lean_object* v___x_890_; lean_object* v_fst_891_; lean_object* v_snd_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_908_; 
v_indent_882_ = lean_ctor_get(v_x_815_, 0);
lean_inc(v_indent_882_);
v_cls_883_ = lean_ctor_get(v_x_815_, 1);
lean_inc(v_cls_883_);
v_msg_884_ = lean_ctor_get(v_x_815_, 2);
lean_inc_ref(v_msg_884_);
v_collapsed_885_ = lean_ctor_get_uint8(v_x_815_, sizeof(void*)*4);
v_children_886_ = lean_ctor_get(v_x_815_, 3);
lean_inc_ref(v_children_886_);
lean_dec_ref_known(v_x_815_, 4);
v___x_887_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v___x_817_, v_msg_884_, v_a_816_);
v_fst_888_ = lean_ctor_get(v___x_887_, 0);
lean_inc(v_fst_888_);
v_snd_889_ = lean_ctor_get(v___x_887_, 1);
lean_inc(v_snd_889_);
lean_dec_ref(v___x_887_);
v___x_890_ = l_Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2(v_children_886_, v_snd_889_);
v_fst_891_ = lean_ctor_get(v___x_890_, 0);
v_snd_892_ = lean_ctor_get(v___x_890_, 1);
v_isSharedCheck_908_ = !lean_is_exclusive(v___x_890_);
if (v_isSharedCheck_908_ == 0)
{
v___x_894_ = v___x_890_;
v_isShared_895_ = v_isSharedCheck_908_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_snd_892_);
lean_inc(v_fst_891_);
lean_dec(v___x_890_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_908_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_906_; 
v___x_896_ = l_Lean_JsonNumber_fromNat(v_indent_882_);
v___x_897_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
v___x_898_ = 1;
v___x_899_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_cls_883_, v___x_898_);
v___x_900_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
v___x_901_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_fst_888_);
v___x_902_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_902_, 0, v_collapsed_885_);
v___x_903_ = lean_alloc_ctor(3, 5, 0);
lean_ctor_set(v___x_903_, 0, v___x_897_);
lean_ctor_set(v___x_903_, 1, v___x_900_);
lean_ctor_set(v___x_903_, 2, v___x_901_);
lean_ctor_set(v___x_903_, 3, v___x_902_);
lean_ctor_set(v___x_903_, 4, v_fst_891_);
v___x_904_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_63_(v___x_903_);
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 0, v___x_904_);
v___x_906_ = v___x_894_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v___x_904_);
lean_ctor_set(v_reuseFailAlloc_907_, 1, v_snd_892_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
return v___x_906_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4(size_t v_sz_909_, size_t v_i_910_, lean_object* v_bs_911_, lean_object* v___y_912_){
_start:
{
uint8_t v___x_913_; 
v___x_913_ = lean_usize_dec_lt(v_i_910_, v_sz_909_);
if (v___x_913_ == 0)
{
lean_object* v___x_914_; 
v___x_914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_914_, 0, v_bs_911_);
lean_ctor_set(v___x_914_, 1, v___y_912_);
return v___x_914_;
}
else
{
lean_object* v___x_915_; lean_object* v_v_916_; lean_object* v___x_917_; lean_object* v_fst_918_; lean_object* v_snd_919_; lean_object* v___x_920_; lean_object* v_bs_x27_921_; lean_object* v___x_922_; size_t v___x_923_; size_t v___x_924_; lean_object* v___x_925_; 
v___x_915_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_), 2, 0);
v_v_916_ = lean_array_uget_borrowed(v_bs_911_, v_i_910_);
lean_inc(v_v_916_);
v___x_917_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v___x_915_, v_v_916_, v___y_912_);
v_fst_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_fst_918_);
v_snd_919_ = lean_ctor_get(v___x_917_, 1);
lean_inc(v_snd_919_);
lean_dec_ref(v___x_917_);
v___x_920_ = lean_unsigned_to_nat(0u);
v_bs_x27_921_ = lean_array_uset(v_bs_911_, v_i_910_, v___x_920_);
v___x_922_ = l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1(v_fst_918_);
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_add(v_i_910_, v___x_923_);
v___x_925_ = lean_array_uset(v_bs_x27_921_, v_i_910_, v___x_922_);
v_i_910_ = v___x_924_;
v_bs_911_ = v___x_925_;
v___y_912_ = v_snd_919_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4___boxed(lean_object* v_sz_927_, lean_object* v_i_928_, lean_object* v_bs_929_, lean_object* v___y_930_){
_start:
{
size_t v_sz_boxed_931_; size_t v_i_boxed_932_; lean_object* v_res_933_; 
v_sz_boxed_931_ = lean_unbox_usize(v_sz_927_);
lean_dec(v_sz_927_);
v_i_boxed_932_ = lean_unbox_usize(v_i_928_);
lean_dec(v_i_928_);
v_res_933_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__2_spec__4(v_sz_boxed_931_, v_i_boxed_932_, v_bs_929_, v___y_930_);
return v_res_933_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___redArg(lean_object* v_x_934_){
_start:
{
lean_inc_ref(v_x_934_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_934_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_934_);
lean_dec_ref(v_x_934_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___redArg___boxed(lean_object* v_x_935_){
_start:
{
lean_object* v_res_936_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___redArg(v_x_935_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec_ref(v_x_935_);
return v_res_936_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6(lean_object* v_00_u03b1_937_, lean_object* v_x_938_, lean_object* v___y_939_){
_start:
{
lean_inc_ref(v_x_938_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_938_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_938_);
lean_dec_ref(v_x_938_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6___boxed(lean_object* v_00_u03b1_940_, lean_object* v_x_941_, lean_object* v___y_942_){
_start:
{
lean_object* v_res_943_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__6(v_00_u03b1_940_, v_x_941_, v___y_942_);
v_res_943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_943_, 0, _res.v0);
}
lean_dec_ref(v___y_942_);
lean_dec_ref(v_x_941_);
return v_res_943_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(lean_object* v_json_950_){
_start:
{
lean_object* v___x_951_; 
lean_inc(v_json_950_);
v___x_951_ = l_Lean_Json_getTag_x3f(v_json_950_);
if (!lean_is_scalar(v___x_951_))
{
lean_object* v_val_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_1006_; 
v_val_953_ = lean_ctor_get(v___x_951_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___x_951_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_955_ = v___x_951_;
v_isShared_956_ = v_isSharedCheck_1006_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_val_953_);
lean_dec(v___x_951_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_1006_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v___x_957_ = lean_box(0);
v___x_958_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__1));
v___x_959_ = lean_string_dec_eq(v_val_953_, v___x_958_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__0));
v___x_961_ = lean_string_dec_eq(v_val_953_, v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; uint8_t v___x_963_; 
lean_del_object(v___x_955_);
v___x_962_ = ((lean_object*)(l_Lean_Widget_instToJsonTaggedText_toJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__1___closed__2));
v___x_963_ = lean_string_dec_eq(v_val_953_, v___x_962_);
lean_dec(v_val_953_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; 
lean_dec(v_json_950_);
v___x_964_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_964_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_964_);
lean_dec_ref(v___x_964_);
return _res;
}
else
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___y_967_; uint8_t v___y_968_; 
v___x_965_ = lean_unsigned_to_nat(2u);
v___x_966_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_950_, v___x_962_, v___x_965_, v___x_966_);
v___y_967_ = _res.v0;
v___y_968_ = _res.v1;
}
lean_dec(v_json_950_);
if (v___y_968_ == 0)
{
uint8_t v_tag_969_; 
v_tag_969_ = 0;
struct lean_results_1 _res = {v___y_967_, v_tag_969_};
return _res;
}
else
{
lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___y_972_; uint8_t v___y_973_; 
v___x_970_ = lean_unsigned_to_nat(1u);
v___x_971_ = lean_array_get_borrowed(v___x_957_, v___y_967_, v___x_970_);
lean_inc(v___x_971_);
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v___x_971_);
v___y_972_ = _res.v0;
v___y_973_ = _res.v1;
}
if (v___y_973_ == 0)
{
lean_dec(v___y_967_);
struct lean_results_1 _res = {v___y_972_, v___y_973_};
return _res;
}
else
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v_tag_977_; 
v___x_974_ = lean_unsigned_to_nat(0u);
v___x_975_ = lean_array_get(v___x_957_, v___y_967_, v___x_974_);
lean_dec(v___y_967_);
v___x_976_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v___y_972_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___y_980_; uint8_t v___y_981_; 
lean_dec(v_val_953_);
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_950_, v___x_960_, v___x_978_, v___x_979_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
lean_dec(v_json_950_);
if (v___y_981_ == 0)
{
uint8_t v_tag_982_; 
lean_del_object(v___x_955_);
v_tag_982_ = 0;
struct lean_results_1 _res = {v___y_980_, v_tag_982_};
return _res;
}
else
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___y_985_; uint8_t v___y_986_; 
v___x_983_ = lean_unsigned_to_nat(0u);
v___x_984_ = lean_array_get(v___x_957_, v___y_980_, v___x_983_);
lean_dec(v___y_980_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_984_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
lean_dec(v___x_984_);
if (v___y_986_ == 0)
{
uint8_t v_tag_987_; 
lean_del_object(v___x_955_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v___y_985_, v_tag_987_};
return _res;
}
else
{
lean_object* v___x_989_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set_tag(v___x_955_, 0);
lean_ctor_set(v___x_955_, 0, v___y_985_);
v___x_989_ = v___x_955_;
goto v_reusejp_988_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___y_985_);
v___x_989_ = v_reuseFailAlloc_991_;
goto v_reusejp_988_;
}
v_reusejp_988_:
{
uint8_t v_tag_990_; 
v_tag_990_ = 1;
struct lean_results_1 _res = {v___x_989_, v_tag_990_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___y_994_; uint8_t v___y_995_; 
lean_dec(v_val_953_);
v___x_992_ = lean_unsigned_to_nat(1u);
v___x_993_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Json_parseCtorFields(v_json_950_, v___x_958_, v___x_992_, v___x_993_);
v___y_994_ = _res.v0;
v___y_995_ = _res.v1;
}
lean_dec(v_json_950_);
if (v___y_995_ == 0)
{
uint8_t v_tag_996_; 
lean_del_object(v___x_955_);
v_tag_996_ = 0;
struct lean_results_1 _res = {v___y_994_, v_tag_996_};
return _res;
}
else
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___y_999_; uint8_t v___y_1000_; 
v___x_997_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_array_get(v___x_957_, v___y_994_, v___x_997_);
lean_dec(v___y_994_);
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8(v___x_998_);
v___y_999_ = _res.v0;
v___y_1000_ = _res.v1;
}
if (v___y_1000_ == 0)
{
uint8_t v_tag_1001_; 
lean_del_object(v___x_955_);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___y_999_, v_tag_1001_};
return _res;
}
else
{
lean_object* v___x_1003_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 0, v___y_999_);
v___x_1003_ = v___x_955_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1005_; 
v_reuseFailAlloc_1005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1005_, 0, v___y_999_);
v___x_1003_ = v_reuseFailAlloc_1005_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
uint8_t v_tag_1004_; 
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___x_1003_, v_tag_1004_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_952_; 
lean_dec(v_json_950_);
v___x_952_ = ((lean_object*)(l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_952_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_952_);
lean_dec_ref(v___x_952_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12(size_t v_sz_1007_, size_t v_i_1008_, lean_object* v_bs_1009_){
_start:
{
uint8_t v___x_1010_; 
v___x_1010_ = lean_usize_dec_lt(v_i_1008_, v_sz_1007_);
if (v___x_1010_ == 0)
{
uint8_t v_tag_1011_; 
v_tag_1011_ = 1;
struct lean_results_1 _res = {v_bs_1009_, v_tag_1011_};
return _res;
}
else
{
lean_object* v_v_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v_v_1012_ = lean_array_uget_borrowed(v_bs_1009_, v_i_1008_);
lean_inc(v_v_1012_);
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_v_1012_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
uint8_t v_tag_1015_; 
lean_dec_ref(v_bs_1009_);
v_tag_1015_ = 0;
struct lean_results_1 _res = {v___y_1013_, v_tag_1015_};
return _res;
}
else
{
lean_object* v___x_1016_; lean_object* v_bs_x27_1017_; size_t v___x_1018_; size_t v___x_1019_; lean_object* v___x_1020_; 
v___x_1016_ = lean_unsigned_to_nat(0u);
v_bs_x27_1017_ = lean_array_uset(v_bs_1009_, v_i_1008_, v___x_1016_);
v___x_1018_ = ((size_t)1ULL);
v___x_1019_ = lean_usize_add(v_i_1008_, v___x_1018_);
v___x_1020_ = lean_array_uset(v_bs_x27_1017_, v_i_1008_, v___y_1013_);
v_i_1008_ = v___x_1019_;
v_bs_1009_ = v___x_1020_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8(lean_object* v_x_1023_){
_start:
{
if (lean_obj_tag(v_x_1023_) == 4)
{
lean_object* v_elems_1024_; size_t v_sz_1025_; size_t v___x_1026_; 
v_elems_1024_ = lean_ctor_get(v_x_1023_, 0);
lean_inc_ref(v_elems_1024_);
lean_dec_ref_known(v_x_1023_, 1);
v_sz_1025_ = lean_array_size(v_elems_1024_);
v___x_1026_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12(v_sz_1025_, v___x_1026_, v_elems_1024_);
}
else
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; uint8_t v_tag_1035_; 
v___x_1029_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__0));
v___x_1030_ = lean_unsigned_to_nat(80u);
v___x_1031_ = l_Lean_Json_pretty(v_x_1023_, v___x_1030_);
v___x_1032_ = lean_string_append(v___x_1029_, v___x_1031_);
lean_dec_ref(v___x_1031_);
v___x_1033_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1));
v___x_1034_ = lean_string_append(v___x_1032_, v___x_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___boxed(lean_object* v_x_1036_){
_start:
{
lean_object* v_res_1037_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8(v_x_1036_);
v_res_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1037_, 0, _res.v0);
}
return v_res_1037_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12___boxed(lean_object* v_sz_1038_, lean_object* v_i_1039_, lean_object* v_bs_1040_){
_start:
{
size_t v_sz_boxed_1041_; size_t v_i_boxed_1042_; lean_object* v_res_1043_; 
v_sz_boxed_1041_ = lean_unbox_usize(v_sz_1038_);
lean_dec(v_sz_1038_);
v_i_boxed_1042_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8_spec__12(v_sz_boxed_1041_, v_i_boxed_1042_, v_bs_1040_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
return v_res_1043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4___boxed(lean_object* v_json_1044_){
_start:
{
lean_object* v_res_1045_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_json_1044_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17(size_t v_sz_1046_, size_t v_i_1047_, lean_object* v_bs_1048_){
_start:
{
uint8_t v___x_1049_; 
v___x_1049_ = lean_usize_dec_lt(v_i_1047_, v_sz_1046_);
if (v___x_1049_ == 0)
{
uint8_t v_tag_1050_; 
v_tag_1050_ = 1;
struct lean_results_1 _res = {v_bs_1048_, v_tag_1050_};
return _res;
}
else
{
lean_object* v_v_1051_; lean_object* v___x_1052_; lean_object* v_bs_x27_1053_; size_t v___x_1054_; size_t v___x_1055_; lean_object* v___x_1056_; 
v_v_1051_ = lean_array_uget(v_bs_1048_, v_i_1047_);
v___x_1052_ = lean_unsigned_to_nat(0u);
v_bs_x27_1053_ = lean_array_uset(v_bs_1048_, v_i_1047_, v___x_1052_);
v___x_1054_ = ((size_t)1ULL);
v___x_1055_ = lean_usize_add(v_i_1047_, v___x_1054_);
v___x_1056_ = lean_array_uset(v_bs_x27_1053_, v_i_1047_, v_v_1051_);
v_i_1047_ = v___x_1055_;
v_bs_1048_ = v___x_1056_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17___boxed(lean_object* v_sz_1059_, lean_object* v_i_1060_, lean_object* v_bs_1061_){
_start:
{
size_t v_sz_boxed_1062_; size_t v_i_boxed_1063_; lean_object* v_res_1064_; 
v_sz_boxed_1062_ = lean_unbox_usize(v_sz_1059_);
lean_dec(v_sz_1059_);
v_i_boxed_1063_ = lean_unbox_usize(v_i_1060_);
lean_dec(v_i_1060_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17(v_sz_boxed_1062_, v_i_boxed_1063_, v_bs_1061_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13(lean_object* v_x_1065_){
_start:
{
if (lean_obj_tag(v_x_1065_) == 4)
{
lean_object* v_elems_1066_; size_t v_sz_1067_; size_t v___x_1068_; 
v_elems_1066_ = lean_ctor_get(v_x_1065_, 0);
lean_inc_ref(v_elems_1066_);
lean_dec_ref_known(v_x_1065_, 1);
v_sz_1067_ = lean_array_size(v_elems_1066_);
v___x_1068_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13_spec__17(v_sz_1067_, v___x_1068_, v_elems_1066_);
}
else
{
lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; uint8_t v_tag_1077_; 
v___x_1071_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__0));
v___x_1072_ = lean_unsigned_to_nat(80u);
v___x_1073_ = l_Lean_Json_pretty(v_x_1065_, v___x_1072_);
v___x_1074_ = lean_string_append(v___x_1071_, v___x_1073_);
lean_dec_ref(v___x_1073_);
v___x_1075_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1));
v___x_1076_ = lean_string_append(v___x_1074_, v___x_1075_);
v_tag_1077_ = 0;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13___boxed(lean_object* v_x_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13(v_x_1078_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
return v_res_1079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(lean_object* v_f_1080_, lean_object* v_x_1081_, lean_object* v___y_1082_){
_start:
{
switch(lean_ptr_tag(v_x_1081_))
{
case 0:
{
lean_object* v_a_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1091_; 
lean_dec_ref(v_f_1080_);
v_a_1083_ = lean_ctor_get(v_x_1081_, 0);
v_isSharedCheck_1091_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1085_ = v_x_1081_;
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_a_1083_);
lean_dec(v_x_1081_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1091_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
lean_object* v___x_1088_; 
if (v_isShared_1086_ == 0)
{
v___x_1088_ = v___x_1085_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v_a_1083_);
v___x_1088_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
uint8_t v_tag_1089_; 
v_tag_1089_ = 1;
struct lean_results_1 _res = {v___x_1088_, v_tag_1089_};
return _res;
}
}
}
case 1:
{
lean_object* v_a_1092_; lean_object* v___x_1094_; uint8_t v_isShared_1095_; uint8_t v_isSharedCheck_1105_; 
v_a_1092_ = lean_ctor_get(v_x_1081_, 0);
v_isSharedCheck_1105_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1105_ == 0)
{
v___x_1094_ = v_x_1081_;
v_isShared_1095_ = v_isSharedCheck_1105_;
goto v_resetjp_1093_;
}
else
{
lean_inc(v_a_1092_);
lean_dec(v_x_1081_);
v___x_1094_ = lean_box(0);
v_isShared_1095_ = v_isSharedCheck_1105_;
goto v_resetjp_1093_;
}
v_resetjp_1093_:
{
size_t v_sz_1096_; size_t v___x_1097_; lean_object* v___y_1098_; uint8_t v___y_1099_; 
v_sz_1096_ = lean_array_size(v_a_1092_);
v___x_1097_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg(v_f_1080_, v_sz_1096_, v___x_1097_, v_a_1092_, v___y_1082_);
v___y_1098_ = _res.v0;
v___y_1099_ = _res.v1;
}
if (v___y_1099_ == 0)
{
uint8_t v_tag_1100_; 
lean_del_object(v___x_1094_);
v_tag_1100_ = 0;
struct lean_results_1 _res = {v___y_1098_, v_tag_1100_};
return _res;
}
else
{
lean_object* v___x_1102_; 
if (v_isShared_1095_ == 0)
{
lean_ctor_set(v___x_1094_, 0, v___y_1098_);
v___x_1102_ = v___x_1094_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1104_; 
v_reuseFailAlloc_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1104_, 0, v___y_1098_);
v___x_1102_ = v_reuseFailAlloc_1104_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
uint8_t v_tag_1103_; 
v_tag_1103_ = 1;
struct lean_results_1 _res = {v___x_1102_, v_tag_1103_};
return _res;
}
}
}
}
case 2:
{
lean_object* v_a_1106_; lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1121_; 
v_a_1106_ = lean_ctor_get(v_x_1081_, 0);
v_a_1107_ = lean_ctor_get(v_x_1081_, 1);
v_isSharedCheck_1121_ = !lean_is_exclusive(v_x_1081_);
if (v_isSharedCheck_1121_ == 0)
{
v___x_1109_ = v_x_1081_;
v_isShared_1110_ = v_isSharedCheck_1121_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_inc(v_a_1106_);
lean_dec(v_x_1081_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1121_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v___x_1111_; 
lean_inc_ref(v_f_1080_);
lean_inc_ref(v___y_1082_);
v___x_1111_ = lean_apply_2(v_f_1080_, v_a_1106_, v___y_1082_);
if (lean_ptr_tag(v___x_1111_) == 0)
{
lean_object* v_a_1112_; uint8_t v_tag_1113_; 
lean_del_object(v___x_1109_);
lean_dec_ref(v_a_1107_);
lean_dec_ref(v_f_1080_);
v_a_1112_ = lean_ctor_get(v___x_1111_, 0);
lean_inc(v_a_1112_);
lean_dec_ref_known(v___x_1111_, 1);
v_tag_1113_ = 0;
struct lean_results_1 _res = {v_a_1112_, v_tag_1113_};
return _res;
}
else
{
lean_object* v_a_1114_; lean_object* v___y_1115_; uint8_t v___y_1116_; 
v_a_1114_ = lean_ctor_get(v___x_1111_, 0);
lean_inc(v_a_1114_);
lean_dec_ref_known(v___x_1111_, 1);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v_f_1080_, v_a_1107_, v___y_1082_);
v___y_1115_ = _res.v0;
v___y_1116_ = _res.v1;
}
if (v___y_1116_ == 0)
{
lean_dec(v_a_1114_);
lean_del_object(v___x_1109_);
struct lean_results_1 _res = {v___y_1115_, v___y_1116_};
return _res;
}
else
{
lean_object* v___x_1118_; 
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 1, v___y_1115_);
lean_ctor_set(v___x_1109_, 0, v_a_1114_);
v___x_1118_ = v___x_1109_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_a_1114_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___y_1115_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
uint8_t v_tag_1119_; 
v_tag_1119_ = 1;
struct lean_results_1 _res = {v___x_1118_, v_tag_1119_};
return _res;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg(lean_object* v_f_1122_, size_t v_sz_1123_, size_t v_i_1124_, lean_object* v_bs_1125_, lean_object* v___y_1126_){
_start:
{
uint8_t v___x_1127_; 
v___x_1127_ = lean_usize_dec_lt(v_i_1124_, v_sz_1123_);
if (v___x_1127_ == 0)
{
uint8_t v_tag_1128_; 
lean_dec_ref(v_f_1122_);
v_tag_1128_ = 1;
struct lean_results_1 _res = {v_bs_1125_, v_tag_1128_};
return _res;
}
else
{
lean_object* v_v_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; 
v_v_1129_ = lean_array_uget_borrowed(v_bs_1125_, v_i_1124_);
lean_inc(v_v_1129_);
lean_inc_ref(v_f_1122_);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v_f_1122_, v_v_1129_, v___y_1126_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
if (v___y_1131_ == 0)
{
uint8_t v_tag_1132_; 
lean_dec_ref(v_bs_1125_);
lean_dec_ref(v_f_1122_);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v___y_1130_, v_tag_1132_};
return _res;
}
else
{
lean_object* v___x_1133_; lean_object* v_bs_x27_1134_; size_t v___x_1135_; size_t v___x_1136_; lean_object* v___x_1137_; 
v___x_1133_ = lean_unsigned_to_nat(0u);
v_bs_x27_1134_ = lean_array_uset(v_bs_1125_, v_i_1124_, v___x_1133_);
v___x_1135_ = ((size_t)1ULL);
v___x_1136_ = lean_usize_add(v_i_1124_, v___x_1135_);
v___x_1137_ = lean_array_uset(v_bs_x27_1134_, v_i_1124_, v___y_1130_);
v_i_1124_ = v___x_1136_;
v_bs_1125_ = v___x_1137_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg___boxed(lean_object* v_f_1140_, lean_object* v_sz_1141_, lean_object* v_i_1142_, lean_object* v_bs_1143_, lean_object* v___y_1144_){
_start:
{
size_t v_sz_boxed_1145_; size_t v_i_boxed_1146_; lean_object* v_res_1147_; 
v_sz_boxed_1145_ = lean_unbox_usize(v_sz_1141_);
lean_dec(v_sz_1141_);
v_i_boxed_1146_ = lean_unbox_usize(v_i_1142_);
lean_dec(v_i_1142_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg(v_f_1140_, v_sz_boxed_1145_, v_i_boxed_1146_, v_bs_1143_, v___y_1144_);
v_res_1147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1147_, 0, _res.v0);
}
lean_dec_ref(v___y_1144_);
return v_res_1147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg___boxed(lean_object* v_f_1148_, lean_object* v_x_1149_, lean_object* v___y_1150_){
_start:
{
lean_object* v_res_1151_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v_f_1148_, v_x_1149_, v___y_1150_);
v_res_1151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1151_, 0, _res.v0);
}
lean_dec_ref(v___y_1150_);
return v_res_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7(lean_object* v_j_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___y_1155_; uint8_t v___y_1156_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_29703178____hygCtx___hyg_17_(v_j_1153_);
v___y_1155_ = _res.v0;
v___y_1156_ = _res.v1;
}
if (v___y_1156_ == 0)
{
uint8_t v_tag_1157_; 
v_tag_1157_ = 0;
struct lean_results_1 _res = {v___y_1155_, v_tag_1157_};
return _res;
}
else
{
if (lean_obj_tag(v___y_1155_) == 0)
{
lean_object* v_a_1158_; lean_object* v___x_1160_; uint8_t v_isShared_1161_; uint8_t v_isSharedCheck_1174_; 
v_a_1158_ = lean_ctor_get(v___y_1155_, 0);
v_isSharedCheck_1174_ = !lean_is_exclusive(v___y_1155_);
if (v_isSharedCheck_1174_ == 0)
{
v___x_1160_ = v___y_1155_;
v_isShared_1161_ = v_isSharedCheck_1174_;
goto v_resetjp_1159_;
}
else
{
lean_inc(v_a_1158_);
lean_dec(v___y_1155_);
v___x_1160_ = lean_box(0);
v_isShared_1161_ = v_isSharedCheck_1174_;
goto v_resetjp_1159_;
}
v_resetjp_1159_:
{
lean_object* v___y_1162_; uint8_t v___y_1163_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__13(v_a_1158_);
v___y_1162_ = _res.v0;
v___y_1163_ = _res.v1;
}
if (v___y_1163_ == 0)
{
uint8_t v_tag_1164_; 
lean_del_object(v___x_1160_);
v_tag_1164_ = 0;
struct lean_results_1 _res = {v___y_1162_, v_tag_1164_};
return _res;
}
else
{
size_t v_sz_1165_; size_t v___x_1166_; lean_object* v___y_1167_; uint8_t v___y_1168_; 
v_sz_1165_ = lean_array_size(v___y_1162_);
v___x_1166_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14(v_sz_1165_, v___x_1166_, v___y_1162_, v_a_1154_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
if (v___y_1168_ == 0)
{
uint8_t v_tag_1169_; 
lean_del_object(v___x_1160_);
v_tag_1169_ = 0;
struct lean_results_1 _res = {v___y_1167_, v_tag_1169_};
return _res;
}
else
{
lean_object* v___x_1171_; 
if (v_isShared_1161_ == 0)
{
lean_ctor_set(v___x_1160_, 0, v___y_1167_);
v___x_1171_ = v___x_1160_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1173_; 
v_reuseFailAlloc_1173_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1173_, 0, v___y_1167_);
v___x_1171_ = v_reuseFailAlloc_1173_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
uint8_t v_tag_1172_; 
v_tag_1172_ = 1;
struct lean_results_1 _res = {v___x_1171_, v_tag_1172_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1187_; 
v_a_1175_ = lean_ctor_get(v___y_1155_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___y_1155_);
if (v_isSharedCheck_1187_ == 0)
{
v___x_1177_ = v___y_1155_;
v_isShared_1178_ = v_isSharedCheck_1187_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_a_1175_);
lean_dec(v___y_1155_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1187_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1179_; lean_object* v___y_1180_; uint8_t v___y_1181_; 
v___x_1179_ = ((lean_object*)(l_Lean_Widget_instImpl_00___x40_Lean_Widget_InteractiveDiagnostic_72002168____hygCtx___hyg_13_));
{
struct lean_results_1 _res = l_Lean_Server_instRpcEncodableWithRpcRefOfTypeName_rpcDecode___redArg(v___x_1179_, v_a_1175_, v_a_1154_);
v___y_1180_ = _res.v0;
v___y_1181_ = _res.v1;
}
lean_dec(v_a_1175_);
if (v___y_1181_ == 0)
{
uint8_t v_tag_1182_; 
lean_del_object(v___x_1177_);
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___y_1180_, v_tag_1182_};
return _res;
}
else
{
lean_object* v___x_1184_; 
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 0, v___y_1180_);
v___x_1184_ = v___x_1177_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1186_; 
v_reuseFailAlloc_1186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1186_, 0, v___y_1180_);
v___x_1184_ = v_reuseFailAlloc_1186_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
uint8_t v_tag_1185_; 
v_tag_1185_ = 1;
struct lean_results_1 _res = {v___x_1184_, v_tag_1185_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_(lean_object* v_j_1188_, lean_object* v_a_1189_){
_start:
{
lean_object* v___y_1190_; uint8_t v___y_1191_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_2315129857____hygCtx___hyg_32_(v_j_1188_);
v___y_1190_ = _res.v0;
v___y_1191_ = _res.v1;
}
if (v___y_1191_ == 0)
{
uint8_t v_tag_1192_; 
v_tag_1192_ = 0;
struct lean_results_1 _res = {v___y_1190_, v_tag_1192_};
return _res;
}
else
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed), 2, 0);
switch(lean_obj_tag(v___y_1190_))
{
case 0:
{
lean_object* v_a_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1209_; 
lean_dec_ref(v___x_1193_);
v_a_1194_ = lean_ctor_get(v___y_1190_, 0);
v_isSharedCheck_1209_ = !lean_is_exclusive(v___y_1190_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1196_ = v___y_1190_;
v_isShared_1197_ = v_isSharedCheck_1209_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_a_1194_);
lean_dec(v___y_1190_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1209_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___y_1198_; uint8_t v___y_1199_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_a_1194_);
v___y_1198_ = _res.v0;
v___y_1199_ = _res.v1;
}
if (v___y_1199_ == 0)
{
uint8_t v_tag_1200_; 
lean_del_object(v___x_1196_);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v___y_1198_, v_tag_1200_};
return _res;
}
else
{
lean_object* v___x_1201_; lean_object* v___y_1202_; uint8_t v___y_1203_; 
v___x_1201_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableMsgEmbed_dec___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_));
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v___x_1201_, v___y_1198_, v_a_1189_);
v___y_1202_ = _res.v0;
v___y_1203_ = _res.v1;
}
if (v___y_1203_ == 0)
{
uint8_t v_tag_1204_; 
lean_del_object(v___x_1196_);
v_tag_1204_ = 0;
struct lean_results_1 _res = {v___y_1202_, v_tag_1204_};
return _res;
}
else
{
lean_object* v___x_1206_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___y_1202_);
v___x_1206_ = v___x_1196_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___y_1202_);
v___x_1206_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
uint8_t v_tag_1207_; 
v_tag_1207_ = 1;
struct lean_results_1 _res = {v___x_1206_, v_tag_1207_};
return _res;
}
}
}
}
}
case 1:
{
lean_object* v_a_1210_; lean_object* v___x_1212_; uint8_t v_isShared_1213_; uint8_t v_isSharedCheck_1221_; 
lean_dec_ref(v___x_1193_);
v_a_1210_ = lean_ctor_get(v___y_1190_, 0);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___y_1190_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1212_ = v___y_1190_;
v_isShared_1213_ = v_isSharedCheck_1221_;
goto v_resetjp_1211_;
}
else
{
lean_inc(v_a_1210_);
lean_dec(v___y_1190_);
v___x_1212_ = lean_box(0);
v_isShared_1213_ = v_isSharedCheck_1221_;
goto v_resetjp_1211_;
}
v_resetjp_1211_:
{
lean_object* v___y_1214_; uint8_t v___y_1215_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableInteractiveGoal_dec_00___x40_Lean_Widget_InteractiveGoal_3114798910____hygCtx___hyg_1_(v_a_1210_, v_a_1189_);
v___y_1214_ = _res.v0;
v___y_1215_ = _res.v1;
}
lean_dec(v_a_1210_);
if (v___y_1215_ == 0)
{
uint8_t v_tag_1216_; 
lean_del_object(v___x_1212_);
v_tag_1216_ = 0;
struct lean_results_1 _res = {v___y_1214_, v_tag_1216_};
return _res;
}
else
{
lean_object* v___x_1218_; 
if (v_isShared_1213_ == 0)
{
lean_ctor_set(v___x_1212_, 0, v___y_1214_);
v___x_1218_ = v___x_1212_;
goto v_reusejp_1217_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v___y_1214_);
v___x_1218_ = v_reuseFailAlloc_1220_;
goto v_reusejp_1217_;
}
v_reusejp_1217_:
{
uint8_t v_tag_1219_; 
v_tag_1219_ = 1;
struct lean_results_1 _res = {v___x_1218_, v_tag_1219_};
return _res;
}
}
}
}
case 2:
{
lean_object* v_wi_1222_; lean_object* v_alt_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1240_; 
v_wi_1222_ = lean_ctor_get(v___y_1190_, 0);
v_alt_1223_ = lean_ctor_get(v___y_1190_, 1);
v_isSharedCheck_1240_ = !lean_is_exclusive(v___y_1190_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1225_ = v___y_1190_;
v_isShared_1226_ = v_isSharedCheck_1240_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_alt_1223_);
lean_inc(v_wi_1222_);
lean_dec(v___y_1190_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1240_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___y_1227_; uint8_t v___y_1228_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableWidgetInstance_dec___redArg_00___x40_Lean_Widget_Types_2243429567____hygCtx___hyg_1_(v_wi_1222_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
lean_dec(v_wi_1222_);
if (v___y_1228_ == 0)
{
uint8_t v_tag_1229_; 
lean_del_object(v___x_1225_);
lean_dec(v_alt_1223_);
lean_dec_ref(v___x_1193_);
v_tag_1229_ = 0;
struct lean_results_1 _res = {v___y_1227_, v_tag_1229_};
return _res;
}
else
{
lean_object* v___y_1230_; uint8_t v___y_1231_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_alt_1223_);
v___y_1230_ = _res.v0;
v___y_1231_ = _res.v1;
}
if (v___y_1231_ == 0)
{
uint8_t v_tag_1232_; 
lean_dec(v___y_1227_);
lean_del_object(v___x_1225_);
lean_dec_ref(v___x_1193_);
v_tag_1232_ = 0;
struct lean_results_1 _res = {v___y_1230_, v_tag_1232_};
return _res;
}
else
{
lean_object* v___y_1233_; uint8_t v___y_1234_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v___x_1193_, v___y_1230_, v_a_1189_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
if (v___y_1234_ == 0)
{
uint8_t v_tag_1235_; 
lean_dec(v___y_1227_);
lean_del_object(v___x_1225_);
v_tag_1235_ = 0;
struct lean_results_1 _res = {v___y_1233_, v_tag_1235_};
return _res;
}
else
{
lean_object* v___x_1237_; 
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v___y_1233_);
lean_ctor_set(v___x_1225_, 0, v___y_1227_);
v___x_1237_ = v___x_1225_;
goto v_reusejp_1236_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v___y_1227_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v___y_1233_);
v___x_1237_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1236_;
}
v_reusejp_1236_:
{
uint8_t v_tag_1238_; 
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___x_1237_, v_tag_1238_};
return _res;
}
}
}
}
}
}
case 3:
{
lean_object* v_indent_1241_; lean_object* v_cls_1242_; lean_object* v_msg_1243_; lean_object* v_collapsed_1244_; lean_object* v_children_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v_indent_1241_ = lean_ctor_get(v___y_1190_, 0);
lean_inc(v_indent_1241_);
v_cls_1242_ = lean_ctor_get(v___y_1190_, 1);
lean_inc(v_cls_1242_);
v_msg_1243_ = lean_ctor_get(v___y_1190_, 2);
lean_inc(v_msg_1243_);
v_collapsed_1244_ = lean_ctor_get(v___y_1190_, 3);
lean_inc(v_collapsed_1244_);
v_children_1245_ = lean_ctor_get(v___y_1190_, 4);
lean_inc(v_children_1245_);
lean_dec_ref_known(v___y_1190_, 5);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_indent_1241_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
lean_dec(v_indent_1241_);
if (v___y_1247_ == 0)
{
uint8_t v_tag_1248_; 
lean_dec(v_children_1245_);
lean_dec(v_collapsed_1244_);
lean_dec(v_msg_1243_);
lean_dec(v_cls_1242_);
lean_dec_ref(v___x_1193_);
v_tag_1248_ = 0;
struct lean_results_1 _res = {v___y_1246_, v_tag_1248_};
return _res;
}
else
{
lean_object* v___y_1249_; uint8_t v___y_1250_; 
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_cls_1242_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
uint8_t v_tag_1251_; 
lean_dec(v___y_1246_);
lean_dec(v_children_1245_);
lean_dec(v_collapsed_1244_);
lean_dec(v_msg_1243_);
lean_dec_ref(v___x_1193_);
v_tag_1251_ = 0;
struct lean_results_1 _res = {v___y_1249_, v_tag_1251_};
return _res;
}
else
{
lean_object* v___y_1252_; uint8_t v___y_1253_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_msg_1243_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
uint8_t v_tag_1254_; 
lean_dec(v___y_1249_);
lean_dec(v___y_1246_);
lean_dec(v_children_1245_);
lean_dec(v_collapsed_1244_);
lean_dec_ref(v___x_1193_);
v_tag_1254_ = 0;
struct lean_results_1 _res = {v___y_1252_, v_tag_1254_};
return _res;
}
else
{
lean_object* v___y_1255_; uint8_t v___y_1256_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v___x_1193_, v___y_1252_, v_a_1189_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
uint8_t v_tag_1257_; 
lean_dec(v___y_1249_);
lean_dec(v___y_1246_);
lean_dec(v_children_1245_);
lean_dec(v_collapsed_1244_);
v_tag_1257_ = 0;
struct lean_results_1 _res = {v___y_1255_, v_tag_1257_};
return _res;
}
else
{
lean_object* v___y_1258_; uint8_t v___y_1259_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_collapsed_1244_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
lean_dec(v_collapsed_1244_);
if (v___y_1259_ == 0)
{
uint8_t v_tag_1260_; 
lean_dec(v___y_1255_);
lean_dec(v___y_1249_);
lean_dec(v___y_1246_);
lean_dec(v_children_1245_);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___y_1258_, v_tag_1260_};
return _res;
}
else
{
lean_object* v___y_1261_; uint8_t v___y_1262_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7(v_children_1245_, v_a_1189_);
v___y_1261_ = _res.v0;
v___y_1262_ = _res.v1;
}
if (v___y_1262_ == 0)
{
uint8_t v_tag_1263_; 
lean_dec(v___y_1258_);
lean_dec(v___y_1255_);
lean_dec(v___y_1249_);
lean_dec(v___y_1246_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___y_1261_, v_tag_1263_};
return _res;
}
else
{
lean_object* v___x_1264_; uint8_t v___x_1265_; uint8_t v_tag_1266_; 
v___x_1264_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v___x_1264_, 0, v___y_1246_);
lean_ctor_set(v___x_1264_, 1, v___y_1249_);
lean_ctor_set(v___x_1264_, 2, v___y_1255_);
lean_ctor_set(v___x_1264_, 3, v___y_1261_);
v___x_1265_ = lean_unbox(v___y_1258_);
lean_dec(v___y_1258_);
lean_ctor_set_uint8(v___x_1264_, sizeof(void*)*4, v___x_1265_);
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___x_1264_, v_tag_1266_};
return _res;
}
}
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed(lean_object* v_j_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1_(v_j_1267_, v_a_1268_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec_ref(v_a_1268_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14(size_t v_sz_1270_, size_t v_i_1271_, lean_object* v_bs_1272_, lean_object* v___y_1273_){
_start:
{
uint8_t v___x_1274_; 
v___x_1274_ = lean_usize_dec_lt(v_i_1271_, v_sz_1270_);
if (v___x_1274_ == 0)
{
uint8_t v_tag_1275_; 
v_tag_1275_ = 1;
struct lean_results_1 _res = {v_bs_1272_, v_tag_1275_};
return _res;
}
else
{
lean_object* v_v_1276_; lean_object* v___y_1277_; uint8_t v___y_1278_; 
v_v_1276_ = lean_array_uget_borrowed(v_bs_1272_, v_i_1271_);
lean_inc(v_v_1276_);
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4(v_v_1276_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
if (v___y_1278_ == 0)
{
uint8_t v_tag_1279_; 
lean_dec_ref(v_bs_1272_);
v_tag_1279_ = 0;
struct lean_results_1 _res = {v___y_1277_, v_tag_1279_};
return _res;
}
else
{
lean_object* v___x_1280_; lean_object* v___y_1281_; uint8_t v___y_1282_; 
v___x_1280_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1____boxed), 2, 0);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v___x_1280_, v___y_1277_, v___y_1273_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
uint8_t v_tag_1283_; 
lean_dec_ref(v_bs_1272_);
v_tag_1283_ = 0;
struct lean_results_1 _res = {v___y_1281_, v_tag_1283_};
return _res;
}
else
{
lean_object* v___x_1284_; lean_object* v_bs_x27_1285_; size_t v___x_1286_; size_t v___x_1287_; lean_object* v___x_1288_; 
v___x_1284_ = lean_unsigned_to_nat(0u);
v_bs_x27_1285_ = lean_array_uset(v_bs_1272_, v_i_1271_, v___x_1284_);
v___x_1286_ = ((size_t)1ULL);
v___x_1287_ = lean_usize_add(v_i_1271_, v___x_1286_);
v___x_1288_ = lean_array_uset(v_bs_x27_1285_, v_i_1271_, v___y_1281_);
v_i_1271_ = v___x_1287_;
v_bs_1272_ = v___x_1288_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14___boxed(lean_object* v_sz_1291_, lean_object* v_i_1292_, lean_object* v_bs_1293_, lean_object* v___y_1294_){
_start:
{
size_t v_sz_boxed_1295_; size_t v_i_boxed_1296_; lean_object* v_res_1297_; 
v_sz_boxed_1295_ = lean_unbox_usize(v_sz_1291_);
lean_dec(v_sz_1291_);
v_i_boxed_1296_ = lean_unbox_usize(v_i_1292_);
lean_dec(v_i_1292_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7_spec__14(v_sz_boxed_1295_, v_i_boxed_1296_, v_bs_1293_, v___y_1294_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec_ref(v___y_1294_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7___boxed(lean_object* v_j_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableStrictOrLazy_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2157017296____hygCtx___hyg_1____at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__7(v_j_1298_, v_a_1299_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec_ref(v_a_1299_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0(lean_object* v_00_u03b1_1301_, lean_object* v_00_u03b2_1302_, lean_object* v_f_1303_, lean_object* v_x_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0___redArg(v_f_1303_, v_x_1304_, v___y_1305_);
return v___x_1306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5(lean_object* v_00_u03b1_1307_, lean_object* v_00_u03b2_1308_, lean_object* v_f_1309_, lean_object* v_x_1310_, lean_object* v___y_1311_){
_start:
{
return l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___redArg(v_f_1309_, v_x_1310_, v___y_1311_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5___boxed(lean_object* v_00_u03b1_1314_, lean_object* v_00_u03b2_1315_, lean_object* v_f_1316_, lean_object* v_x_1317_, lean_object* v___y_1318_){
_start:
{
lean_object* v_res_1319_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5(v_00_u03b1_1314_, v_00_u03b2_1315_, v_f_1316_, v_x_1317_, v___y_1318_);
v_res_1319_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1319_, 0, _res.v0);
}
lean_dec_ref(v___y_1318_);
return v_res_1319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0(lean_object* v_00_u03b1_1320_, lean_object* v_00_u03b2_1321_, lean_object* v_f_1322_, size_t v_sz_1323_, size_t v_i_1324_, lean_object* v_bs_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v___x_1327_; 
v___x_1327_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___redArg(v_f_1322_, v_sz_1323_, v_i_1324_, v_bs_1325_, v___y_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0___boxed(lean_object* v_00_u03b1_1328_, lean_object* v_00_u03b2_1329_, lean_object* v_f_1330_, lean_object* v_sz_1331_, lean_object* v_i_1332_, lean_object* v_bs_1333_, lean_object* v___y_1334_){
_start:
{
size_t v_sz_boxed_1335_; size_t v_i_boxed_1336_; lean_object* v_res_1337_; 
v_sz_boxed_1335_ = lean_unbox_usize(v_sz_1331_);
lean_dec(v_sz_1331_);
v_i_boxed_1336_ = lean_unbox_usize(v_i_1332_);
lean_dec(v_i_1332_);
v_res_1337_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_enc_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__0_spec__0(v_00_u03b1_1328_, v_00_u03b2_1329_, v_f_1330_, v_sz_boxed_1335_, v_i_boxed_1336_, v_bs_1333_, v___y_1334_);
return v_res_1337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10(lean_object* v_00_u03b1_1338_, lean_object* v_00_u03b2_1339_, lean_object* v_f_1340_, size_t v_sz_1341_, size_t v_i_1342_, lean_object* v_bs_1343_, lean_object* v___y_1344_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___redArg(v_f_1340_, v_sz_1341_, v_i_1342_, v_bs_1343_, v___y_1344_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10___boxed(lean_object* v_00_u03b1_1347_, lean_object* v_00_u03b2_1348_, lean_object* v_f_1349_, lean_object* v_sz_1350_, lean_object* v_i_1351_, lean_object* v_bs_1352_, lean_object* v___y_1353_){
_start:
{
size_t v_sz_boxed_1354_; size_t v_i_boxed_1355_; lean_object* v_res_1356_; 
v_sz_boxed_1354_ = lean_unbox_usize(v_sz_1350_);
lean_dec(v_sz_1350_);
v_i_boxed_1355_ = lean_unbox_usize(v_i_1351_);
lean_dec(v_i_1351_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_mapM___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__5_spec__10(v_00_u03b1_1347_, v_00_u03b2_1348_, v_f_1349_, v_sz_boxed_1354_, v_i_boxed_1355_, v_bs_1352_, v___y_1353_);
v_res_1356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1356_, 0, _res.v0);
}
lean_dec_ref(v___y_1353_);
return v_res_1356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0(lean_object* v_j_1370_, lean_object* v_k_1371_){
_start:
{
lean_object* v___x_1372_; uint8_t v_tag_1373_; 
v___x_1372_ = l_Lean_Json_getObjValD(v_j_1370_, v_k_1371_);
v_tag_1373_ = 1;
struct lean_results_1 _res = {v___x_1372_, v_tag_1373_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0___boxed(lean_object* v_j_1374_, lean_object* v_k_1375_){
_start:
{
lean_object* v_res_1376_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0(v_j_1374_, v_k_1375_);
v_res_1376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1376_, 0, _res.v0);
}
lean_dec_ref(v_k_1375_);
lean_dec(v_j_1374_);
return v_res_1376_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1(lean_object* v_x_1379_){
_start:
{
if (lean_obj_tag(v_x_1379_) == 0)
{
lean_object* v___x_1380_; 
v___x_1380_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1380_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1380_);
lean_dec_ref(v___x_1380_);
return _res;
}
else
{
lean_object* v___x_1381_; uint8_t v_tag_1382_; 
v___x_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1381_, 0, v_x_1379_);
v_tag_1382_ = 1;
struct lean_results_1 _res = {v___x_1381_, v_tag_1382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1___boxed(lean_object* v_x_1383_){
_start:
{
lean_object* v_res_1384_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1(v_x_1383_);
v_res_1384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1384_, 0, _res.v0);
}
return v_res_1384_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(lean_object* v_j_1385_, lean_object* v_k_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_Lean_Json_getObjValD(v_j_1385_, v_k_1386_);
return l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1_spec__1(v___x_1387_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1___boxed(lean_object* v_j_1390_, lean_object* v_k_1391_){
_start:
{
lean_object* v_res_1392_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_j_1390_, v_k_1391_);
v_res_1392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1392_, 0, _res.v0);
}
lean_dec_ref(v_k_1391_);
lean_dec(v_j_1390_);
return v_res_1392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_(lean_object* v_json_1404_){
_start:
{
lean_object* v___x_1405_; lean_object* v___y_1406_; uint8_t v___y_1407_; lean_object* v___x_1408_; lean_object* v___y_1409_; uint8_t v___y_1410_; lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; lean_object* v___x_1414_; lean_object* v___y_1415_; uint8_t v___y_1416_; lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; lean_object* v___x_1423_; lean_object* v___y_1424_; uint8_t v___y_1425_; lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; lean_object* v___x_1432_; lean_object* v___y_1433_; uint8_t v___y_1434_; lean_object* v___x_1435_; lean_object* v___y_1436_; uint8_t v___y_1437_; lean_object* v___x_1438_; uint8_t v_tag_1439_; 
v___x_1405_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0(v_json_1404_, v___x_1405_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
v___x_1408_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1408_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
v___x_1411_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1411_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
v___x_1414_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1414_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
v___x_1417_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1417_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
v___x_1420_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1420_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
v___x_1423_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__0(v_json_1404_, v___x_1423_);
v___y_1424_ = _res.v0;
v___y_1425_ = _res.v1;
}
v___x_1426_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1426_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
v___x_1429_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1429_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
v___x_1432_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1432_);
v___y_1433_ = _res.v0;
v___y_1434_ = _res.v1;
}
v___x_1435_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29__spec__1(v_json_1404_, v___x_1435_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
v___x_1438_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1438_, 0, v___y_1406_);
lean_ctor_set(v___x_1438_, 1, v___y_1409_);
lean_ctor_set(v___x_1438_, 2, v___y_1412_);
lean_ctor_set(v___x_1438_, 3, v___y_1415_);
lean_ctor_set(v___x_1438_, 4, v___y_1418_);
lean_ctor_set(v___x_1438_, 5, v___y_1421_);
lean_ctor_set(v___x_1438_, 6, v___y_1424_);
lean_ctor_set(v___x_1438_, 7, v___y_1427_);
lean_ctor_set(v___x_1438_, 8, v___y_1430_);
lean_ctor_set(v___x_1438_, 9, v___y_1433_);
lean_ctor_set(v___x_1438_, 10, v___y_1436_);
v_tag_1439_ = 1;
struct lean_results_1 _res = {v___x_1438_, v_tag_1439_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29____boxed(lean_object* v_json_1440_){
_start:
{
lean_object* v_res_1441_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_(v_json_1440_);
v_res_1441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1441_, 0, _res.v0);
}
lean_dec(v_json_1440_);
return v_res_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(lean_object* v_k_1444_, lean_object* v_x_1445_){
_start:
{
if (!lean_is_scalar(v_x_1445_))
{
lean_object* v_val_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; 
v_val_1447_ = lean_ctor_get(v_x_1445_, 0);
lean_inc(v_val_1447_);
v___x_1448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1448_, 0, v_k_1444_);
lean_ctor_set(v___x_1448_, 1, v_val_1447_);
v___x_1449_ = lean_box(0);
v___x_1450_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
return v___x_1450_;
}
else
{
lean_object* v___x_1446_; 
lean_dec_ref(v_k_1444_);
v___x_1446_ = lean_box(0);
return v___x_1446_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0___boxed(lean_object* v_k_1451_, lean_object* v_x_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v_k_1451_, v_x_1452_);
lean_dec(v_x_1452_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__1(lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
if (!lean_is_scalar(v_a_1454_))
{
lean_object* v_head_1457_; lean_object* v_tail_1458_; lean_object* v___x_1459_; 
v_head_1457_ = lean_ctor_get(v_a_1454_, 0);
lean_inc(v_head_1457_);
v_tail_1458_ = lean_ctor_get(v_a_1454_, 1);
lean_inc(v_tail_1458_);
lean_dec_ref_known(v_a_1454_, 2);
v___x_1459_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1455_, v_head_1457_);
v_a_1454_ = v_tail_1458_;
v_a_1455_ = v___x_1459_;
goto _start;
}
else
{
lean_object* v___x_1456_; 
v___x_1456_ = lean_array_to_list(v_a_1455_);
return v___x_1456_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_(lean_object* v_x_1463_){
_start:
{
lean_object* v_range_1464_; lean_object* v_fullRange_x3f_1465_; lean_object* v_severity_x3f_1466_; lean_object* v_isSilent_x3f_1467_; lean_object* v_code_x3f_1468_; lean_object* v_source_x3f_1469_; lean_object* v_message_1470_; lean_object* v_tags_x3f_1471_; lean_object* v_leanTags_x3f_1472_; lean_object* v_relatedInformation_x3f_1473_; lean_object* v_data_x3f_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v_range_1464_ = lean_ctor_get(v_x_1463_, 0);
v_fullRange_x3f_1465_ = lean_ctor_get(v_x_1463_, 1);
v_severity_x3f_1466_ = lean_ctor_get(v_x_1463_, 2);
v_isSilent_x3f_1467_ = lean_ctor_get(v_x_1463_, 3);
v_code_x3f_1468_ = lean_ctor_get(v_x_1463_, 4);
v_source_x3f_1469_ = lean_ctor_get(v_x_1463_, 5);
v_message_1470_ = lean_ctor_get(v_x_1463_, 6);
v_tags_x3f_1471_ = lean_ctor_get(v_x_1463_, 7);
v_leanTags_x3f_1472_ = lean_ctor_get(v_x_1463_, 8);
v_relatedInformation_x3f_1473_ = lean_ctor_get(v_x_1463_, 9);
v_data_x3f_1474_ = lean_ctor_get(v_x_1463_, 10);
v___x_1475_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
lean_inc(v_range_1464_);
v___x_1476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1476_, 0, v___x_1475_);
lean_ctor_set(v___x_1476_, 1, v_range_1464_);
v___x_1477_ = lean_box(0);
v___x_1478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1480_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1479_, v_fullRange_x3f_1465_);
v___x_1481_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1482_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1481_, v_severity_x3f_1466_);
v___x_1483_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1484_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1483_, v_isSilent_x3f_1467_);
v___x_1485_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1486_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1485_, v_code_x3f_1468_);
v___x_1487_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1488_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1487_, v_source_x3f_1469_);
v___x_1489_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
lean_inc(v_message_1470_);
v___x_1490_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1489_);
lean_ctor_set(v___x_1490_, 1, v_message_1470_);
v___x_1491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1490_);
lean_ctor_set(v___x_1491_, 1, v___x_1477_);
v___x_1492_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1493_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1492_, v_tags_x3f_1471_);
v___x_1494_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1495_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1494_, v_leanTags_x3f_1472_);
v___x_1496_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1497_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1496_, v_relatedInformation_x3f_1473_);
v___x_1498_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_));
v___x_1499_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__0(v___x_1498_, v_data_x3f_1474_);
v___x_1500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
lean_ctor_set(v___x_1500_, 1, v___x_1477_);
v___x_1501_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1501_, 0, v___x_1497_);
lean_ctor_set(v___x_1501_, 1, v___x_1500_);
v___x_1502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1495_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1493_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
v___x_1504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1491_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1505_, 0, v___x_1488_);
lean_ctor_set(v___x_1505_, 1, v___x_1504_);
v___x_1506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1486_);
lean_ctor_set(v___x_1506_, 1, v___x_1505_);
v___x_1507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1507_, 0, v___x_1484_);
lean_ctor_set(v___x_1507_, 1, v___x_1506_);
v___x_1508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1482_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
v___x_1509_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1509_, 0, v___x_1480_);
lean_ctor_set(v___x_1509_, 1, v___x_1508_);
v___x_1510_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1510_, 0, v___x_1478_);
lean_ctor_set(v___x_1510_, 1, v___x_1509_);
v___x_1511_ = ((lean_object*)(l_Lean_Widget_instToJsonRpcEncodablePacket_toJson___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_));
v___x_1512_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51__spec__1(v___x_1510_, v___x_1511_);
v___x_1513_ = l_Lean_Json_mkObj(v___x_1512_);
lean_dec(v___x_1512_);
return v___x_1513_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51____boxed(lean_object* v_x_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_(v_x_1514_);
lean_dec_ref(v_x_1514_);
return v_res_1515_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1518_ = lean_unsigned_to_nat(1u);
v___x_1519_ = l_Lean_JsonNumber_fromNat(v___x_1518_);
return v___x_1519_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; 
v___x_1520_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1521_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1520_);
return v___x_1521_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; 
v___x_1522_ = lean_unsigned_to_nat(2u);
v___x_1523_ = l_Lean_JsonNumber_fromNat(v___x_1522_);
return v___x_1523_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1524_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1525_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1524_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(uint8_t v_a_1526_, lean_object* v___y_1527_){
_start:
{
if (v_a_1526_ == 0)
{
lean_object* v___x_1528_; lean_object* v___x_1529_; 
v___x_1528_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
lean_ctor_set(v___x_1529_, 1, v___y_1527_);
return v___x_1529_;
}
else
{
lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1530_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
lean_ctor_set(v___x_1531_, 1, v___y_1527_);
return v___x_1531_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v_a_1532_, lean_object* v___y_1533_){
_start:
{
uint8_t v_a_boxed_1534_; lean_object* v_res_1535_; 
v_a_boxed_1534_ = lean_unbox(v_a_1532_);
v_res_1535_ = l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_a_boxed_1534_, v___y_1533_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v_a_1536_, lean_object* v___y_1537_){
_start:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1538_ = l_Lean_Lsp_instToJsonDiagnosticRelatedInformation_toJson(v_a_1536_);
v___x_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v___y_1537_);
return v___x_1539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(uint8_t v_a_1540_, lean_object* v___y_1541_){
_start:
{
if (v_a_1540_ == 0)
{
lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1542_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1542_);
lean_ctor_set(v___x_1543_, 1, v___y_1541_);
return v___x_1543_;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1545_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
lean_ctor_set(v___x_1545_, 1, v___y_1541_);
return v___x_1545_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v_a_1546_, lean_object* v___y_1547_){
_start:
{
uint8_t v_a_boxed_1548_; lean_object* v_res_1549_; 
v_a_boxed_1548_ = lean_unbox(v_a_1546_);
v_res_1549_ = l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_a_boxed_1548_, v___y_1547_);
return v_res_1549_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1599_ = lean_unsigned_to_nat(3u);
v___x_1600_ = l_Lean_JsonNumber_fromNat(v___x_1599_);
return v___x_1600_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__24_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1602_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
return v___x_1602_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1603_; lean_object* v___x_1604_; 
v___x_1603_ = lean_unsigned_to_nat(4u);
v___x_1604_ = l_Lean_JsonNumber_fromNat(v___x_1603_);
return v___x_1604_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__26_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1606_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
return v___x_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v_inst_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
lean_object* v_range_1610_; lean_object* v_fullRange_x3f_1611_; lean_object* v_severity_x3f_1612_; lean_object* v_isSilent_x3f_1613_; lean_object* v_code_x3f_1614_; lean_object* v_source_x3f_1615_; lean_object* v_message_1616_; lean_object* v_tags_x3f_1617_; lean_object* v_leanTags_x3f_1618_; lean_object* v_relatedInformation_x3f_1619_; lean_object* v_data_x3f_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1815_; 
v_range_1610_ = lean_ctor_get(v_a_1608_, 0);
v_fullRange_x3f_1611_ = lean_ctor_get(v_a_1608_, 1);
v_severity_x3f_1612_ = lean_ctor_get(v_a_1608_, 2);
v_isSilent_x3f_1613_ = lean_ctor_get(v_a_1608_, 3);
v_code_x3f_1614_ = lean_ctor_get(v_a_1608_, 4);
v_source_x3f_1615_ = lean_ctor_get(v_a_1608_, 5);
v_message_1616_ = lean_ctor_get(v_a_1608_, 6);
v_tags_x3f_1617_ = lean_ctor_get(v_a_1608_, 7);
v_leanTags_x3f_1618_ = lean_ctor_get(v_a_1608_, 8);
v_relatedInformation_x3f_1619_ = lean_ctor_get(v_a_1608_, 9);
v_data_x3f_1620_ = lean_ctor_get(v_a_1608_, 10);
v_isSharedCheck_1815_ = !lean_is_exclusive(v_a_1608_);
if (v_isSharedCheck_1815_ == 0)
{
v___x_1622_ = v_a_1608_;
v_isShared_1623_ = v_isSharedCheck_1815_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_data_x3f_1620_);
lean_inc(v_relatedInformation_x3f_1619_);
lean_inc(v_leanTags_x3f_1618_);
lean_inc(v_tags_x3f_1617_);
lean_inc(v_message_1616_);
lean_inc(v_source_x3f_1615_);
lean_inc(v_code_x3f_1614_);
lean_inc(v_isSilent_x3f_1613_);
lean_inc(v_severity_x3f_1612_);
lean_inc(v_fullRange_x3f_1611_);
lean_inc(v_range_1610_);
lean_dec(v_a_1608_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1815_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___f_1624_; lean_object* v___f_1625_; lean_object* v___f_1626_; lean_object* v___x_1627_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v_fst_1637_; lean_object* v_snd_1638_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1647_; lean_object* v___y_1648_; lean_object* v___y_1649_; lean_object* v___y_1650_; lean_object* v___y_1651_; lean_object* v_fst_1652_; lean_object* v_snd_1653_; lean_object* v___y_1673_; lean_object* v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v_fst_1679_; lean_object* v_snd_1680_; lean_object* v___y_1700_; lean_object* v___y_1701_; lean_object* v___y_1702_; lean_object* v___y_1703_; lean_object* v_fst_1704_; lean_object* v_snd_1705_; lean_object* v___y_1729_; lean_object* v___y_1730_; lean_object* v___y_1731_; lean_object* v_fst_1732_; lean_object* v_snd_1733_; lean_object* v___y_1745_; lean_object* v___y_1746_; lean_object* v___y_1747_; lean_object* v_fst_1748_; lean_object* v_snd_1749_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v_fst_1754_; lean_object* v_snd_1755_; lean_object* v___y_1776_; lean_object* v_fst_1777_; lean_object* v_snd_1778_; lean_object* v___y_1791_; lean_object* v_fst_1792_; lean_object* v_snd_1793_; lean_object* v_fst_1796_; lean_object* v_snd_1797_; 
v___f_1624_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___f_1625_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___f_1626_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_1627_ = l_Lean_Lsp_instToJsonRange_toJson(v_range_1610_);
if (!lean_is_scalar(v_fullRange_x3f_1611_))
{
lean_object* v_val_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1814_; 
v_val_1806_ = lean_ctor_get(v_fullRange_x3f_1611_, 0);
v_isSharedCheck_1814_ = !lean_is_exclusive(v_fullRange_x3f_1611_);
if (v_isSharedCheck_1814_ == 0)
{
v___x_1808_ = v_fullRange_x3f_1611_;
v_isShared_1809_ = v_isSharedCheck_1814_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_val_1806_);
lean_dec(v_fullRange_x3f_1611_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1814_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v___x_1810_; lean_object* v___x_1812_; 
v___x_1810_ = l_Lean_Lsp_instToJsonRange_toJson(v_val_1806_);
if (v_isShared_1809_ == 0)
{
lean_ctor_set(v___x_1808_, 0, v___x_1810_);
v___x_1812_ = v___x_1808_;
goto v_reusejp_1811_;
}
else
{
lean_object* v_reuseFailAlloc_1813_; 
v_reuseFailAlloc_1813_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1813_, 0, v___x_1810_);
v___x_1812_ = v_reuseFailAlloc_1813_;
goto v_reusejp_1811_;
}
v_reusejp_1811_:
{
v_fst_1796_ = v___x_1812_;
v_snd_1797_ = v_a_1609_;
goto v___jp_1795_;
}
}
}
else
{
lean_object* v___x_1805_; 
v___x_1805_ = lean_box(0);
v_fst_1796_ = v___x_1805_;
v_snd_1797_ = v_a_1609_;
goto v___jp_1795_;
}
v___jp_1628_:
{
lean_object* v___x_1640_; 
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 9, v_fst_1637_);
lean_ctor_set(v___x_1622_, 8, v___y_1636_);
lean_ctor_set(v___x_1622_, 7, v___y_1634_);
lean_ctor_set(v___x_1622_, 6, v___y_1629_);
lean_ctor_set(v___x_1622_, 5, v___y_1633_);
lean_ctor_set(v___x_1622_, 4, v___y_1630_);
lean_ctor_set(v___x_1622_, 3, v___y_1635_);
lean_ctor_set(v___x_1622_, 2, v___y_1632_);
lean_ctor_set(v___x_1622_, 1, v___y_1631_);
lean_ctor_set(v___x_1622_, 0, v___x_1627_);
v___x_1640_ = v___x_1622_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v___y_1631_);
lean_ctor_set(v_reuseFailAlloc_1643_, 2, v___y_1632_);
lean_ctor_set(v_reuseFailAlloc_1643_, 3, v___y_1635_);
lean_ctor_set(v_reuseFailAlloc_1643_, 4, v___y_1630_);
lean_ctor_set(v_reuseFailAlloc_1643_, 5, v___y_1633_);
lean_ctor_set(v_reuseFailAlloc_1643_, 6, v___y_1629_);
lean_ctor_set(v_reuseFailAlloc_1643_, 7, v___y_1634_);
lean_ctor_set(v_reuseFailAlloc_1643_, 8, v___y_1636_);
lean_ctor_set(v_reuseFailAlloc_1643_, 9, v_fst_1637_);
lean_ctor_set(v_reuseFailAlloc_1643_, 10, v_data_x3f_1620_);
v___x_1640_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_51_(v___x_1640_);
lean_dec_ref(v___x_1640_);
v___x_1642_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1641_);
lean_ctor_set(v___x_1642_, 1, v_snd_1638_);
return v___x_1642_;
}
}
v___jp_1644_:
{
lean_object* v___x_1654_; 
v___x_1654_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
if (!lean_is_scalar(v_relatedInformation_x3f_1619_))
{
lean_object* v_val_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1671_; 
v_val_1656_ = lean_ctor_get(v_relatedInformation_x3f_1619_, 0);
v_isSharedCheck_1671_ = !lean_is_exclusive(v_relatedInformation_x3f_1619_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1658_ = v_relatedInformation_x3f_1619_;
v_isShared_1659_ = v_isSharedCheck_1671_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_val_1656_);
lean_dec(v_relatedInformation_x3f_1619_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1671_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
size_t v_sz_1660_; size_t v___x_1661_; lean_object* v___x_4046__overap_1662_; lean_object* v___x_1663_; lean_object* v_fst_1664_; lean_object* v_snd_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1669_; 
v_sz_1660_ = lean_array_size(v_val_1656_);
v___x_1661_ = ((size_t)0ULL);
v___x_4046__overap_1662_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1654_, v___f_1625_, v_sz_1660_, v___x_1661_, v_val_1656_);
v___x_1663_ = lean_apply_1(v___x_4046__overap_1662_, v_snd_1653_);
v_fst_1664_ = lean_ctor_get(v___x_1663_, 0);
lean_inc(v_fst_1664_);
v_snd_1665_ = lean_ctor_get(v___x_1663_, 1);
lean_inc(v_snd_1665_);
lean_dec_ref(v___x_1663_);
v___x_1666_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_1667_ = l_Lean_Array_toJson___redArg(v___x_1666_, v_fst_1664_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 0, v___x_1667_);
v___x_1669_ = v___x_1658_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v___x_1667_);
v___x_1669_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
v___y_1629_ = v___y_1645_;
v___y_1630_ = v___y_1646_;
v___y_1631_ = v___y_1647_;
v___y_1632_ = v___y_1648_;
v___y_1633_ = v___y_1649_;
v___y_1634_ = v___y_1650_;
v___y_1635_ = v___y_1651_;
v___y_1636_ = v_fst_1652_;
v_fst_1637_ = v___x_1669_;
v_snd_1638_ = v_snd_1665_;
goto v___jp_1628_;
}
}
}
else
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_box(0);
v___y_1629_ = v___y_1645_;
v___y_1630_ = v___y_1646_;
v___y_1631_ = v___y_1647_;
v___y_1632_ = v___y_1648_;
v___y_1633_ = v___y_1649_;
v___y_1634_ = v___y_1650_;
v___y_1635_ = v___y_1651_;
v___y_1636_ = v_fst_1652_;
v_fst_1637_ = v___x_1655_;
v_snd_1638_ = v_snd_1653_;
goto v___jp_1628_;
}
}
v___jp_1672_:
{
lean_object* v___x_1681_; 
v___x_1681_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
if (!lean_is_scalar(v_leanTags_x3f_1618_))
{
lean_object* v_val_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1698_; 
v_val_1683_ = lean_ctor_get(v_leanTags_x3f_1618_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_leanTags_x3f_1618_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1685_ = v_leanTags_x3f_1618_;
v_isShared_1686_ = v_isSharedCheck_1698_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_val_1683_);
lean_dec(v_leanTags_x3f_1618_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1698_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
size_t v_sz_1687_; size_t v___x_1688_; lean_object* v___x_4070__overap_1689_; lean_object* v___x_1690_; lean_object* v_fst_1691_; lean_object* v_snd_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1696_; 
v_sz_1687_ = lean_array_size(v_val_1683_);
v___x_1688_ = ((size_t)0ULL);
v___x_4070__overap_1689_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1681_, v___f_1624_, v_sz_1687_, v___x_1688_, v_val_1683_);
v___x_1690_ = lean_apply_1(v___x_4070__overap_1689_, v_snd_1680_);
v_fst_1691_ = lean_ctor_get(v___x_1690_, 0);
lean_inc(v_fst_1691_);
v_snd_1692_ = lean_ctor_get(v___x_1690_, 1);
lean_inc(v_snd_1692_);
lean_dec_ref(v___x_1690_);
v___x_1693_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_1694_ = l_Lean_Array_toJson___redArg(v___x_1693_, v_fst_1691_);
if (v_isShared_1686_ == 0)
{
lean_ctor_set(v___x_1685_, 0, v___x_1694_);
v___x_1696_ = v___x_1685_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v___x_1694_);
v___x_1696_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
v___y_1645_ = v___y_1673_;
v___y_1646_ = v___y_1674_;
v___y_1647_ = v___y_1675_;
v___y_1648_ = v___y_1676_;
v___y_1649_ = v___y_1677_;
v___y_1650_ = v_fst_1679_;
v___y_1651_ = v___y_1678_;
v_fst_1652_ = v___x_1696_;
v_snd_1653_ = v_snd_1692_;
goto v___jp_1644_;
}
}
}
else
{
lean_object* v___x_1682_; 
v___x_1682_ = lean_box(0);
v___y_1645_ = v___y_1673_;
v___y_1646_ = v___y_1674_;
v___y_1647_ = v___y_1675_;
v___y_1648_ = v___y_1676_;
v___y_1649_ = v___y_1677_;
v___y_1650_ = v_fst_1679_;
v___y_1651_ = v___y_1678_;
v_fst_1652_ = v___x_1682_;
v_snd_1653_ = v_snd_1680_;
goto v___jp_1644_;
}
}
v___jp_1699_:
{
lean_object* v_rpcEncode_1706_; lean_object* v___x_1707_; lean_object* v_fst_1708_; lean_object* v_snd_1709_; lean_object* v___x_1710_; 
v_rpcEncode_1706_ = lean_ctor_get(v_inst_1607_, 0);
lean_inc_ref(v_rpcEncode_1706_);
lean_dec_ref(v_inst_1607_);
v___x_1707_ = lean_apply_2(v_rpcEncode_1706_, v_message_1616_, v_snd_1705_);
v_fst_1708_ = lean_ctor_get(v___x_1707_, 0);
lean_inc(v_fst_1708_);
v_snd_1709_ = lean_ctor_get(v___x_1707_, 1);
lean_inc(v_snd_1709_);
lean_dec_ref(v___x_1707_);
v___x_1710_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__22_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
if (!lean_is_scalar(v_tags_x3f_1617_))
{
lean_object* v_val_1712_; lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1727_; 
v_val_1712_ = lean_ctor_get(v_tags_x3f_1617_, 0);
v_isSharedCheck_1727_ = !lean_is_exclusive(v_tags_x3f_1617_);
if (v_isSharedCheck_1727_ == 0)
{
v___x_1714_ = v_tags_x3f_1617_;
v_isShared_1715_ = v_isSharedCheck_1727_;
goto v_resetjp_1713_;
}
else
{
lean_inc(v_val_1712_);
lean_dec(v_tags_x3f_1617_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1727_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
size_t v_sz_1716_; size_t v___x_1717_; lean_object* v___x_4094__overap_1718_; lean_object* v___x_1719_; lean_object* v_fst_1720_; lean_object* v_snd_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1725_; 
v_sz_1716_ = lean_array_size(v_val_1712_);
v___x_1717_ = ((size_t)0ULL);
v___x_4094__overap_1718_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1710_, v___f_1626_, v_sz_1716_, v___x_1717_, v_val_1712_);
v___x_1719_ = lean_apply_1(v___x_4094__overap_1718_, v_snd_1709_);
v_fst_1720_ = lean_ctor_get(v___x_1719_, 0);
lean_inc(v_fst_1720_);
v_snd_1721_ = lean_ctor_get(v___x_1719_, 1);
lean_inc(v_snd_1721_);
lean_dec_ref(v___x_1719_);
v___x_1722_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__23_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_1723_ = l_Lean_Array_toJson___redArg(v___x_1722_, v_fst_1720_);
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1723_);
v___x_1725_ = v___x_1714_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v___x_1723_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
v___y_1673_ = v_fst_1708_;
v___y_1674_ = v___y_1700_;
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1702_;
v___y_1677_ = v_fst_1704_;
v___y_1678_ = v___y_1703_;
v_fst_1679_ = v___x_1725_;
v_snd_1680_ = v_snd_1721_;
goto v___jp_1672_;
}
}
}
else
{
lean_object* v___x_1711_; 
v___x_1711_ = lean_box(0);
v___y_1673_ = v_fst_1708_;
v___y_1674_ = v___y_1700_;
v___y_1675_ = v___y_1701_;
v___y_1676_ = v___y_1702_;
v___y_1677_ = v_fst_1704_;
v___y_1678_ = v___y_1703_;
v_fst_1679_ = v___x_1711_;
v_snd_1680_ = v_snd_1709_;
goto v___jp_1672_;
}
}
v___jp_1728_:
{
if (!lean_is_scalar(v_source_x3f_1615_))
{
lean_object* v_val_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1743_; 
v_val_1735_ = lean_ctor_get(v_source_x3f_1615_, 0);
v_isSharedCheck_1743_ = !lean_is_exclusive(v_source_x3f_1615_);
if (v_isSharedCheck_1743_ == 0)
{
v___x_1737_ = v_source_x3f_1615_;
v_isShared_1738_ = v_isSharedCheck_1743_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_val_1735_);
lean_dec(v_source_x3f_1615_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1743_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
lean_object* v___x_1739_; lean_object* v___x_1741_; 
v___x_1739_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1739_, 0, v_val_1735_);
if (v_isShared_1738_ == 0)
{
lean_ctor_set(v___x_1737_, 0, v___x_1739_);
v___x_1741_ = v___x_1737_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1742_; 
v_reuseFailAlloc_1742_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1742_, 0, v___x_1739_);
v___x_1741_ = v_reuseFailAlloc_1742_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
v___y_1700_ = v_fst_1732_;
v___y_1701_ = v___y_1729_;
v___y_1702_ = v___y_1730_;
v___y_1703_ = v___y_1731_;
v_fst_1704_ = v___x_1741_;
v_snd_1705_ = v_snd_1733_;
goto v___jp_1699_;
}
}
}
else
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_box(0);
v___y_1700_ = v_fst_1732_;
v___y_1701_ = v___y_1729_;
v___y_1702_ = v___y_1730_;
v___y_1703_ = v___y_1731_;
v_fst_1704_ = v___x_1734_;
v_snd_1705_ = v_snd_1733_;
goto v___jp_1699_;
}
}
v___jp_1744_:
{
lean_object* v___x_1750_; 
v___x_1750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1750_, 0, v_fst_1748_);
v___y_1729_ = v___y_1745_;
v___y_1730_ = v___y_1746_;
v___y_1731_ = v___y_1747_;
v_fst_1732_ = v___x_1750_;
v_snd_1733_ = v_snd_1749_;
goto v___jp_1728_;
}
v___jp_1751_:
{
if (!lean_is_scalar(v_code_x3f_1614_))
{
lean_object* v_val_1757_; 
v_val_1757_ = lean_ctor_get(v_code_x3f_1614_, 0);
lean_inc(v_val_1757_);
lean_dec_ref_known(v_code_x3f_1614_, 1);
if (lean_obj_tag(v_val_1757_) == 0)
{
lean_object* v_i_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1766_; 
v_i_1758_ = lean_ctor_get(v_val_1757_, 0);
v_isSharedCheck_1766_ = !lean_is_exclusive(v_val_1757_);
if (v_isSharedCheck_1766_ == 0)
{
v___x_1760_ = v_val_1757_;
v_isShared_1761_ = v_isSharedCheck_1766_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_i_1758_);
lean_dec(v_val_1757_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1766_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1762_; lean_object* v___x_1764_; 
v___x_1762_ = l_Lean_JsonNumber_fromInt(v_i_1758_);
if (v_isShared_1761_ == 0)
{
lean_ctor_set_tag(v___x_1760_, 2);
lean_ctor_set(v___x_1760_, 0, v___x_1762_);
v___x_1764_ = v___x_1760_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v___x_1762_);
v___x_1764_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
v___y_1745_ = v___y_1752_;
v___y_1746_ = v___y_1753_;
v___y_1747_ = v_fst_1754_;
v_fst_1748_ = v___x_1764_;
v_snd_1749_ = v_snd_1755_;
goto v___jp_1744_;
}
}
}
else
{
lean_object* v_s_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1774_; 
v_s_1767_ = lean_ctor_get(v_val_1757_, 0);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_val_1757_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1769_ = v_val_1757_;
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_s_1767_);
lean_dec(v_val_1757_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1774_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set_tag(v___x_1769_, 3);
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v_s_1767_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
v___y_1745_ = v___y_1752_;
v___y_1746_ = v___y_1753_;
v___y_1747_ = v_fst_1754_;
v_fst_1748_ = v___x_1772_;
v_snd_1749_ = v_snd_1755_;
goto v___jp_1744_;
}
}
}
}
else
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_box(0);
v___y_1729_ = v___y_1752_;
v___y_1730_ = v___y_1753_;
v___y_1731_ = v_fst_1754_;
v_fst_1732_ = v___x_1756_;
v_snd_1733_ = v_snd_1755_;
goto v___jp_1728_;
}
}
v___jp_1775_:
{
if (!lean_is_scalar(v_isSilent_x3f_1613_))
{
lean_object* v_val_1780_; lean_object* v___x_1782_; uint8_t v_isShared_1783_; uint8_t v_isSharedCheck_1789_; 
v_val_1780_ = lean_ctor_get(v_isSilent_x3f_1613_, 0);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_isSilent_x3f_1613_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1782_ = v_isSilent_x3f_1613_;
v_isShared_1783_ = v_isSharedCheck_1789_;
goto v_resetjp_1781_;
}
else
{
lean_inc(v_val_1780_);
lean_dec(v_isSilent_x3f_1613_);
v___x_1782_ = lean_box(0);
v_isShared_1783_ = v_isSharedCheck_1789_;
goto v_resetjp_1781_;
}
v_resetjp_1781_:
{
lean_object* v___x_1784_; uint8_t v___x_1785_; lean_object* v___x_1787_; 
v___x_1784_ = lean_alloc_ctor(1, 0, 1);
v___x_1785_ = lean_unbox(v_val_1780_);
lean_dec(v_val_1780_);
lean_ctor_set_uint8(v___x_1784_, 0, v___x_1785_);
if (v_isShared_1783_ == 0)
{
lean_ctor_set(v___x_1782_, 0, v___x_1784_);
v___x_1787_ = v___x_1782_;
goto v_reusejp_1786_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v___x_1784_);
v___x_1787_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1786_;
}
v_reusejp_1786_:
{
v___y_1752_ = v___y_1776_;
v___y_1753_ = v_fst_1777_;
v_fst_1754_ = v___x_1787_;
v_snd_1755_ = v_snd_1778_;
goto v___jp_1751_;
}
}
}
else
{
lean_object* v___x_1779_; 
v___x_1779_ = lean_box(0);
v___y_1752_ = v___y_1776_;
v___y_1753_ = v_fst_1777_;
v_fst_1754_ = v___x_1779_;
v_snd_1755_ = v_snd_1778_;
goto v___jp_1751_;
}
}
v___jp_1790_:
{
lean_object* v___x_1794_; 
lean_inc(v_fst_1792_);
v___x_1794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1794_, 0, v_fst_1792_);
v___y_1776_ = v___y_1791_;
v_fst_1777_ = v___x_1794_;
v_snd_1778_ = v_snd_1793_;
goto v___jp_1775_;
}
v___jp_1795_:
{
if (!lean_is_scalar(v_severity_x3f_1612_))
{
lean_object* v_val_1799_; uint8_t v___x_1800_; 
v_val_1799_ = lean_ctor_get(v_severity_x3f_1612_, 0);
lean_inc(v_val_1799_);
lean_dec_ref_known(v_severity_x3f_1612_, 1);
v___x_1800_ = lean_unbox(v_val_1799_);
lean_dec(v_val_1799_);
switch(v___x_1800_)
{
case 0:
{
lean_object* v___x_1801_; 
v___x_1801_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___y_1791_ = v_fst_1796_;
v_fst_1792_ = v___x_1801_;
v_snd_1793_ = v_snd_1797_;
goto v___jp_1790_;
}
case 1:
{
lean_object* v___x_1802_; 
v___x_1802_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___lam__0___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___y_1791_ = v_fst_1796_;
v_fst_1792_ = v___x_1802_;
v_snd_1793_ = v_snd_1797_;
goto v___jp_1790_;
}
case 2:
{
lean_object* v___x_1803_; 
v___x_1803_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__25_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___y_1791_ = v_fst_1796_;
v_fst_1792_ = v___x_1803_;
v_snd_1793_ = v_snd_1797_;
goto v___jp_1790_;
}
case 3:
{
lean_object* v___x_1804_; 
v___x_1804_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__27_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___y_1791_ = v_fst_1796_;
v_fst_1792_ = v___x_1804_;
v_snd_1793_ = v_snd_1797_;
goto v___jp_1790_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_1798_; 
v___x_1798_ = lean_box(0);
v___y_1776_ = v_fst_1796_;
v_fst_1777_ = v___x_1798_;
v_snd_1778_ = v_snd_1797_;
goto v___jp_1775_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v_00_u03b1_1816_, lean_object* v_inst_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_){
_start:
{
lean_object* v___x_1820_; 
v___x_1820_ = l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_inst_1817_, v_a_1818_, v_a_1819_);
return v___x_1820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v___x_1821_, lean_object* v___x_1822_, lean_object* v_j_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_4533__overap_1826_; lean_object* v___x_1827_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonDiagnosticRelatedInformation_fromJson(v_j_1823_);
v___x_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1825_, 0, _res.v0);
}
v___x_4533__overap_1826_ = l_MonadExcept_ofExcept___redArg(v___x_1821_, v___x_1822_, v___x_1825_);
lean_inc_ref(v___y_1824_);
v___x_1827_ = lean_apply_1(v___x_4533__overap_1826_, v___y_1824_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v___x_1828_, lean_object* v___x_1829_, lean_object* v_j_1830_, lean_object* v___y_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v___x_1828_, v___x_1829_, v_j_1830_, v___y_1831_);
lean_dec_ref(v___y_1831_);
lean_dec(v_j_1830_);
return v_res_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v___x_1842_, lean_object* v___x_1843_, lean_object* v_j_1844_, lean_object* v___y_1845_){
_start:
{
lean_object* v___y_1850_; uint8_t v___y_1851_; 
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_j_1844_);
v___y_1850_ = _res.v0;
v___y_1851_ = _res.v1;
}
if (v___y_1851_ == 1)
{
lean_object* v___x_1852_; uint8_t v___x_1853_; 
v___x_1852_ = lean_unsigned_to_nat(1u);
v___x_1853_ = lean_nat_dec_eq(v___y_1850_, v___x_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; uint8_t v___x_1855_; 
v___x_1854_ = lean_unsigned_to_nat(2u);
v___x_1855_ = lean_nat_dec_eq(v___y_1850_, v___x_1854_);
lean_dec(v___y_1850_);
if (v___x_1855_ == 0)
{
goto v___jp_1846_;
}
else
{
lean_object* v___x_1856_; lean_object* v___x_4549__overap_1857_; lean_object* v___x_1858_; 
v___x_1856_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4549__overap_1857_ = l_MonadExcept_ofExcept___redArg(v___x_1842_, v___x_1843_, v___x_1856_);
lean_inc_ref(v___y_1845_);
v___x_1858_ = lean_apply_1(v___x_4549__overap_1857_, v___y_1845_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1858_);
lean_dec_ref(v___x_1858_);
return _res;
}
}
else
{
lean_object* v___x_1859_; lean_object* v___x_4552__overap_1860_; lean_object* v___x_1861_; 
lean_dec(v___y_1850_);
v___x_1859_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4552__overap_1860_ = l_MonadExcept_ofExcept___redArg(v___x_1842_, v___x_1843_, v___x_1859_);
lean_inc_ref(v___y_1845_);
v___x_1861_ = lean_apply_1(v___x_4552__overap_1860_, v___y_1845_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1861_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1861_);
lean_dec_ref(v___x_1861_);
return _res;
}
}
else
{
lean_dec(v___y_1850_);
goto v___jp_1846_;
}
v___jp_1846_:
{
lean_object* v___x_1847_; lean_object* v___x_4540__overap_1848_; lean_object* v___x_1849_; 
v___x_1847_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4540__overap_1848_ = l_MonadExcept_ofExcept___redArg(v___x_1842_, v___x_1843_, v___x_1847_);
lean_inc_ref(v___y_1845_);
v___x_1849_ = lean_apply_1(v___x_4540__overap_1848_, v___y_1845_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1849_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1849_);
lean_dec_ref(v___x_1849_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v___x_1862_, lean_object* v___x_1863_, lean_object* v_j_1864_, lean_object* v___y_1865_){
_start:
{
lean_object* v_res_1866_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v___x_1862_, v___x_1863_, v_j_1864_, v___y_1865_);
v_res_1866_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1866_, 0, _res.v0);
}
lean_dec_ref(v___y_1865_);
lean_dec(v_j_1864_);
return v_res_1866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v___x_1876_, lean_object* v___x_1877_, lean_object* v_j_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v___y_1884_; uint8_t v___y_1885_; 
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_j_1878_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 1)
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = lean_unsigned_to_nat(1u);
v___x_1887_ = lean_nat_dec_eq(v___y_1884_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; uint8_t v___x_1889_; 
v___x_1888_ = lean_unsigned_to_nat(2u);
v___x_1889_ = lean_nat_dec_eq(v___y_1884_, v___x_1888_);
lean_dec(v___y_1884_);
if (v___x_1889_ == 0)
{
goto v___jp_1880_;
}
else
{
lean_object* v___x_1890_; lean_object* v___x_4568__overap_1891_; lean_object* v___x_1892_; 
v___x_1890_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4568__overap_1891_ = l_MonadExcept_ofExcept___redArg(v___x_1876_, v___x_1877_, v___x_1890_);
lean_inc_ref(v___y_1879_);
v___x_1892_ = lean_apply_1(v___x_4568__overap_1891_, v___y_1879_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1892_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1892_);
lean_dec_ref(v___x_1892_);
return _res;
}
}
else
{
lean_object* v___x_1893_; lean_object* v___x_4571__overap_1894_; lean_object* v___x_1895_; 
lean_dec(v___y_1884_);
v___x_1893_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4571__overap_1894_ = l_MonadExcept_ofExcept___redArg(v___x_1876_, v___x_1877_, v___x_1893_);
lean_inc_ref(v___y_1879_);
v___x_1895_ = lean_apply_1(v___x_4571__overap_1894_, v___y_1879_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1895_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1895_);
lean_dec_ref(v___x_1895_);
return _res;
}
}
else
{
lean_dec(v___y_1884_);
goto v___jp_1880_;
}
v___jp_1880_:
{
lean_object* v___x_1881_; lean_object* v___x_4559__overap_1882_; lean_object* v___x_1883_; 
v___x_1881_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_4559__overap_1882_ = l_MonadExcept_ofExcept___redArg(v___x_1876_, v___x_1877_, v___x_1881_);
lean_inc_ref(v___y_1879_);
v___x_1883_ = lean_apply_1(v___x_4559__overap_1882_, v___y_1879_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1883_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1883_);
lean_dec_ref(v___x_1883_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v___x_1896_, lean_object* v___x_1897_, lean_object* v_j_1898_, lean_object* v___y_1899_){
_start:
{
lean_object* v_res_1900_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v___x_1896_, v___x_1897_, v_j_1898_, v___y_1899_);
v_res_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1900_, 0, _res.v0);
}
lean_dec_ref(v___y_1899_);
lean_dec(v_j_1898_);
return v_res_1900_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1901_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_1902_ = l_ReaderT_instMonad___redArg(v___x_1901_);
return v___x_1902_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___f_1904_; 
v___x_1903_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1904_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_1904_, 0, v___x_1903_);
return v___f_1904_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___f_1906_; 
v___x_1905_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1906_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__4), 5, 1);
lean_closure_set(v___f_1906_, 0, v___x_1905_);
return v___f_1906_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1907_; lean_object* v___f_1908_; 
v___x_1907_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1908_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__7), 5, 1);
lean_closure_set(v___f_1908_, 0, v___x_1907_);
return v___f_1908_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1909_; lean_object* v___f_1910_; 
v___x_1909_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1910_ = lean_alloc_closure((void*)(l_ExceptT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_1910_, 0, v___x_1909_);
return v___f_1910_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1911_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1912_ = lean_alloc_closure((void*)(l_ExceptT_map), 7, 3);
lean_closure_set(v___x_1912_, 0, lean_box(0));
lean_closure_set(v___x_1912_, 1, lean_box(0));
lean_closure_set(v___x_1912_, 2, v___x_1911_);
return v___x_1912_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___f_1913_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1914_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__5_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1914_);
lean_ctor_set(v___x_1915_, 1, v___f_1913_);
return v___x_1915_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1916_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1917_ = lean_alloc_closure((void*)(l_ExceptT_pure), 5, 3);
lean_closure_set(v___x_1917_, 0, lean_box(0));
lean_closure_set(v___x_1917_, 1, lean_box(0));
lean_closure_set(v___x_1917_, 2, v___x_1916_);
return v___x_1917_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___f_1918_; lean_object* v___f_1919_; lean_object* v___f_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; 
v___f_1918_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__4_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1919_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__3_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___f_1920_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1921_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__7_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1922_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__6_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1923_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
lean_ctor_set(v___x_1923_, 1, v___x_1921_);
lean_ctor_set(v___x_1923_, 2, v___f_1920_);
lean_ctor_set(v___x_1923_, 3, v___f_1919_);
lean_ctor_set(v___x_1923_, 4, v___f_1918_);
return v___x_1923_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; 
v___x_1924_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1925_ = lean_alloc_closure((void*)(l_ExceptT_bind), 7, 3);
lean_closure_set(v___x_1925_, 0, lean_box(0));
lean_closure_set(v___x_1925_, 1, lean_box(0));
lean_closure_set(v___x_1925_, 2, v___x_1924_);
return v___x_1925_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; 
v___x_1926_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__9_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1927_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__8_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1928_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1928_, 0, v___x_1927_);
lean_ctor_set(v___x_1928_, 1, v___x_1926_);
return v___x_1928_;
}
}
static lean_object* _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1929_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1930_ = lean_alloc_closure((void*)(l_ExceptT_tryCatch), 6, 3);
lean_closure_set(v___x_1930_, 0, lean_box(0));
lean_closure_set(v___x_1930_, 1, lean_box(0));
lean_closure_set(v___x_1930_, 2, v___x_1929_);
return v___x_1930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v_inst_1946_, lean_object* v_j_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v___y_1949_; uint8_t v___y_1950_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_InteractiveDiagnostic_3833933514____hygCtx___hyg_29_(v_j_1947_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
uint8_t v_tag_1951_; 
lean_dec_ref(v_inst_1946_);
v_tag_1951_ = 0;
struct lean_results_1 _res = {v___y_1949_, v_tag_1951_};
return _res;
}
else
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v_toApplicative_1954_; lean_object* v_toPure_1955_; lean_object* v___f_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v_range_1960_; lean_object* v_fullRange_x3f_1961_; lean_object* v_severity_x3f_1962_; lean_object* v_isSilent_x3f_1963_; lean_object* v_code_x3f_1964_; lean_object* v_source_x3f_1965_; lean_object* v_message_1966_; lean_object* v_tags_x3f_1967_; lean_object* v_leanTags_x3f_1968_; lean_object* v_relatedInformation_x3f_1969_; lean_object* v_data_x3f_1970_; lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_2303_; 
v___x_1952_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1953_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__10_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v_toApplicative_1954_ = lean_ctor_get(v___x_1952_, 0);
v_toPure_1955_ = lean_ctor_get(v_toApplicative_1954_, 1);
lean_inc(v_toPure_1955_);
v___f_1956_ = lean_alloc_closure((void*)(l_instMonadExceptOfExceptTOfMonad___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1956_, 0, v_toPure_1955_);
v___x_1957_ = lean_obj_once(&l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_, &l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2__once, _init_l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__11_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_);
v___x_1958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1958_, 0, v___f_1956_);
lean_ctor_set(v___x_1958_, 1, v___x_1957_);
v___x_1959_ = l_instMonadExceptOfMonadExceptOf___redArg(v___x_1958_);
v_range_1960_ = lean_ctor_get(v___y_1949_, 0);
v_fullRange_x3f_1961_ = lean_ctor_get(v___y_1949_, 1);
v_severity_x3f_1962_ = lean_ctor_get(v___y_1949_, 2);
v_isSilent_x3f_1963_ = lean_ctor_get(v___y_1949_, 3);
v_code_x3f_1964_ = lean_ctor_get(v___y_1949_, 4);
v_source_x3f_1965_ = lean_ctor_get(v___y_1949_, 5);
v_message_1966_ = lean_ctor_get(v___y_1949_, 6);
v_tags_x3f_1967_ = lean_ctor_get(v___y_1949_, 7);
v_leanTags_x3f_1968_ = lean_ctor_get(v___y_1949_, 8);
v_relatedInformation_x3f_1969_ = lean_ctor_get(v___y_1949_, 9);
v_data_x3f_1970_ = lean_ctor_get(v___y_1949_, 10);
v_isSharedCheck_2303_ = !lean_is_exclusive(v___y_1949_);
if (v_isSharedCheck_2303_ == 0)
{
v___x_1972_ = v___y_1949_;
v_isShared_1973_ = v_isSharedCheck_2303_;
goto v_resetjp_1971_;
}
else
{
lean_inc(v_data_x3f_1970_);
lean_inc(v_relatedInformation_x3f_1969_);
lean_inc(v_leanTags_x3f_1968_);
lean_inc(v_tags_x3f_1967_);
lean_inc(v_message_1966_);
lean_inc(v_source_x3f_1965_);
lean_inc(v_code_x3f_1964_);
lean_inc(v_isSilent_x3f_1963_);
lean_inc(v_severity_x3f_1962_);
lean_inc(v_fullRange_x3f_1961_);
lean_inc(v_range_1960_);
lean_dec(v___y_1949_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_2303_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v___x_1974_; lean_object* v___x_4419__overap_1975_; lean_object* v___x_1976_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v_range_1960_);
v___x_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1974_, 0, _res.v0);
}
lean_dec(v_range_1960_);
lean_inc_ref(v___x_1959_);
v___x_4419__overap_1975_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_1974_);
lean_inc_ref(v_a_1948_);
v___x_1976_ = lean_apply_1(v___x_4419__overap_1975_, v_a_1948_);
if (lean_obj_tag(v___x_1976_) == 0)
{
lean_object* v_a_1977_; uint8_t v_tag_1978_; 
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec(v_source_x3f_1965_);
lean_dec(v_code_x3f_1964_);
lean_dec(v_isSilent_x3f_1963_);
lean_dec(v_severity_x3f_1962_);
lean_dec(v_fullRange_x3f_1961_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_1977_ = lean_ctor_get(v___x_1976_, 0);
lean_inc(v_a_1977_);
lean_dec_ref_known(v___x_1976_, 1);
v_tag_1978_ = 0;
struct lean_results_1 _res = {v_a_1977_, v_tag_1978_};
return _res;
}
else
{
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_2302_; 
v_a_1979_ = lean_ctor_get(v___x_1976_, 0);
v_isSharedCheck_2302_ = !lean_is_exclusive(v___x_1976_);
if (v_isSharedCheck_2302_ == 0)
{
v___x_1981_ = v___x_1976_;
v_isShared_1982_ = v_isSharedCheck_2302_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1976_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_2302_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___y_1984_; lean_object* v___y_1985_; lean_object* v___y_1986_; lean_object* v___y_1987_; lean_object* v___y_1988_; lean_object* v___y_1989_; lean_object* v___y_1990_; lean_object* v___y_1991_; lean_object* v___y_1992_; lean_object* v_____do__lift_1993_; lean_object* v___y_1999_; lean_object* v___y_2000_; lean_object* v___y_2001_; lean_object* v___y_2002_; lean_object* v___y_2003_; lean_object* v___y_2004_; lean_object* v___y_2005_; lean_object* v___y_2006_; lean_object* v_____do__lift_2007_; lean_object* v___y_2008_; lean_object* v___f_2025_; lean_object* v___y_2027_; lean_object* v___y_2028_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v_____do__lift_2034_; lean_object* v___y_2035_; lean_object* v___f_2056_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v___y_2063_; lean_object* v_____do__lift_2064_; lean_object* v___y_2065_; lean_object* v___f_2086_; lean_object* v___y_2088_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v_____do__lift_2092_; lean_object* v___y_2093_; lean_object* v___y_2121_; lean_object* v___y_2122_; lean_object* v___y_2123_; lean_object* v_____do__lift_2124_; lean_object* v___y_2125_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2146_; lean_object* v___y_2158_; lean_object* v___y_2159_; lean_object* v___y_2160_; lean_object* v___y_2161_; lean_object* v_j_2162_; lean_object* v___y_2173_; lean_object* v___y_2174_; lean_object* v_____do__lift_2175_; lean_object* v___y_2176_; lean_object* v___y_2215_; lean_object* v_____do__lift_2216_; lean_object* v___y_2217_; lean_object* v___y_2234_; lean_object* v___y_2235_; lean_object* v___y_2236_; lean_object* v___y_2248_; lean_object* v___y_2249_; lean_object* v___y_2250_; lean_object* v_____do__lift_2261_; lean_object* v___y_2262_; 
lean_inc_ref_n(v___x_1959_, 3);
v___f_2025_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__0_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed), 4, 2);
lean_closure_set(v___f_2025_, 0, v___x_1953_);
lean_closure_set(v___f_2025_, 1, v___x_1959_);
v___f_2056_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__1_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed), 4, 2);
lean_closure_set(v___f_2056_, 0, v___x_1953_);
lean_closure_set(v___f_2056_, 1, v___x_1959_);
v___f_2086_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___lam__2_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed), 4, 2);
lean_closure_set(v___f_2086_, 0, v___x_1953_);
lean_closure_set(v___f_2086_, 1, v___x_1959_);
if (!lean_is_scalar(v_fullRange_x3f_1961_))
{
lean_object* v_val_2288_; lean_object* v___x_2290_; uint8_t v_isShared_2291_; uint8_t v_isSharedCheck_2301_; 
v_val_2288_ = lean_ctor_get(v_fullRange_x3f_1961_, 0);
v_isSharedCheck_2301_ = !lean_is_exclusive(v_fullRange_x3f_1961_);
if (v_isSharedCheck_2301_ == 0)
{
v___x_2290_ = v_fullRange_x3f_1961_;
v_isShared_2291_ = v_isSharedCheck_2301_;
goto v_resetjp_2289_;
}
else
{
lean_inc(v_val_2288_);
lean_dec(v_fullRange_x3f_1961_);
v___x_2290_ = lean_box(0);
v_isShared_2291_ = v_isSharedCheck_2301_;
goto v_resetjp_2289_;
}
v_resetjp_2289_:
{
lean_object* v___x_2292_; lean_object* v___x_4472__overap_2293_; lean_object* v___x_2294_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v_val_2288_);
v___x_2292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2292_, 0, _res.v0);
}
lean_dec(v_val_2288_);
lean_inc_ref(v___x_1959_);
v___x_4472__overap_2293_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2292_);
lean_inc_ref(v_a_1948_);
v___x_2294_ = lean_apply_1(v___x_4472__overap_2293_, v_a_1948_);
if (lean_obj_tag(v___x_2294_) == 0)
{
lean_object* v_a_2295_; uint8_t v_tag_2296_; 
lean_del_object(v___x_2290_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec(v_source_x3f_1965_);
lean_dec(v_code_x3f_1964_);
lean_dec(v_isSilent_x3f_1963_);
lean_dec(v_severity_x3f_1962_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_2295_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_a_2295_);
lean_dec_ref_known(v___x_2294_, 1);
v_tag_2296_ = 0;
struct lean_results_1 _res = {v_a_2295_, v_tag_2296_};
return _res;
}
else
{
lean_object* v_a_2297_; lean_object* v___x_2299_; 
v_a_2297_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_a_2297_);
lean_dec_ref_known(v___x_2294_, 1);
if (v_isShared_2291_ == 0)
{
lean_ctor_set(v___x_2290_, 0, v_a_2297_);
v___x_2299_ = v___x_2290_;
goto v_reusejp_2298_;
}
else
{
lean_object* v_reuseFailAlloc_2300_; 
v_reuseFailAlloc_2300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2300_, 0, v_a_2297_);
v___x_2299_ = v_reuseFailAlloc_2300_;
goto v_reusejp_2298_;
}
v_reusejp_2298_:
{
v_____do__lift_2261_ = v___x_2299_;
v___y_2262_ = v_a_1948_;
goto v___jp_2260_;
}
}
}
}
else
{
lean_object* v___x_2287_; 
v___x_2287_ = lean_box(0);
v_____do__lift_2261_ = v___x_2287_;
v___y_2262_ = v_a_1948_;
goto v___jp_2260_;
}
v___jp_1983_:
{
lean_object* v___x_1995_; 
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 10, v_____do__lift_1993_);
lean_ctor_set(v___x_1972_, 9, v___y_1989_);
lean_ctor_set(v___x_1972_, 8, v___y_1987_);
lean_ctor_set(v___x_1972_, 7, v___y_1984_);
lean_ctor_set(v___x_1972_, 6, v___y_1986_);
lean_ctor_set(v___x_1972_, 5, v___y_1991_);
lean_ctor_set(v___x_1972_, 4, v___y_1992_);
lean_ctor_set(v___x_1972_, 3, v___y_1985_);
lean_ctor_set(v___x_1972_, 2, v___y_1988_);
lean_ctor_set(v___x_1972_, 1, v___y_1990_);
lean_ctor_set(v___x_1972_, 0, v_a_1979_);
v___x_1995_ = v___x_1972_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1997_; 
v_reuseFailAlloc_1997_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1997_, 0, v_a_1979_);
lean_ctor_set(v_reuseFailAlloc_1997_, 1, v___y_1990_);
lean_ctor_set(v_reuseFailAlloc_1997_, 2, v___y_1988_);
lean_ctor_set(v_reuseFailAlloc_1997_, 3, v___y_1985_);
lean_ctor_set(v_reuseFailAlloc_1997_, 4, v___y_1992_);
lean_ctor_set(v_reuseFailAlloc_1997_, 5, v___y_1991_);
lean_ctor_set(v_reuseFailAlloc_1997_, 6, v___y_1986_);
lean_ctor_set(v_reuseFailAlloc_1997_, 7, v___y_1984_);
lean_ctor_set(v_reuseFailAlloc_1997_, 8, v___y_1987_);
lean_ctor_set(v_reuseFailAlloc_1997_, 9, v___y_1989_);
lean_ctor_set(v_reuseFailAlloc_1997_, 10, v_____do__lift_1993_);
v___x_1995_ = v_reuseFailAlloc_1997_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
uint8_t v_tag_1996_; 
v_tag_1996_ = 1;
struct lean_results_1 _res = {v___x_1995_, v_tag_1996_};
return _res;
}
}
v___jp_1998_:
{
if (!lean_is_scalar(v_data_x3f_1970_))
{
lean_object* v_val_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2024_; 
v_val_2009_ = lean_ctor_get(v_data_x3f_1970_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v_data_x3f_1970_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2011_ = v_data_x3f_1970_;
v_isShared_2012_ = v_isSharedCheck_2024_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_val_2009_);
lean_dec(v_data_x3f_1970_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2024_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2014_; 
if (v_isShared_1982_ == 0)
{
lean_ctor_set(v___x_1981_, 0, v_val_2009_);
v___x_2014_ = v___x_1981_;
goto v_reusejp_2013_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_val_2009_);
v___x_2014_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2013_;
}
v_reusejp_2013_:
{
lean_object* v___x_4421__overap_2015_; lean_object* v___x_2016_; 
v___x_4421__overap_2015_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2014_);
lean_inc_ref(v___y_2008_);
v___x_2016_ = lean_apply_1(v___x_4421__overap_2015_, v___y_2008_);
if (lean_obj_tag(v___x_2016_) == 0)
{
lean_object* v_a_2017_; uint8_t v_tag_2018_; 
lean_del_object(v___x_2011_);
lean_dec(v_____do__lift_2007_);
lean_dec(v___y_2006_);
lean_dec(v___y_2005_);
lean_dec(v___y_2004_);
lean_dec(v___y_2003_);
lean_dec(v___y_2002_);
lean_dec(v___y_2001_);
lean_dec(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
v_a_2017_ = lean_ctor_get(v___x_2016_, 0);
lean_inc(v_a_2017_);
lean_dec_ref_known(v___x_2016_, 1);
v_tag_2018_ = 0;
struct lean_results_1 _res = {v_a_2017_, v_tag_2018_};
return _res;
}
else
{
lean_object* v_a_2019_; lean_object* v___x_2021_; 
v_a_2019_ = lean_ctor_get(v___x_2016_, 0);
lean_inc(v_a_2019_);
lean_dec_ref_known(v___x_2016_, 1);
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v_a_2019_);
v___x_2021_ = v___x_2011_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v_a_2019_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
v___y_1984_ = v___y_1999_;
v___y_1985_ = v___y_2000_;
v___y_1986_ = v___y_2001_;
v___y_1987_ = v___y_2002_;
v___y_1988_ = v___y_2003_;
v___y_1989_ = v_____do__lift_2007_;
v___y_1990_ = v___y_2004_;
v___y_1991_ = v___y_2006_;
v___y_1992_ = v___y_2005_;
v_____do__lift_1993_ = v___x_2021_;
goto v___jp_1983_;
}
}
}
}
}
else
{
lean_del_object(v___x_1981_);
lean_dec_ref(v___x_1959_);
v___y_1984_ = v___y_1999_;
v___y_1985_ = v___y_2000_;
v___y_1986_ = v___y_2001_;
v___y_1987_ = v___y_2002_;
v___y_1988_ = v___y_2003_;
v___y_1989_ = v_____do__lift_2007_;
v___y_1990_ = v___y_2004_;
v___y_1991_ = v___y_2006_;
v___y_1992_ = v___y_2005_;
v_____do__lift_1993_ = v_data_x3f_1970_;
goto v___jp_1983_;
}
}
v___jp_2026_:
{
if (!lean_is_scalar(v_relatedInformation_x3f_1969_))
{
lean_object* v_val_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2055_; 
v_val_2037_ = lean_ctor_get(v_relatedInformation_x3f_1969_, 0);
v_isSharedCheck_2055_ = !lean_is_exclusive(v_relatedInformation_x3f_1969_);
if (v_isSharedCheck_2055_ == 0)
{
v___x_2039_ = v_relatedInformation_x3f_1969_;
v_isShared_2040_ = v_isSharedCheck_2055_;
goto v_resetjp_2038_;
}
else
{
lean_inc(v_val_2037_);
lean_dec(v_relatedInformation_x3f_1969_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2055_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___f_2041_; lean_object* v___y_2042_; uint8_t v___y_2043_; 
v___f_2041_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___f_2041_, v_val_2037_);
v___y_2042_ = _res.v0;
v___y_2043_ = _res.v1;
}
if (v___y_2043_ == 0)
{
uint8_t v_tag_2044_; 
lean_del_object(v___x_2039_);
lean_dec(v_____do__lift_2034_);
lean_dec(v___y_2033_);
lean_dec(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec(v___y_2027_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec_ref(v___x_1959_);
v_tag_2044_ = 0;
struct lean_results_1 _res = {v___y_2042_, v_tag_2044_};
return _res;
}
else
{
size_t v_sz_2045_; size_t v___x_2046_; lean_object* v___x_4173__overap_2047_; lean_object* v___x_2048_; 
v_sz_2045_ = lean_array_size(v___y_2042_);
v___x_2046_ = ((size_t)0ULL);
v___x_4173__overap_2047_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1953_, v___f_2025_, v_sz_2045_, v___x_2046_, v___y_2042_);
lean_inc_ref(v___y_2035_);
v___x_2048_ = lean_apply_1(v___x_4173__overap_2047_, v___y_2035_);
if (lean_ptr_tag(v___x_2048_) == 0)
{
lean_object* v_a_2049_; uint8_t v_tag_2050_; 
lean_del_object(v___x_2039_);
lean_dec(v_____do__lift_2034_);
lean_dec(v___y_2033_);
lean_dec(v___y_2032_);
lean_dec(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec(v___y_2027_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec_ref(v___x_1959_);
v_a_2049_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_a_2049_);
lean_dec_ref_known(v___x_2048_, 1);
v_tag_2050_ = 0;
struct lean_results_1 _res = {v_a_2049_, v_tag_2050_};
return _res;
}
else
{
lean_object* v_a_2051_; lean_object* v___x_2053_; 
v_a_2051_ = lean_ctor_get(v___x_2048_, 0);
lean_inc(v_a_2051_);
lean_dec_ref_known(v___x_2048_, 1);
if (v_isShared_2040_ == 0)
{
lean_ctor_set(v___x_2039_, 0, v_a_2051_);
v___x_2053_ = v___x_2039_;
goto v_reusejp_2052_;
}
else
{
lean_object* v_reuseFailAlloc_2054_; 
v_reuseFailAlloc_2054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2054_, 0, v_a_2051_);
v___x_2053_ = v_reuseFailAlloc_2054_;
goto v_reusejp_2052_;
}
v_reusejp_2052_:
{
v___y_1999_ = v___y_2027_;
v___y_2000_ = v___y_2028_;
v___y_2001_ = v___y_2029_;
v___y_2002_ = v_____do__lift_2034_;
v___y_2003_ = v___y_2030_;
v___y_2004_ = v___y_2031_;
v___y_2005_ = v___y_2033_;
v___y_2006_ = v___y_2032_;
v_____do__lift_2007_ = v___x_2053_;
v___y_2008_ = v___y_2035_;
goto v___jp_1998_;
}
}
}
}
}
else
{
lean_object* v___x_2036_; 
lean_dec_ref(v___f_2025_);
v___x_2036_ = lean_box(0);
v___y_1999_ = v___y_2027_;
v___y_2000_ = v___y_2028_;
v___y_2001_ = v___y_2029_;
v___y_2002_ = v_____do__lift_2034_;
v___y_2003_ = v___y_2030_;
v___y_2004_ = v___y_2031_;
v___y_2005_ = v___y_2033_;
v___y_2006_ = v___y_2032_;
v_____do__lift_2007_ = v___x_2036_;
v___y_2008_ = v___y_2035_;
goto v___jp_1998_;
}
}
v___jp_2057_:
{
if (!lean_is_scalar(v_leanTags_x3f_1968_))
{
lean_object* v_val_2067_; lean_object* v___x_2069_; uint8_t v_isShared_2070_; uint8_t v_isSharedCheck_2085_; 
v_val_2067_ = lean_ctor_get(v_leanTags_x3f_1968_, 0);
v_isSharedCheck_2085_ = !lean_is_exclusive(v_leanTags_x3f_1968_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_2069_ = v_leanTags_x3f_1968_;
v_isShared_2070_ = v_isSharedCheck_2085_;
goto v_resetjp_2068_;
}
else
{
lean_inc(v_val_2067_);
lean_dec(v_leanTags_x3f_1968_);
v___x_2069_ = lean_box(0);
v_isShared_2070_ = v_isSharedCheck_2085_;
goto v_resetjp_2068_;
}
v_resetjp_2068_:
{
lean_object* v___f_2071_; lean_object* v___y_2072_; uint8_t v___y_2073_; 
v___f_2071_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___f_2071_, v_val_2067_);
v___y_2072_ = _res.v0;
v___y_2073_ = _res.v1;
}
if (v___y_2073_ == 0)
{
uint8_t v_tag_2074_; 
lean_del_object(v___x_2069_);
lean_dec(v_____do__lift_2064_);
lean_dec(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec(v___y_2061_);
lean_dec(v___y_2060_);
lean_dec(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec_ref(v___x_1959_);
v_tag_2074_ = 0;
struct lean_results_1 _res = {v___y_2072_, v_tag_2074_};
return _res;
}
else
{
size_t v_sz_2075_; size_t v___x_2076_; lean_object* v___x_4224__overap_2077_; lean_object* v___x_2078_; 
v_sz_2075_ = lean_array_size(v___y_2072_);
v___x_2076_ = ((size_t)0ULL);
v___x_4224__overap_2077_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1953_, v___f_2056_, v_sz_2075_, v___x_2076_, v___y_2072_);
lean_inc_ref(v___y_2065_);
v___x_2078_ = lean_apply_1(v___x_4224__overap_2077_, v___y_2065_);
if (lean_ptr_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; uint8_t v_tag_2080_; 
lean_del_object(v___x_2069_);
lean_dec(v_____do__lift_2064_);
lean_dec(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec(v___y_2061_);
lean_dec(v___y_2060_);
lean_dec(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec_ref(v___x_1959_);
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2079_);
lean_dec_ref_known(v___x_2078_, 1);
v_tag_2080_ = 0;
struct lean_results_1 _res = {v_a_2079_, v_tag_2080_};
return _res;
}
else
{
lean_object* v_a_2081_; lean_object* v___x_2083_; 
v_a_2081_ = lean_ctor_get(v___x_2078_, 0);
lean_inc(v_a_2081_);
lean_dec_ref_known(v___x_2078_, 1);
if (v_isShared_2070_ == 0)
{
lean_ctor_set(v___x_2069_, 0, v_a_2081_);
v___x_2083_ = v___x_2069_;
goto v_reusejp_2082_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_a_2081_);
v___x_2083_ = v_reuseFailAlloc_2084_;
goto v_reusejp_2082_;
}
v_reusejp_2082_:
{
v___y_2027_ = v_____do__lift_2064_;
v___y_2028_ = v___y_2058_;
v___y_2029_ = v___y_2059_;
v___y_2030_ = v___y_2060_;
v___y_2031_ = v___y_2061_;
v___y_2032_ = v___y_2063_;
v___y_2033_ = v___y_2062_;
v_____do__lift_2034_ = v___x_2083_;
v___y_2035_ = v___y_2065_;
goto v___jp_2026_;
}
}
}
}
}
else
{
lean_object* v___x_2066_; 
lean_dec_ref(v___f_2056_);
v___x_2066_ = lean_box(0);
v___y_2027_ = v_____do__lift_2064_;
v___y_2028_ = v___y_2058_;
v___y_2029_ = v___y_2059_;
v___y_2030_ = v___y_2060_;
v___y_2031_ = v___y_2061_;
v___y_2032_ = v___y_2063_;
v___y_2033_ = v___y_2062_;
v_____do__lift_2034_ = v___x_2066_;
v___y_2035_ = v___y_2065_;
goto v___jp_2026_;
}
}
v___jp_2087_:
{
lean_object* v_rpcDecode_2094_; lean_object* v___x_2095_; 
v_rpcDecode_2094_ = lean_ctor_get(v_inst_1946_, 1);
lean_inc_ref(v_rpcDecode_2094_);
lean_dec_ref(v_inst_1946_);
lean_inc_ref(v___y_2093_);
v___x_2095_ = lean_apply_2(v_rpcDecode_2094_, v_message_1966_, v___y_2093_);
if (lean_ptr_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; uint8_t v_tag_2097_; 
lean_dec(v_____do__lift_2092_);
lean_dec(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec_ref(v___x_1959_);
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2095_, 1);
v_tag_2097_ = 0;
struct lean_results_1 _res = {v_a_2096_, v_tag_2097_};
return _res;
}
else
{
if (!lean_is_scalar(v_tags_x3f_1967_))
{
lean_object* v_a_2100_; lean_object* v_val_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2119_; 
v_a_2100_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2100_);
lean_dec_ref_known(v___x_2095_, 1);
v_val_2101_ = lean_ctor_get(v_tags_x3f_1967_, 0);
v_isSharedCheck_2119_ = !lean_is_exclusive(v_tags_x3f_1967_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2103_ = v_tags_x3f_1967_;
v_isShared_2104_ = v_isSharedCheck_2119_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_val_2101_);
lean_dec(v_tags_x3f_1967_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2119_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___f_2105_; lean_object* v___y_2106_; uint8_t v___y_2107_; 
v___f_2105_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__12_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___redArg(v___f_2105_, v_val_2101_);
v___y_2106_ = _res.v0;
v___y_2107_ = _res.v1;
}
if (v___y_2107_ == 0)
{
uint8_t v_tag_2108_; 
lean_del_object(v___x_2103_);
lean_dec(v_a_2100_);
lean_dec(v_____do__lift_2092_);
lean_dec(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec_ref(v___x_1959_);
v_tag_2108_ = 0;
struct lean_results_1 _res = {v___y_2106_, v_tag_2108_};
return _res;
}
else
{
size_t v_sz_2109_; size_t v___x_2110_; lean_object* v___x_4275__overap_2111_; lean_object* v___x_2112_; 
v_sz_2109_ = lean_array_size(v___y_2106_);
v___x_2110_ = ((size_t)0ULL);
v___x_4275__overap_2111_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1953_, v___f_2086_, v_sz_2109_, v___x_2110_, v___y_2106_);
lean_inc_ref(v___y_2093_);
v___x_2112_ = lean_apply_1(v___x_4275__overap_2111_, v___y_2093_);
if (lean_ptr_tag(v___x_2112_) == 0)
{
lean_object* v_a_2113_; uint8_t v_tag_2114_; 
lean_del_object(v___x_2103_);
lean_dec(v_a_2100_);
lean_dec(v_____do__lift_2092_);
lean_dec(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec(v___y_2088_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec_ref(v___x_1959_);
v_a_2113_ = lean_ctor_get(v___x_2112_, 0);
lean_inc(v_a_2113_);
lean_dec_ref_known(v___x_2112_, 1);
v_tag_2114_ = 0;
struct lean_results_1 _res = {v_a_2113_, v_tag_2114_};
return _res;
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2117_; 
v_a_2115_ = lean_ctor_get(v___x_2112_, 0);
lean_inc(v_a_2115_);
lean_dec_ref_known(v___x_2112_, 1);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 0, v_a_2115_);
v___x_2117_ = v___x_2103_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_a_2115_);
v___x_2117_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
v___y_2058_ = v___y_2088_;
v___y_2059_ = v_a_2100_;
v___y_2060_ = v___y_2089_;
v___y_2061_ = v___y_2090_;
v___y_2062_ = v___y_2091_;
v___y_2063_ = v_____do__lift_2092_;
v_____do__lift_2064_ = v___x_2117_;
v___y_2065_ = v___y_2093_;
goto v___jp_2057_;
}
}
}
}
}
else
{
lean_object* v_a_2098_; lean_object* v___x_2099_; 
lean_dec_ref(v___f_2086_);
v_a_2098_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2098_);
lean_dec_ref_known(v___x_2095_, 1);
v___x_2099_ = lean_box(0);
v___y_2058_ = v___y_2088_;
v___y_2059_ = v_a_2098_;
v___y_2060_ = v___y_2089_;
v___y_2061_ = v___y_2090_;
v___y_2062_ = v___y_2091_;
v___y_2063_ = v_____do__lift_2092_;
v_____do__lift_2064_ = v___x_2099_;
v___y_2065_ = v___y_2093_;
goto v___jp_2057_;
}
}
}
v___jp_2120_:
{
if (!lean_is_scalar(v_source_x3f_1965_))
{
lean_object* v_val_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2140_; 
v_val_2127_ = lean_ctor_get(v_source_x3f_1965_, 0);
v_isSharedCheck_2140_ = !lean_is_exclusive(v_source_x3f_1965_);
if (v_isSharedCheck_2140_ == 0)
{
v___x_2129_ = v_source_x3f_1965_;
v_isShared_2130_ = v_isSharedCheck_2140_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_val_2127_);
lean_dec(v_source_x3f_1965_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2140_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2131_; lean_object* v___x_4447__overap_2132_; lean_object* v___x_2133_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_2127_);
v___x_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2131_, 0, _res.v0);
}
lean_dec(v_val_2127_);
lean_inc_ref(v___x_1959_);
v___x_4447__overap_2132_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2131_);
lean_inc_ref(v___y_2125_);
v___x_2133_ = lean_apply_1(v___x_4447__overap_2132_, v___y_2125_);
if (lean_obj_tag(v___x_2133_) == 0)
{
lean_object* v_a_2134_; uint8_t v_tag_2135_; 
lean_del_object(v___x_2129_);
lean_dec(v_____do__lift_2124_);
lean_dec(v___y_2123_);
lean_dec(v___y_2122_);
lean_dec(v___y_2121_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_2134_ = lean_ctor_get(v___x_2133_, 0);
lean_inc(v_a_2134_);
lean_dec_ref_known(v___x_2133_, 1);
v_tag_2135_ = 0;
struct lean_results_1 _res = {v_a_2134_, v_tag_2135_};
return _res;
}
else
{
lean_object* v_a_2136_; lean_object* v___x_2138_; 
v_a_2136_ = lean_ctor_get(v___x_2133_, 0);
lean_inc(v_a_2136_);
lean_dec_ref_known(v___x_2133_, 1);
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v_a_2136_);
v___x_2138_ = v___x_2129_;
goto v_reusejp_2137_;
}
else
{
lean_object* v_reuseFailAlloc_2139_; 
v_reuseFailAlloc_2139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2139_, 0, v_a_2136_);
v___x_2138_ = v_reuseFailAlloc_2139_;
goto v_reusejp_2137_;
}
v_reusejp_2137_:
{
v___y_2088_ = v___y_2121_;
v___y_2089_ = v___y_2122_;
v___y_2090_ = v___y_2123_;
v___y_2091_ = v_____do__lift_2124_;
v_____do__lift_2092_ = v___x_2138_;
v___y_2093_ = v___y_2125_;
goto v___jp_2087_;
}
}
}
}
else
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_box(0);
v___y_2088_ = v___y_2121_;
v___y_2089_ = v___y_2122_;
v___y_2090_ = v___y_2123_;
v___y_2091_ = v_____do__lift_2124_;
v_____do__lift_2092_ = v___x_2126_;
v___y_2093_ = v___y_2125_;
goto v___jp_2087_;
}
}
v___jp_2141_:
{
if (lean_ptr_tag(v___y_2146_) == 0)
{
lean_object* v_a_2147_; uint8_t v_tag_2148_; 
lean_dec(v___y_2145_);
lean_dec(v___y_2144_);
lean_dec(v___y_2142_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec(v_source_x3f_1965_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_2147_ = lean_ctor_get(v___y_2146_, 0);
lean_inc(v_a_2147_);
lean_dec_ref_known(v___y_2146_, 1);
v_tag_2148_ = 0;
struct lean_results_1 _res = {v_a_2147_, v_tag_2148_};
return _res;
}
else
{
lean_object* v_a_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2156_; 
v_a_2149_ = lean_ctor_get(v___y_2146_, 0);
v_isSharedCheck_2156_ = !lean_is_exclusive(v___y_2146_);
if (v_isSharedCheck_2156_ == 0)
{
v___x_2151_ = v___y_2146_;
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_a_2149_);
lean_dec(v___y_2146_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2156_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v___x_2154_; 
if (v_isShared_2152_ == 0)
{
v___x_2154_ = v___x_2151_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v_a_2149_);
v___x_2154_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
v___y_2121_ = v___y_2142_;
v___y_2122_ = v___y_2144_;
v___y_2123_ = v___y_2145_;
v_____do__lift_2124_ = v___x_2154_;
v___y_2125_ = v___y_2143_;
goto v___jp_2120_;
}
}
}
}
v___jp_2157_:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_4449__overap_2170_; lean_object* v___x_2171_; 
v___x_2163_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__13_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_2164_ = lean_unsigned_to_nat(80u);
v___x_2165_ = l_Lean_Json_pretty(v_j_2162_, v___x_2164_);
v___x_2166_ = lean_string_append(v___x_2163_, v___x_2165_);
lean_dec_ref(v___x_2165_);
v___x_2167_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1));
v___x_2168_ = lean_string_append(v___x_2166_, v___x_2167_);
v___x_2169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2169_, 0, v___x_2168_);
lean_inc_ref(v___x_1959_);
v___x_4449__overap_2170_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2169_);
lean_inc_ref(v___y_2159_);
v___x_2171_ = lean_apply_1(v___x_4449__overap_2170_, v___y_2159_);
v___y_2142_ = v___y_2158_;
v___y_2143_ = v___y_2159_;
v___y_2144_ = v___y_2160_;
v___y_2145_ = v___y_2161_;
v___y_2146_ = v___x_2171_;
goto v___jp_2141_;
}
v___jp_2172_:
{
if (!lean_is_scalar(v_code_x3f_1964_))
{
lean_object* v_val_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2213_; 
v_val_2178_ = lean_ctor_get(v_code_x3f_1964_, 0);
v_isSharedCheck_2213_ = !lean_is_exclusive(v_code_x3f_1964_);
if (v_isSharedCheck_2213_ == 0)
{
v___x_2180_ = v_code_x3f_1964_;
v_isShared_2181_ = v_isSharedCheck_2213_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_val_2178_);
lean_dec(v_code_x3f_1964_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2213_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
switch(lean_obj_tag(v_val_2178_))
{
case 2:
{
lean_object* v_n_2182_; lean_object* v_mantissa_2183_; lean_object* v_exponent_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; 
v_n_2182_ = lean_ctor_get(v_val_2178_, 0);
v_mantissa_2183_ = lean_ctor_get(v_n_2182_, 0);
v_exponent_2184_ = lean_ctor_get(v_n_2182_, 1);
v___x_2185_ = lean_unsigned_to_nat(0u);
v___x_2186_ = lean_nat_dec_eq(v_exponent_2184_, v___x_2185_);
if (v___x_2186_ == 0)
{
lean_del_object(v___x_2180_);
v___y_2158_ = v_____do__lift_2175_;
v___y_2159_ = v___y_2176_;
v___y_2160_ = v___y_2173_;
v___y_2161_ = v___y_2174_;
v_j_2162_ = v_val_2178_;
goto v___jp_2157_;
}
else
{
lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2198_; 
lean_inc(v_mantissa_2183_);
v_isSharedCheck_2198_ = !lean_is_exclusive(v_val_2178_);
if (v_isSharedCheck_2198_ == 0)
{
lean_object* v_unused_2199_; 
v_unused_2199_ = lean_ctor_get(v_val_2178_, 0);
lean_dec(v_unused_2199_);
v___x_2188_ = v_val_2178_;
v_isShared_2189_ = v_isSharedCheck_2198_;
goto v_resetjp_2187_;
}
else
{
lean_dec(v_val_2178_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2198_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v___x_2191_; 
if (v_isShared_2189_ == 0)
{
lean_ctor_set_tag(v___x_2188_, 0);
lean_ctor_set(v___x_2188_, 0, v_mantissa_2183_);
v___x_2191_ = v___x_2188_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2197_; 
v_reuseFailAlloc_2197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2197_, 0, v_mantissa_2183_);
v___x_2191_ = v_reuseFailAlloc_2197_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
lean_object* v___x_2193_; 
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 0, v___x_2191_);
v___x_2193_ = v___x_2180_;
goto v_reusejp_2192_;
}
else
{
lean_object* v_reuseFailAlloc_2196_; 
v_reuseFailAlloc_2196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2196_, 0, v___x_2191_);
v___x_2193_ = v_reuseFailAlloc_2196_;
goto v_reusejp_2192_;
}
v_reusejp_2192_:
{
lean_object* v___x_4452__overap_2194_; lean_object* v___x_2195_; 
lean_inc_ref(v___x_1959_);
v___x_4452__overap_2194_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2193_);
lean_inc_ref(v___y_2176_);
v___x_2195_ = lean_apply_1(v___x_4452__overap_2194_, v___y_2176_);
v___y_2142_ = v_____do__lift_2175_;
v___y_2143_ = v___y_2176_;
v___y_2144_ = v___y_2173_;
v___y_2145_ = v___y_2174_;
v___y_2146_ = v___x_2195_;
goto v___jp_2141_;
}
}
}
}
}
case 3:
{
lean_object* v_s_2200_; lean_object* v___x_2202_; uint8_t v_isShared_2203_; uint8_t v_isSharedCheck_2212_; 
v_s_2200_ = lean_ctor_get(v_val_2178_, 0);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_val_2178_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2202_ = v_val_2178_;
v_isShared_2203_ = v_isSharedCheck_2212_;
goto v_resetjp_2201_;
}
else
{
lean_inc(v_s_2200_);
lean_dec(v_val_2178_);
v___x_2202_ = lean_box(0);
v_isShared_2203_ = v_isSharedCheck_2212_;
goto v_resetjp_2201_;
}
v_resetjp_2201_:
{
lean_object* v___x_2205_; 
if (v_isShared_2203_ == 0)
{
lean_ctor_set_tag(v___x_2202_, 1);
v___x_2205_ = v___x_2202_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_s_2200_);
v___x_2205_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
lean_object* v___x_2207_; 
if (v_isShared_2181_ == 0)
{
lean_ctor_set(v___x_2180_, 0, v___x_2205_);
v___x_2207_ = v___x_2180_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2210_; 
v_reuseFailAlloc_2210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2210_, 0, v___x_2205_);
v___x_2207_ = v_reuseFailAlloc_2210_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_4454__overap_2208_; lean_object* v___x_2209_; 
lean_inc_ref(v___x_1959_);
v___x_4454__overap_2208_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2207_);
lean_inc_ref(v___y_2176_);
v___x_2209_ = lean_apply_1(v___x_4454__overap_2208_, v___y_2176_);
v___y_2142_ = v_____do__lift_2175_;
v___y_2143_ = v___y_2176_;
v___y_2144_ = v___y_2173_;
v___y_2145_ = v___y_2174_;
v___y_2146_ = v___x_2209_;
goto v___jp_2141_;
}
}
}
}
default: 
{
lean_del_object(v___x_2180_);
v___y_2158_ = v_____do__lift_2175_;
v___y_2159_ = v___y_2176_;
v___y_2160_ = v___y_2173_;
v___y_2161_ = v___y_2174_;
v_j_2162_ = v_val_2178_;
goto v___jp_2157_;
}
}
}
}
else
{
lean_object* v___x_2177_; 
v___x_2177_ = lean_box(0);
v___y_2121_ = v_____do__lift_2175_;
v___y_2122_ = v___y_2173_;
v___y_2123_ = v___y_2174_;
v_____do__lift_2124_ = v___x_2177_;
v___y_2125_ = v___y_2176_;
goto v___jp_2120_;
}
}
v___jp_2214_:
{
if (!lean_is_scalar(v_isSilent_x3f_1963_))
{
lean_object* v_val_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2232_; 
v_val_2219_ = lean_ctor_get(v_isSilent_x3f_1963_, 0);
v_isSharedCheck_2232_ = !lean_is_exclusive(v_isSilent_x3f_1963_);
if (v_isSharedCheck_2232_ == 0)
{
v___x_2221_ = v_isSilent_x3f_1963_;
v_isShared_2222_ = v_isSharedCheck_2232_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_val_2219_);
lean_dec(v_isSilent_x3f_1963_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2232_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2223_; lean_object* v___x_4456__overap_2224_; lean_object* v___x_2225_; 
{
struct lean_results_1 _res = l_Lean_Json_getBool_x3f(v_val_2219_);
v___x_2223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2223_, 0, _res.v0);
}
lean_dec(v_val_2219_);
lean_inc_ref(v___x_1959_);
v___x_4456__overap_2224_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2223_);
lean_inc_ref(v___y_2217_);
v___x_2225_ = lean_apply_1(v___x_4456__overap_2224_, v___y_2217_);
if (lean_obj_tag(v___x_2225_) == 0)
{
lean_object* v_a_2226_; uint8_t v_tag_2227_; 
lean_del_object(v___x_2221_);
lean_dec(v_____do__lift_2216_);
lean_dec(v___y_2215_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec(v_source_x3f_1965_);
lean_dec(v_code_x3f_1964_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_2226_ = lean_ctor_get(v___x_2225_, 0);
lean_inc(v_a_2226_);
lean_dec_ref_known(v___x_2225_, 1);
v_tag_2227_ = 0;
struct lean_results_1 _res = {v_a_2226_, v_tag_2227_};
return _res;
}
else
{
lean_object* v_a_2228_; lean_object* v___x_2230_; 
v_a_2228_ = lean_ctor_get(v___x_2225_, 0);
lean_inc(v_a_2228_);
lean_dec_ref_known(v___x_2225_, 1);
if (v_isShared_2222_ == 0)
{
lean_ctor_set(v___x_2221_, 0, v_a_2228_);
v___x_2230_ = v___x_2221_;
goto v_reusejp_2229_;
}
else
{
lean_object* v_reuseFailAlloc_2231_; 
v_reuseFailAlloc_2231_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2231_, 0, v_a_2228_);
v___x_2230_ = v_reuseFailAlloc_2231_;
goto v_reusejp_2229_;
}
v_reusejp_2229_:
{
v___y_2173_ = v_____do__lift_2216_;
v___y_2174_ = v___y_2215_;
v_____do__lift_2175_ = v___x_2230_;
v___y_2176_ = v___y_2217_;
goto v___jp_2172_;
}
}
}
}
else
{
lean_object* v___x_2218_; 
v___x_2218_ = lean_box(0);
v___y_2173_ = v_____do__lift_2216_;
v___y_2174_ = v___y_2215_;
v_____do__lift_2175_ = v___x_2218_;
v___y_2176_ = v___y_2217_;
goto v___jp_2172_;
}
}
v___jp_2233_:
{
if (lean_ptr_tag(v___y_2236_) == 0)
{
lean_object* v_a_2237_; uint8_t v_tag_2238_; 
lean_dec(v___y_2234_);
lean_dec_ref(v___f_2086_);
lean_dec_ref(v___f_2056_);
lean_dec_ref(v___f_2025_);
lean_del_object(v___x_1981_);
lean_dec(v_a_1979_);
lean_del_object(v___x_1972_);
lean_dec(v_data_x3f_1970_);
lean_dec(v_relatedInformation_x3f_1969_);
lean_dec(v_leanTags_x3f_1968_);
lean_dec(v_tags_x3f_1967_);
lean_dec(v_message_1966_);
lean_dec(v_source_x3f_1965_);
lean_dec(v_code_x3f_1964_);
lean_dec(v_isSilent_x3f_1963_);
lean_dec_ref(v___x_1959_);
lean_dec_ref(v_inst_1946_);
v_a_2237_ = lean_ctor_get(v___y_2236_, 0);
lean_inc(v_a_2237_);
lean_dec_ref_known(v___y_2236_, 1);
v_tag_2238_ = 0;
struct lean_results_1 _res = {v_a_2237_, v_tag_2238_};
return _res;
}
else
{
lean_object* v_a_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2246_; 
v_a_2239_ = lean_ctor_get(v___y_2236_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___y_2236_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2241_ = v___y_2236_;
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_a_2239_);
lean_dec(v___y_2236_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2246_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v_a_2239_);
v___x_2244_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
v___y_2215_ = v___y_2234_;
v_____do__lift_2216_ = v___x_2244_;
v___y_2217_ = v___y_2235_;
goto v___jp_2214_;
}
}
}
}
v___jp_2247_:
{
lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_4458__overap_2258_; lean_object* v___x_2259_; 
v___x_2251_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__14_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
v___x_2252_ = lean_unsigned_to_nat(80u);
v___x_2253_ = l_Lean_Json_pretty(v___y_2250_, v___x_2252_);
v___x_2254_ = lean_string_append(v___x_2251_, v___x_2253_);
lean_dec_ref(v___x_2253_);
v___x_2255_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instFromJsonTaggedText_fromJson___at___00Lean_Widget_instRpcEncodableMsgEmbed_dec_00___x40_Lean_Widget_InteractiveDiagnostic_1765450820____hygCtx___hyg_1__spec__4_spec__8___closed__1));
v___x_2256_ = lean_string_append(v___x_2254_, v___x_2255_);
v___x_2257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2256_);
lean_inc_ref(v___x_1959_);
v___x_4458__overap_2258_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2257_);
lean_inc_ref(v___y_2249_);
v___x_2259_ = lean_apply_1(v___x_4458__overap_2258_, v___y_2249_);
v___y_2234_ = v___y_2248_;
v___y_2235_ = v___y_2249_;
v___y_2236_ = v___x_2259_;
goto v___jp_2233_;
}
v___jp_2260_:
{
if (!lean_is_scalar(v_severity_x3f_1962_))
{
lean_object* v_val_2264_; lean_object* v___y_2265_; uint8_t v___y_2266_; 
v_val_2264_ = lean_ctor_get(v_severity_x3f_1962_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v_severity_x3f_1962_, 1);
{
struct lean_results_1 _res = l_Lean_Json_getNat_x3f(v_val_2264_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
if (v___y_2266_ == 1)
{
lean_object* v___x_2267_; uint8_t v___x_2268_; 
v___x_2267_ = lean_unsigned_to_nat(1u);
v___x_2268_ = lean_nat_dec_eq(v___y_2265_, v___x_2267_);
if (v___x_2268_ == 0)
{
lean_object* v___x_2269_; uint8_t v___x_2270_; 
v___x_2269_ = lean_unsigned_to_nat(2u);
v___x_2270_ = lean_nat_dec_eq(v___y_2265_, v___x_2269_);
if (v___x_2270_ == 0)
{
lean_object* v___x_2271_; uint8_t v___x_2272_; 
v___x_2271_ = lean_unsigned_to_nat(3u);
v___x_2272_ = lean_nat_dec_eq(v___y_2265_, v___x_2271_);
if (v___x_2272_ == 0)
{
lean_object* v___x_2273_; uint8_t v___x_2274_; 
v___x_2273_ = lean_unsigned_to_nat(4u);
v___x_2274_ = lean_nat_dec_eq(v___y_2265_, v___x_2273_);
lean_dec(v___y_2265_);
if (v___x_2274_ == 0)
{
v___y_2248_ = v_____do__lift_2261_;
v___y_2249_ = v___y_2262_;
v___y_2250_ = v_val_2264_;
goto v___jp_2247_;
}
else
{
lean_object* v___x_2275_; lean_object* v___x_4464__overap_2276_; lean_object* v___x_2277_; 
lean_dec(v_val_2264_);
v___x_2275_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__15_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
lean_inc_ref(v___x_1959_);
v___x_4464__overap_2276_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2275_);
lean_inc_ref(v___y_2262_);
v___x_2277_ = lean_apply_1(v___x_4464__overap_2276_, v___y_2262_);
v___y_2234_ = v_____do__lift_2261_;
v___y_2235_ = v___y_2262_;
v___y_2236_ = v___x_2277_;
goto v___jp_2233_;
}
}
else
{
lean_object* v___x_2278_; lean_object* v___x_4466__overap_2279_; lean_object* v___x_2280_; 
lean_dec(v___y_2265_);
lean_dec(v_val_2264_);
v___x_2278_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__16_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
lean_inc_ref(v___x_1959_);
v___x_4466__overap_2279_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2278_);
lean_inc_ref(v___y_2262_);
v___x_2280_ = lean_apply_1(v___x_4466__overap_2279_, v___y_2262_);
v___y_2234_ = v_____do__lift_2261_;
v___y_2235_ = v___y_2262_;
v___y_2236_ = v___x_2280_;
goto v___jp_2233_;
}
}
else
{
lean_object* v___x_2281_; lean_object* v___x_4468__overap_2282_; lean_object* v___x_2283_; 
lean_dec(v___y_2265_);
lean_dec(v_val_2264_);
v___x_2281_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__17_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
lean_inc_ref(v___x_1959_);
v___x_4468__overap_2282_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2281_);
lean_inc_ref(v___y_2262_);
v___x_2283_ = lean_apply_1(v___x_4468__overap_2282_, v___y_2262_);
v___y_2234_ = v_____do__lift_2261_;
v___y_2235_ = v___y_2262_;
v___y_2236_ = v___x_2283_;
goto v___jp_2233_;
}
}
else
{
lean_object* v___x_2284_; lean_object* v___x_4470__overap_2285_; lean_object* v___x_2286_; 
lean_dec(v___y_2265_);
lean_dec(v_val_2264_);
v___x_2284_ = ((lean_object*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg___closed__18_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_));
lean_inc_ref(v___x_1959_);
v___x_4470__overap_2285_ = l_MonadExcept_ofExcept___redArg(v___x_1953_, v___x_1959_, v___x_2284_);
lean_inc_ref(v___y_2262_);
v___x_2286_ = lean_apply_1(v___x_4470__overap_2285_, v___y_2262_);
v___y_2234_ = v_____do__lift_2261_;
v___y_2235_ = v___y_2262_;
v___y_2236_ = v___x_2286_;
goto v___jp_2233_;
}
}
else
{
lean_dec(v___y_2265_);
v___y_2248_ = v_____do__lift_2261_;
v___y_2249_ = v___y_2262_;
v___y_2250_ = v_val_2264_;
goto v___jp_2247_;
}
}
else
{
lean_object* v___x_2263_; 
v___x_2263_ = lean_box(0);
v___y_2215_ = v_____do__lift_2261_;
v_____do__lift_2216_ = v___x_2263_;
v___y_2217_ = v___y_2262_;
goto v___jp_2214_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v_inst_2304_, lean_object* v_j_2305_, lean_object* v_a_2306_){
_start:
{
lean_object* v_res_2307_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_inst_2304_, v_j_2305_, v_a_2306_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
lean_dec_ref(v_a_2306_);
lean_dec(v_j_2305_);
return v_res_2307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(lean_object* v_00_u03b1_2308_, lean_object* v_inst_2309_, lean_object* v_j_2310_, lean_object* v_a_2311_){
_start:
{
return l_Lean_Widget_instRpcEncodableDiagnosticWith_dec___redArg_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_inst_2309_, v_j_2310_, v_a_2311_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed(lean_object* v_00_u03b1_2314_, lean_object* v_inst_2315_, lean_object* v_j_2316_, lean_object* v_a_2317_){
_start:
{
lean_object* v_res_2318_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_(v_00_u03b1_2314_, v_inst_2315_, v_j_2316_, v_a_2317_);
v_res_2318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2318_, 0, _res.v0);
}
lean_dec_ref(v_a_2317_);
lean_dec(v_j_2316_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith___redArg(lean_object* v_inst_2319_){
_start:
{
lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; 
lean_inc_ref(v_inst_2319_);
v___x_2320_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_enc_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2_), 4, 2);
lean_closure_set(v___x_2320_, 0, lean_box(0));
lean_closure_set(v___x_2320_, 1, v_inst_2319_);
v___x_2321_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodableDiagnosticWith_dec_00___x40_Lean_Widget_InteractiveDiagnostic_2989700264____hygCtx___hyg_2____boxed), 4, 2);
lean_closure_set(v___x_2321_, 0, lean_box(0));
lean_closure_set(v___x_2321_, 1, v_inst_2319_);
v___x_2322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2322_, 0, v___x_2320_);
lean_ctor_set(v___x_2322_, 1, v___x_2321_);
return v___x_2322_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableDiagnosticWith(lean_object* v_00_u03b1_2323_, lean_object* v_inst_2324_){
_start:
{
lean_object* v___x_2325_; 
v___x_2325_ = l_Lean_Widget_instRpcEncodableDiagnosticWith___redArg(v_inst_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0(lean_object* v_x_2329_, lean_object* v_x_2330_){
_start:
{
switch(lean_ptr_tag(v_x_2329_))
{
case 0:
{
lean_object* v_a_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2339_; 
v_a_2331_ = lean_ctor_get(v_x_2329_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v_x_2329_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2333_ = v_x_2329_;
v_isShared_2334_ = v_isSharedCheck_2339_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_a_2331_);
lean_dec(v_x_2329_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2339_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2335_; lean_object* v___x_2337_; 
v___x_2335_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_a_2331_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 0, v___x_2335_);
v___x_2337_ = v___x_2333_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v___x_2335_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
return v___x_2337_;
}
}
}
case 1:
{
lean_object* v_a_2340_; lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2351_; 
v_a_2340_ = lean_ctor_get(v_x_2329_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v_x_2329_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2342_ = v_x_2329_;
v_isShared_2343_ = v_isSharedCheck_2351_;
goto v_resetjp_2341_;
}
else
{
lean_inc(v_a_2340_);
lean_dec(v_x_2329_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2351_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2344_ = l_Lean_Widget_InteractiveGoal_pretty(v_a_2340_);
v___x_2345_ = l_Std_Format_defWidth;
v___x_2346_ = lean_unsigned_to_nat(0u);
v___x_2347_ = l_Std_Format_pretty(v___x_2344_, v___x_2345_, v___x_2346_, v___x_2346_);
if (v_isShared_2343_ == 0)
{
lean_ctor_set_tag(v___x_2342_, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2347_);
v___x_2349_ = v___x_2342_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
case 2:
{
lean_object* v_alt_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; 
v_alt_2352_ = lean_ctor_get(v_x_2329_, 1);
lean_inc_ref(v_alt_2352_);
lean_dec_ref_known(v_x_2329_, 2);
v___x_2353_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt(v_alt_2352_);
v___x_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2353_);
return v___x_2354_;
}
case 3:
{
lean_object* v___x_2355_; 
lean_dec_ref_known(v_x_2329_, 4);
v___x_2355_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___closed__1));
return v___x_2355_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___boxed(lean_object* v_x_2356_, lean_object* v_x_2357_){
_start:
{
lean_object* v_res_2358_; 
v_res_2358_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0(v_x_2356_, v_x_2357_);
lean_dec_ref(v_x_2357_);
return v_res_2358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt(lean_object* v_tt_2359_){
_start:
{
lean_object* v___f_2360_; lean_object* v_tt_2361_; lean_object* v___x_2362_; 
v___f_2360_ = lean_alloc_closure((void*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt___lam__0___boxed), 2, 0);
v_tt_2361_ = l_Lean_Widget_TaggedText_rewrite___redArg(v___f_2360_, v_tt_2359_);
v___x_2362_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_tt_2361_);
return v___x_2362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_InteractiveDiagnostic_toDiagnostic(lean_object* v_diag_2363_){
_start:
{
lean_object* v_range_2364_; lean_object* v_fullRange_x3f_2365_; lean_object* v_severity_x3f_2366_; lean_object* v_isSilent_x3f_2367_; lean_object* v_code_x3f_2368_; lean_object* v_source_x3f_2369_; lean_object* v_message_2370_; lean_object* v_tags_x3f_2371_; lean_object* v_leanTags_x3f_2372_; lean_object* v_relatedInformation_x3f_2373_; lean_object* v_data_x3f_2374_; lean_object* v___x_2376_; uint8_t v_isShared_2377_; uint8_t v_isSharedCheck_2382_; 
v_range_2364_ = lean_ctor_get(v_diag_2363_, 0);
v_fullRange_x3f_2365_ = lean_ctor_get(v_diag_2363_, 1);
v_severity_x3f_2366_ = lean_ctor_get(v_diag_2363_, 2);
v_isSilent_x3f_2367_ = lean_ctor_get(v_diag_2363_, 3);
v_code_x3f_2368_ = lean_ctor_get(v_diag_2363_, 4);
v_source_x3f_2369_ = lean_ctor_get(v_diag_2363_, 5);
v_message_2370_ = lean_ctor_get(v_diag_2363_, 6);
v_tags_x3f_2371_ = lean_ctor_get(v_diag_2363_, 7);
v_leanTags_x3f_2372_ = lean_ctor_get(v_diag_2363_, 8);
v_relatedInformation_x3f_2373_ = lean_ctor_get(v_diag_2363_, 9);
v_data_x3f_2374_ = lean_ctor_get(v_diag_2363_, 10);
v_isSharedCheck_2382_ = !lean_is_exclusive(v_diag_2363_);
if (v_isSharedCheck_2382_ == 0)
{
v___x_2376_ = v_diag_2363_;
v_isShared_2377_ = v_isSharedCheck_2382_;
goto v_resetjp_2375_;
}
else
{
lean_inc(v_data_x3f_2374_);
lean_inc(v_relatedInformation_x3f_2373_);
lean_inc(v_leanTags_x3f_2372_);
lean_inc(v_tags_x3f_2371_);
lean_inc(v_message_2370_);
lean_inc(v_source_x3f_2369_);
lean_inc(v_code_x3f_2368_);
lean_inc(v_isSilent_x3f_2367_);
lean_inc(v_severity_x3f_2366_);
lean_inc(v_fullRange_x3f_2365_);
lean_inc(v_range_2364_);
lean_dec(v_diag_2363_);
v___x_2376_ = lean_box(0);
v_isShared_2377_ = v_isSharedCheck_2382_;
goto v_resetjp_2375_;
}
v_resetjp_2375_:
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
v___x_2378_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_InteractiveDiagnostic_toDiagnostic_prettyTt(v_message_2370_);
if (v_isShared_2377_ == 0)
{
lean_ctor_set(v___x_2376_, 6, v___x_2378_);
v___x_2380_ = v___x_2376_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v_range_2364_);
lean_ctor_set(v_reuseFailAlloc_2381_, 1, v_fullRange_x3f_2365_);
lean_ctor_set(v_reuseFailAlloc_2381_, 2, v_severity_x3f_2366_);
lean_ctor_set(v_reuseFailAlloc_2381_, 3, v_isSilent_x3f_2367_);
lean_ctor_set(v_reuseFailAlloc_2381_, 4, v_code_x3f_2368_);
lean_ctor_set(v_reuseFailAlloc_2381_, 5, v_source_x3f_2369_);
lean_ctor_set(v_reuseFailAlloc_2381_, 6, v___x_2378_);
lean_ctor_set(v_reuseFailAlloc_2381_, 7, v_tags_x3f_2371_);
lean_ctor_set(v_reuseFailAlloc_2381_, 8, v_leanTags_x3f_2372_);
lean_ctor_set(v_reuseFailAlloc_2381_, 9, v_relatedInformation_x3f_2373_);
lean_ctor_set(v_reuseFailAlloc_2381_, 10, v_data_x3f_2374_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext(lean_object* v_nCtx_2383_, lean_object* v_ctx_2384_){
_start:
{
lean_object* v_env_2385_; lean_object* v_mctx_2386_; lean_object* v_lctx_2387_; lean_object* v_opts_2388_; lean_object* v_currNamespace_2389_; lean_object* v_openDecls_2390_; lean_object* v___x_2391_; 
v_env_2385_ = lean_ctor_get(v_ctx_2384_, 0);
v_mctx_2386_ = lean_ctor_get(v_ctx_2384_, 1);
v_lctx_2387_ = lean_ctor_get(v_ctx_2384_, 2);
v_opts_2388_ = lean_ctor_get(v_ctx_2384_, 3);
v_currNamespace_2389_ = lean_ctor_get(v_nCtx_2383_, 0);
v_openDecls_2390_ = lean_ctor_get(v_nCtx_2383_, 1);
lean_inc(v_openDecls_2390_);
lean_inc(v_currNamespace_2389_);
lean_inc_ref(v_opts_2388_);
lean_inc_ref(v_lctx_2387_);
lean_inc_ref(v_mctx_2386_);
lean_inc_ref(v_env_2385_);
v___x_2391_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2391_, 0, v_env_2385_);
lean_ctor_set(v___x_2391_, 1, v_mctx_2386_);
lean_ctor_set(v___x_2391_, 2, v_lctx_2387_);
lean_ctor_set(v___x_2391_, 3, v_opts_2388_);
lean_ctor_set(v___x_2391_, 4, v_currNamespace_2389_);
lean_ctor_set(v___x_2391_, 5, v_openDecls_2390_);
return v___x_2391_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext___boxed(lean_object* v_nCtx_2392_, lean_object* v_ctx_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext(v_nCtx_2392_, v_ctx_2393_);
lean_dec_ref(v_ctx_2393_);
lean_dec_ref(v_nCtx_2392_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorIdx___impl(lean_object* v_x_2395_){
_start:
{
lean_object* v___x_2396_; 
v___x_2396_ = lean_obj_tag_nat(v_x_2395_);
return v___x_2396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorIdx___impl___boxed(lean_object* v_x_2397_){
_start:
{
lean_object* v_res_2398_; 
v_res_2398_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorIdx___impl(v_x_2397_);
lean_dec_ref(v_x_2397_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(lean_object* v_t_2399_, lean_object* v_k_2400_){
_start:
{
switch(lean_ptr_tag(v_t_2399_))
{
case 1:
{
lean_object* v_ctx_2401_; lean_object* v_lctx_2402_; lean_object* v_g_2403_; lean_object* v___x_2404_; 
v_ctx_2401_ = lean_ctor_get(v_t_2399_, 0);
lean_inc_ref(v_ctx_2401_);
v_lctx_2402_ = lean_ctor_get(v_t_2399_, 1);
lean_inc_ref(v_lctx_2402_);
v_g_2403_ = lean_ctor_get(v_t_2399_, 2);
lean_inc(v_g_2403_);
lean_dec_ref_known(v_t_2399_, 3);
v___x_2404_ = lean_apply_3(v_k_2400_, v_ctx_2401_, v_lctx_2402_, v_g_2403_);
return v___x_2404_;
}
case 3:
{
lean_object* v_cls_2405_; lean_object* v_msg_2406_; uint8_t v_collapsed_2407_; lean_object* v_children_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; 
v_cls_2405_ = lean_ctor_get(v_t_2399_, 0);
lean_inc(v_cls_2405_);
v_msg_2406_ = lean_ctor_get(v_t_2399_, 1);
lean_inc(v_msg_2406_);
v_collapsed_2407_ = lean_ctor_get_uint8(v_t_2399_, sizeof(void*)*3);
v_children_2408_ = lean_ctor_get(v_t_2399_, 2);
lean_inc_ref(v_children_2408_);
lean_dec_ref_known(v_t_2399_, 3);
v___x_2409_ = lean_box(v_collapsed_2407_);
v___x_2410_ = lean_apply_4(v_k_2400_, v_cls_2405_, v_msg_2406_, v___x_2409_, v_children_2408_);
return v___x_2410_;
}
default: 
{
lean_object* v_ctx_2411_; lean_object* v_infos_2412_; lean_object* v___x_2413_; 
v_ctx_2411_ = lean_ctor_get(v_t_2399_, 0);
lean_inc_ref(v_ctx_2411_);
v_infos_2412_ = lean_ctor_get(v_t_2399_, 1);
lean_inc(v_infos_2412_);
lean_dec_ref(v_t_2399_);
v___x_2413_ = lean_apply_2(v_k_2400_, v_ctx_2411_, v_infos_2412_);
return v___x_2413_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim(lean_object* v_motive_2414_, lean_object* v_ctorIdx_2415_, lean_object* v_t_2416_, lean_object* v_h_2417_, lean_object* v_k_2418_){
_start:
{
lean_object* v___x_2419_; 
v___x_2419_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2416_, v_k_2418_);
return v___x_2419_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___boxed(lean_object* v_motive_2420_, lean_object* v_ctorIdx_2421_, lean_object* v_t_2422_, lean_object* v_h_2423_, lean_object* v_k_2424_){
_start:
{
lean_object* v_res_2425_; 
v_res_2425_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim(v_motive_2420_, v_ctorIdx_2421_, v_t_2422_, v_h_2423_, v_k_2424_);
lean_dec(v_ctorIdx_2421_);
return v_res_2425_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_code_elim___redArg(lean_object* v_t_2426_, lean_object* v_code_2427_){
_start:
{
lean_object* v___x_2428_; 
v___x_2428_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2426_, v_code_2427_);
return v___x_2428_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_code_elim(lean_object* v_motive_2429_, lean_object* v_t_2430_, lean_object* v_h_2431_, lean_object* v_code_2432_){
_start:
{
lean_object* v___x_2433_; 
v___x_2433_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2430_, v_code_2432_);
return v___x_2433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_goal_elim___redArg(lean_object* v_t_2434_, lean_object* v_goal_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2434_, v_goal_2435_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_goal_elim(lean_object* v_motive_2437_, lean_object* v_t_2438_, lean_object* v_h_2439_, lean_object* v_goal_2440_){
_start:
{
lean_object* v___x_2441_; 
v___x_2441_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2438_, v_goal_2440_);
return v___x_2441_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_widget_elim___redArg(lean_object* v_t_2442_, lean_object* v_widget_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2442_, v_widget_2443_);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_widget_elim(lean_object* v_motive_2445_, lean_object* v_t_2446_, lean_object* v_h_2447_, lean_object* v_widget_2448_){
_start:
{
lean_object* v___x_2449_; 
v___x_2449_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2446_, v_widget_2448_);
return v___x_2449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_trace_elim___redArg(lean_object* v_t_2450_, lean_object* v_trace_2451_){
_start:
{
lean_object* v___x_2452_; 
v___x_2452_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2450_, v_trace_2451_);
return v___x_2452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_trace_elim(lean_object* v_motive_2453_, lean_object* v_t_2454_, lean_object* v_h_2455_, lean_object* v_trace_2456_){
_start:
{
lean_object* v___x_2457_; 
v___x_2457_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_EmbedFmt_ctorElim___redArg(v_t_2454_, v_trace_2456_);
return v___x_2457_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0(void){
_start:
{
lean_object* v___x_2458_; 
v___x_2458_ = l_Array_instInhabited___redArg();
return v___x_2458_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1(void){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = lean_obj_once(&l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0, &l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0_once, _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__0);
v___x_2460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2460_, 0, v___x_2459_);
return v___x_2460_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2(void){
_start:
{
lean_object* v___x_2461_; uint8_t v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v___x_2461_ = lean_obj_once(&l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1, &l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1_once, _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__1);
v___x_2462_ = 0;
v___x_2463_ = lean_box(0);
v___x_2464_ = lean_box(0);
v___x_2465_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_2465_, 0, v___x_2464_);
lean_ctor_set(v___x_2465_, 1, v___x_2463_);
lean_ctor_set(v___x_2465_, 2, v___x_2461_);
lean_ctor_set_uint8(v___x_2465_, sizeof(void*)*3, v___x_2462_);
return v___x_2465_;
}
}
static lean_object* _init_l_Lean_Widget_instInhabitedEmbedFmt_default(void){
_start:
{
lean_object* v___x_2466_; 
v___x_2466_ = lean_obj_once(&l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2, &l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2_once, _init_l_Lean_Widget_instInhabitedEmbedFmt_default___closed__2);
return v___x_2466_;
}
}
static lean_object* _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_instInhabitedEmbedFmt(void){
_start:
{
lean_object* v___x_2467_; 
v___x_2467_ = l_Lean_Widget_instInhabitedEmbedFmt_default;
return v___x_2467_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(lean_object* v_e_2468_, lean_object* v_a_2469_){
_start:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; uint8_t v_tag_2474_; 
v___x_2471_ = lean_array_get_size(v_a_2469_);
v___x_2472_ = lean_array_push(v_a_2469_, v_e_2468_);
v___x_2473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2471_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v_tag_2474_ = 0;
struct lean_results_1 _res = {v___x_2473_, v_tag_2474_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed___boxed(lean_object* v_e_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_){
_start:
{
lean_object* v_res_2478_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(v_e_2475_, v_a_2476_);
v_res_2478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2478_, 0, _res.v0);
}
return v_res_2478_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(lean_object* v_a_2479_){
_start:
{
switch(lean_obj_tag(v_a_2479_))
{
case 4:
{
lean_object* v_indent_2480_; lean_object* v_f_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2489_; 
v_indent_2480_ = lean_ctor_get(v_a_2479_, 0);
v_f_2481_ = lean_ctor_get(v_a_2479_, 1);
v_isSharedCheck_2489_ = !lean_is_exclusive(v_a_2479_);
if (v_isSharedCheck_2489_ == 0)
{
v___x_2483_ = v_a_2479_;
v_isShared_2484_ = v_isSharedCheck_2489_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_f_2481_);
lean_inc(v_indent_2480_);
lean_dec(v_a_2479_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2489_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v___x_2485_; lean_object* v___x_2487_; 
v___x_2485_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_f_2481_);
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 1, v___x_2485_);
v___x_2487_ = v___x_2483_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v_indent_2480_);
lean_ctor_set(v_reuseFailAlloc_2488_, 1, v___x_2485_);
v___x_2487_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
return v___x_2487_;
}
}
}
case 5:
{
lean_object* v_a_2490_; lean_object* v_a_2491_; lean_object* v___x_2493_; uint8_t v_isShared_2494_; uint8_t v_isSharedCheck_2500_; 
v_a_2490_ = lean_ctor_get(v_a_2479_, 0);
v_a_2491_ = lean_ctor_get(v_a_2479_, 1);
v_isSharedCheck_2500_ = !lean_is_exclusive(v_a_2479_);
if (v_isSharedCheck_2500_ == 0)
{
v___x_2493_ = v_a_2479_;
v_isShared_2494_ = v_isSharedCheck_2500_;
goto v_resetjp_2492_;
}
else
{
lean_inc(v_a_2491_);
lean_inc(v_a_2490_);
lean_dec(v_a_2479_);
v___x_2493_ = lean_box(0);
v_isShared_2494_ = v_isSharedCheck_2500_;
goto v_resetjp_2492_;
}
v_resetjp_2492_:
{
lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2495_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_a_2490_);
v___x_2496_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_a_2491_);
if (v_isShared_2494_ == 0)
{
lean_ctor_set(v___x_2493_, 1, v___x_2496_);
lean_ctor_set(v___x_2493_, 0, v___x_2495_);
v___x_2498_ = v___x_2493_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v___x_2495_);
lean_ctor_set(v_reuseFailAlloc_2499_, 1, v___x_2496_);
v___x_2498_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
return v___x_2498_;
}
}
}
case 6:
{
lean_object* v_a_2501_; uint8_t v_behavior_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2510_; 
v_a_2501_ = lean_ctor_get(v_a_2479_, 0);
v_behavior_2502_ = lean_ctor_get_uint8(v_a_2479_, sizeof(void*)*1);
v_isSharedCheck_2510_ = !lean_is_exclusive(v_a_2479_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2504_ = v_a_2479_;
v_isShared_2505_ = v_isSharedCheck_2510_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_a_2501_);
lean_dec(v_a_2479_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2510_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2506_; lean_object* v___x_2508_; 
v___x_2506_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_a_2501_);
if (v_isShared_2505_ == 0)
{
lean_ctor_set(v___x_2504_, 0, v___x_2506_);
v___x_2508_ = v___x_2504_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v___x_2506_);
lean_ctor_set_uint8(v_reuseFailAlloc_2509_, sizeof(void*)*1, v_behavior_2502_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
return v___x_2508_;
}
}
}
case 7:
{
lean_object* v_a_2511_; 
v_a_2511_ = lean_ctor_get(v_a_2479_, 1);
lean_inc(v_a_2511_);
lean_dec_ref_known(v_a_2479_, 2);
v_a_2479_ = v_a_2511_;
goto _start;
}
default: 
{
return v_a_2479_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo(lean_object* v_nCtx_2521_, lean_object* v_ctx_2522_){
_start:
{
lean_object* v_env_2523_; lean_object* v_mctx_2524_; lean_object* v_opts_2525_; lean_object* v_currNamespace_2526_; lean_object* v_openDecls_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; 
v_env_2523_ = lean_ctor_get(v_ctx_2522_, 0);
v_mctx_2524_ = lean_ctor_get(v_ctx_2522_, 1);
v_opts_2525_ = lean_ctor_get(v_ctx_2522_, 3);
v_currNamespace_2526_ = lean_ctor_get(v_nCtx_2521_, 0);
v_openDecls_2527_ = lean_ctor_get(v_nCtx_2521_, 1);
v___x_2528_ = lean_box(0);
v___x_2529_ = l_Lean_instInhabitedFileMap_default;
v___x_2530_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__2));
lean_inc(v_openDecls_2527_);
lean_inc(v_currNamespace_2526_);
lean_inc_ref(v_opts_2525_);
lean_inc_ref(v_mctx_2524_);
lean_inc_ref(v_env_2523_);
v___x_2531_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_2531_, 0, v_env_2523_);
lean_ctor_set(v___x_2531_, 1, v___x_2528_);
lean_ctor_set(v___x_2531_, 2, v___x_2529_);
lean_ctor_set(v___x_2531_, 3, v_mctx_2524_);
lean_ctor_set(v___x_2531_, 4, v_opts_2525_);
lean_ctor_set(v___x_2531_, 5, v_currNamespace_2526_);
lean_ctor_set(v___x_2531_, 6, v_openDecls_2527_);
lean_ctor_set(v___x_2531_, 7, v___x_2530_);
v___x_2532_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___closed__3));
v___x_2533_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2533_, 0, v___x_2531_);
lean_ctor_set(v___x_2533_, 1, v___x_2528_);
lean_ctor_set(v___x_2533_, 2, v___x_2532_);
return v___x_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo___boxed(lean_object* v_nCtx_2534_, lean_object* v_ctx_2535_){
_start:
{
lean_object* v_res_2536_; 
v_res_2536_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo(v_nCtx_2534_, v_ctx_2535_);
lean_dec_ref(v_ctx_2535_);
lean_dec_ref(v_nCtx_2534_);
return v_res_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0___redArg(lean_object* v_a_2537_, lean_object* v_b_2538_){
_start:
{
lean_object* v_array_2539_; lean_object* v_start_2540_; lean_object* v_stop_2541_; lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2554_; 
v_array_2539_ = lean_ctor_get(v_a_2537_, 0);
v_start_2540_ = lean_ctor_get(v_a_2537_, 1);
v_stop_2541_ = lean_ctor_get(v_a_2537_, 2);
v_isSharedCheck_2554_ = !lean_is_exclusive(v_a_2537_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2543_ = v_a_2537_;
v_isShared_2544_ = v_isSharedCheck_2554_;
goto v_resetjp_2542_;
}
else
{
lean_inc(v_stop_2541_);
lean_inc(v_start_2540_);
lean_inc(v_array_2539_);
lean_dec(v_a_2537_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2554_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
uint8_t v___x_2545_; 
v___x_2545_ = lean_nat_dec_lt(v_start_2540_, v_stop_2541_);
if (v___x_2545_ == 0)
{
lean_del_object(v___x_2543_);
lean_dec(v_stop_2541_);
lean_dec(v_start_2540_);
lean_dec_ref(v_array_2539_);
return v_b_2538_;
}
else
{
lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2549_; 
v___x_2546_ = lean_unsigned_to_nat(1u);
v___x_2547_ = lean_nat_add(v_start_2540_, v___x_2546_);
lean_inc_ref(v_array_2539_);
if (v_isShared_2544_ == 0)
{
lean_ctor_set(v___x_2543_, 1, v___x_2547_);
v___x_2549_ = v___x_2543_;
goto v_reusejp_2548_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v_array_2539_);
lean_ctor_set(v_reuseFailAlloc_2553_, 1, v___x_2547_);
lean_ctor_set(v_reuseFailAlloc_2553_, 2, v_stop_2541_);
v___x_2549_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2548_;
}
v_reusejp_2548_:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2550_ = lean_array_fget(v_array_2539_, v_start_2540_);
lean_dec(v_start_2540_);
lean_dec_ref(v_array_2539_);
v___x_2551_ = lean_array_push(v_b_2538_, v___x_2550_);
v_a_2537_ = v___x_2549_;
v_b_2538_ = v___x_2551_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren(lean_object* v_cls_2561_, lean_object* v_blockSize_2562_, lean_object* v_children_2563_){
_start:
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = lean_unsigned_to_nat(0u);
v___x_2565_ = lean_nat_dec_lt(v___x_2564_, v_blockSize_2562_);
if (v___x_2565_ == 0)
{
lean_object* v___x_2566_; 
lean_dec(v_cls_2561_);
v___x_2566_ = l_Subarray_copy___redArg(v_children_2563_);
return v___x_2566_;
}
else
{
lean_object* v_start_2567_; lean_object* v_stop_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v_start_2567_ = lean_ctor_get(v_children_2563_, 1);
v_stop_2568_ = lean_ctor_get(v_children_2563_, 2);
v___x_2569_ = lean_unsigned_to_nat(1u);
v___x_2570_ = lean_nat_add(v_blockSize_2562_, v___x_2569_);
v___x_2571_ = lean_nat_sub(v_stop_2568_, v_start_2567_);
v___x_2572_ = lean_nat_dec_lt(v___x_2570_, v___x_2571_);
lean_dec(v___x_2570_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; 
lean_dec(v___x_2571_);
lean_dec(v_cls_2561_);
v___x_2573_ = l_Subarray_copy___redArg(v_children_2563_);
return v___x_2573_;
}
else
{
lean_object* v___x_2574_; lean_object* v_more_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; double v___x_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; 
lean_inc_ref(v_children_2563_);
v___x_2574_ = l_Subarray_drop___redArg(v_children_2563_, v_blockSize_2562_);
lean_inc(v_cls_2561_);
v_more_2575_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren(v_cls_2561_, v_blockSize_2562_, v___x_2574_);
v___x_2576_ = l_Subarray_take___redArg(v_children_2563_, v_blockSize_2562_);
v___x_2577_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__0));
v___x_2578_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0___redArg(v___x_2576_, v___x_2577_);
v___x_2579_ = lean_box(0);
v___x_2580_ = lean_float_of_bits(0ULL);
v___x_2581_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__1));
v___x_2582_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2582_, 0, v_cls_2561_);
lean_ctor_set(v___x_2582_, 1, v___x_2579_);
lean_ctor_set(v___x_2582_, 2, v___x_2581_);
lean_ctor_set_float(v___x_2582_, sizeof(void*)*3, v___x_2580_);
lean_ctor_set_float(v___x_2582_, sizeof(void*)*3 + 8, v___x_2580_);
lean_ctor_set_uint8(v___x_2582_, sizeof(void*)*3 + 16, v___x_2565_);
v___x_2583_ = lean_nat_sub(v___x_2571_, v_blockSize_2562_);
lean_dec(v___x_2571_);
v___x_2584_ = l_Nat_reprFast(v___x_2583_);
lean_dec(v___x_2583_);
v___x_2585_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2585_, 0, v___x_2584_);
v___x_2586_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___closed__3));
v___x_2587_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2585_);
lean_ctor_set(v___x_2587_, 1, v___x_2586_);
v___x_2588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2588_, 0, v___x_2587_);
v___x_2589_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2589_, 0, v___x_2582_);
lean_ctor_set(v___x_2589_, 1, v___x_2588_);
lean_ctor_set(v___x_2589_, 2, v_more_2575_);
v___x_2590_ = lean_array_push(v___x_2578_, v___x_2589_);
return v___x_2590_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren___boxed(lean_object* v_cls_2591_, lean_object* v_blockSize_2592_, lean_object* v_children_2593_){
_start:
{
lean_object* v_res_2594_; 
v_res_2594_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren(v_cls_2591_, v_blockSize_2592_, v_children_2593_);
lean_dec(v_blockSize_2592_);
return v_res_2594_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0(lean_object* v_inst_2595_, lean_object* v_R_2596_, lean_object* v_a_2597_, lean_object* v_b_2598_){
_start:
{
lean_object* v___x_2599_; 
v___x_2599_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren_spec__0___redArg(v_a_2597_, v_b_2598_);
return v___x_2599_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__0(lean_object* v_a_2600_){
_start:
{
lean_object* v___x_2601_; 
v___x_2601_ = lean_nat_to_int(v_a_2600_);
return v___x_2601_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3(lean_object* v_opts_2602_, lean_object* v_opt_2603_){
_start:
{
lean_object* v_name_2604_; lean_object* v_map_2605_; lean_object* v___x_2606_; 
v_name_2604_ = lean_ctor_get(v_opt_2603_, 0);
v_map_2605_ = lean_ctor_get(v_opts_2602_, 0);
v___x_2606_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2605_, v_name_2604_);
if (!lean_is_scalar(v___x_2606_))
{
lean_object* v_val_2608_; lean_object* v___x_2610_; uint8_t v_isShared_2611_; uint8_t v_isSharedCheck_2617_; 
v_val_2608_ = lean_ctor_get(v___x_2606_, 0);
v_isSharedCheck_2617_ = !lean_is_exclusive(v___x_2606_);
if (v_isSharedCheck_2617_ == 0)
{
v___x_2610_ = v___x_2606_;
v_isShared_2611_ = v_isSharedCheck_2617_;
goto v_resetjp_2609_;
}
else
{
lean_inc(v_val_2608_);
lean_dec(v___x_2606_);
v___x_2610_ = lean_box(0);
v_isShared_2611_ = v_isSharedCheck_2617_;
goto v_resetjp_2609_;
}
v_resetjp_2609_:
{
if (lean_obj_tag(v_val_2608_) == 3)
{
lean_object* v_v_2612_; lean_object* v___x_2614_; 
v_v_2612_ = lean_ctor_get(v_val_2608_, 0);
lean_inc(v_v_2612_);
lean_dec_ref_known(v_val_2608_, 1);
if (v_isShared_2611_ == 0)
{
lean_ctor_set(v___x_2610_, 0, v_v_2612_);
v___x_2614_ = v___x_2610_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_v_2612_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
else
{
lean_object* v___x_2616_; 
lean_del_object(v___x_2610_);
lean_dec(v_val_2608_);
v___x_2616_ = lean_box(0);
return v___x_2616_;
}
}
}
else
{
lean_object* v___x_2607_; 
v___x_2607_ = lean_box(0);
return v___x_2607_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3___boxed(lean_object* v_opts_2618_, lean_object* v_opt_2619_){
_start:
{
lean_object* v_res_2620_; 
v_res_2620_ = l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3(v_opts_2618_, v_opt_2619_);
lean_dec_ref(v_opt_2619_);
lean_dec_ref(v_opts_2618_);
return v_res_2620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2(lean_object* v_a_2621_, lean_object* v_nCtx_2622_, size_t v_sz_2623_, size_t v_i_2624_, lean_object* v_bs_2625_){
_start:
{
uint8_t v___x_2626_; 
v___x_2626_ = lean_usize_dec_lt(v_i_2624_, v_sz_2623_);
if (v___x_2626_ == 0)
{
lean_dec_ref(v_nCtx_2622_);
return v_bs_2625_;
}
else
{
lean_object* v_v_2627_; lean_object* v___x_2628_; lean_object* v_bs_x27_2629_; lean_object* v___y_2631_; 
v_v_2627_ = lean_array_uget(v_bs_2625_, v_i_2624_);
v___x_2628_ = lean_unsigned_to_nat(0u);
v_bs_x27_2629_ = lean_array_uset(v_bs_2625_, v_i_2624_, v___x_2628_);
if (!lean_is_scalar(v_a_2621_))
{
lean_object* v_val_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; 
v_val_2637_ = lean_ctor_get(v_a_2621_, 0);
lean_inc(v_val_2637_);
v___x_2638_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2638_, 0, v_val_2637_);
lean_ctor_set(v___x_2638_, 1, v_v_2627_);
lean_inc_ref(v_nCtx_2622_);
v___x_2639_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2639_, 0, v_nCtx_2622_);
lean_ctor_set(v___x_2639_, 1, v___x_2638_);
v___y_2631_ = v___x_2639_;
goto v___jp_2630_;
}
else
{
lean_object* v___x_2636_; 
lean_inc_ref(v_nCtx_2622_);
v___x_2636_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2636_, 0, v_nCtx_2622_);
lean_ctor_set(v___x_2636_, 1, v_v_2627_);
v___y_2631_ = v___x_2636_;
goto v___jp_2630_;
}
v___jp_2630_:
{
size_t v___x_2632_; size_t v___x_2633_; lean_object* v___x_2634_; 
v___x_2632_ = ((size_t)1ULL);
v___x_2633_ = lean_usize_add(v_i_2624_, v___x_2632_);
v___x_2634_ = lean_array_uset(v_bs_x27_2629_, v_i_2624_, v___y_2631_);
v_i_2624_ = v___x_2633_;
v_bs_2625_ = v___x_2634_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2___boxed(lean_object* v_a_2640_, lean_object* v_nCtx_2641_, lean_object* v_sz_2642_, lean_object* v_i_2643_, lean_object* v_bs_2644_){
_start:
{
size_t v_sz_boxed_2645_; size_t v_i_boxed_2646_; lean_object* v_res_2647_; 
v_sz_boxed_2645_ = lean_unbox_usize(v_sz_2642_);
lean_dec(v_sz_2642_);
v_i_boxed_2646_ = lean_unbox_usize(v_i_2643_);
lean_dec(v_i_2643_);
v_res_2647_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2(v_a_2640_, v_nCtx_2641_, v_sz_boxed_2645_, v_i_boxed_2646_, v_bs_2644_);
lean_dec(v_a_2640_);
return v_res_2647_;
}
}
static lean_object* _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6(void){
_start:
{
lean_object* v___x_2657_; lean_object* v___x_2658_; 
v___x_2657_ = lean_unsigned_to_nat(4u);
v___x_2658_ = lean_nat_to_int(v___x_2657_);
return v___x_2658_;
}
}
static lean_object* _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10(void){
_start:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; 
v___x_2663_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__9));
v___x_2664_ = lean_mk_io_user_error(v___x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(lean_object* v_nCtx_2665_, lean_object* v_a_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_){
_start:
{
switch(lean_ptr_tag(v_a_2667_))
{
case 0:
{
lean_object* v_a_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; uint8_t v_tag_2673_; 
lean_dec(v_a_2666_);
lean_dec_ref(v_nCtx_2665_);
v_a_2670_ = lean_ctor_get(v_a_2667_, 0);
lean_inc(v_a_2670_);
lean_dec_ref_known(v_a_2667_, 1);
v___x_2671_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_a_2670_);
v___x_2672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2671_);
lean_ctor_set(v___x_2672_, 1, v_a_2668_);
v_tag_2673_ = 0;
struct lean_results_1 _res = {v___x_2672_, v_tag_2673_};
return _res;
}
case 1:
{
lean_object* v_a_2674_; 
v_a_2674_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_a_2674_);
lean_dec_ref_known(v_a_2667_, 1);
if (!lean_is_scalar(v_a_2666_))
{
lean_object* v_fmt_2686_; lean_object* v_infos_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2710_; 
v_fmt_2686_ = lean_ctor_get(v_a_2674_, 0);
v_infos_2687_ = lean_ctor_get(v_a_2674_, 1);
v_isSharedCheck_2710_ = !lean_is_exclusive(v_a_2674_);
if (v_isSharedCheck_2710_ == 0)
{
v___x_2689_ = v_a_2674_;
v_isShared_2690_ = v_isSharedCheck_2710_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_infos_2687_);
lean_inc(v_fmt_2686_);
lean_dec(v_a_2674_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2710_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v_val_2691_; lean_object* v___x_2692_; lean_object* v___x_2694_; 
v_val_2691_ = lean_ctor_get(v_a_2666_, 0);
lean_inc(v_val_2691_);
lean_dec_ref_known(v_a_2666_, 1);
v___x_2692_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo(v_nCtx_2665_, v_val_2691_);
lean_dec(v_val_2691_);
lean_dec_ref(v_nCtx_2665_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set(v___x_2689_, 0, v___x_2692_);
v___x_2694_ = v___x_2689_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v___x_2692_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v_infos_2687_);
v___x_2694_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
lean_object* v___y_2695_; uint8_t v___y_2696_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(v___x_2694_, v_a_2668_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
lean_object* v_fst_2697_; lean_object* v_snd_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2707_; 
v_fst_2697_ = lean_ctor_get(v___y_2695_, 0);
v_snd_2698_ = lean_ctor_get(v___y_2695_, 1);
v_isSharedCheck_2707_ = !lean_is_exclusive(v___y_2695_);
if (v_isSharedCheck_2707_ == 0)
{
v___x_2700_ = v___y_2695_;
v_isShared_2701_ = v_isSharedCheck_2707_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_snd_2698_);
lean_inc(v_fst_2697_);
lean_dec(v___y_2695_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2707_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2702_; lean_object* v___x_2704_; 
v___x_2702_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2702_, 0, v_fst_2697_);
lean_ctor_set(v___x_2702_, 1, v_fmt_2686_);
if (v_isShared_2701_ == 0)
{
lean_ctor_set(v___x_2700_, 0, v___x_2702_);
v___x_2704_ = v___x_2700_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2706_; 
v_reuseFailAlloc_2706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2706_, 0, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2706_, 1, v_snd_2698_);
v___x_2704_ = v_reuseFailAlloc_2706_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
uint8_t v_tag_2705_; 
v_tag_2705_ = 0;
struct lean_results_1 _res = {v___x_2704_, v_tag_2705_};
return _res;
}
}
}
else
{
uint8_t v_tag_2708_; 
lean_dec(v_fmt_2686_);
v_tag_2708_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2708_};
return _res;
}
}
}
}
else
{
lean_object* v_fmt_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2684_; 
lean_dec_ref(v_nCtx_2665_);
v_fmt_2675_ = lean_ctor_get(v_a_2674_, 0);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_a_2674_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; 
v_unused_2685_ = lean_ctor_get(v_a_2674_, 1);
lean_dec(v_unused_2685_);
v___x_2677_ = v_a_2674_;
v_isShared_2678_ = v_isSharedCheck_2684_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_fmt_2675_);
lean_dec(v_a_2674_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2684_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2679_; lean_object* v___x_2681_; 
v___x_2679_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_stripTags(v_fmt_2675_);
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 1, v_a_2668_);
lean_ctor_set(v___x_2677_, 0, v___x_2679_);
v___x_2681_ = v___x_2677_;
goto v_reusejp_2680_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2679_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_a_2668_);
v___x_2681_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2680_;
}
v_reusejp_2680_:
{
uint8_t v_tag_2682_; 
v_tag_2682_ = 0;
struct lean_results_1 _res = {v___x_2681_, v_tag_2682_};
return _res;
}
}
}
}
case 2:
{
if (!lean_is_scalar(v_a_2666_))
{
lean_object* v_val_2725_; lean_object* v_a_2726_; lean_object* v_lctx_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___y_2730_; uint8_t v___y_2731_; 
v_val_2725_ = lean_ctor_get(v_a_2666_, 0);
lean_inc(v_val_2725_);
lean_dec_ref_known(v_a_2666_, 1);
v_a_2726_ = lean_ctor_get(v_a_2667_, 0);
lean_inc(v_a_2726_);
lean_dec_ref_known(v_a_2667_, 1);
v_lctx_2727_ = lean_ctor_get(v_val_2725_, 2);
lean_inc_ref(v_lctx_2727_);
v___x_2728_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_mkContextInfo(v_nCtx_2665_, v_val_2725_);
lean_dec(v_val_2725_);
lean_dec_ref(v_nCtx_2665_);
v___x_2729_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2729_, 0, v___x_2728_);
lean_ctor_set(v___x_2729_, 1, v_lctx_2727_);
lean_ctor_set(v___x_2729_, 2, v_a_2726_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(v___x_2729_, v_a_2668_);
v___y_2730_ = _res.v0;
v___y_2731_ = _res.v1;
}
if (v___y_2731_ == 0)
{
lean_object* v_fst_2732_; lean_object* v_snd_2733_; lean_object* v___x_2735_; uint8_t v_isShared_2736_; uint8_t v_isSharedCheck_2743_; 
v_fst_2732_ = lean_ctor_get(v___y_2730_, 0);
v_snd_2733_ = lean_ctor_get(v___y_2730_, 1);
v_isSharedCheck_2743_ = !lean_is_exclusive(v___y_2730_);
if (v_isSharedCheck_2743_ == 0)
{
v___x_2735_ = v___y_2730_;
v_isShared_2736_ = v_isSharedCheck_2743_;
goto v_resetjp_2734_;
}
else
{
lean_inc(v_snd_2733_);
lean_inc(v_fst_2732_);
lean_dec(v___y_2730_);
v___x_2735_ = lean_box(0);
v_isShared_2736_ = v_isSharedCheck_2743_;
goto v_resetjp_2734_;
}
v_resetjp_2734_:
{
lean_object* v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2740_; 
v___x_2737_ = lean_box(0);
v___x_2738_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2738_, 0, v_fst_2732_);
lean_ctor_set(v___x_2738_, 1, v___x_2737_);
if (v_isShared_2736_ == 0)
{
lean_ctor_set(v___x_2735_, 0, v___x_2738_);
v___x_2740_ = v___x_2735_;
goto v_reusejp_2739_;
}
else
{
lean_object* v_reuseFailAlloc_2742_; 
v_reuseFailAlloc_2742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2742_, 0, v___x_2738_);
lean_ctor_set(v_reuseFailAlloc_2742_, 1, v_snd_2733_);
v___x_2740_ = v_reuseFailAlloc_2742_;
goto v_reusejp_2739_;
}
v_reusejp_2739_:
{
uint8_t v_tag_2741_; 
v_tag_2741_ = 0;
struct lean_results_1 _res = {v___x_2740_, v_tag_2741_};
return _res;
}
}
}
else
{
uint8_t v_tag_2744_; 
v_tag_2744_ = 1;
struct lean_results_1 _res = {v___y_2730_, v_tag_2744_};
return _res;
}
}
else
{
lean_object* v_a_2711_; lean_object* v___x_2713_; uint8_t v_isShared_2714_; uint8_t v_isSharedCheck_2724_; 
lean_dec_ref(v_nCtx_2665_);
v_a_2711_ = lean_ctor_get(v_a_2667_, 0);
v_isSharedCheck_2724_ = !lean_is_exclusive(v_a_2667_);
if (v_isSharedCheck_2724_ == 0)
{
v___x_2713_ = v_a_2667_;
v_isShared_2714_ = v_isSharedCheck_2724_;
goto v_resetjp_2712_;
}
else
{
lean_inc(v_a_2711_);
lean_dec(v_a_2667_);
v___x_2713_ = lean_box(0);
v_isShared_2714_ = v_isSharedCheck_2724_;
goto v_resetjp_2712_;
}
v_resetjp_2712_:
{
lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2719_; 
v___x_2715_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__1));
v___x_2716_ = l_Lean_mkMVar(v_a_2711_);
v___x_2717_ = lean_expr_dbg_to_string(v___x_2716_);
lean_dec_ref(v___x_2716_);
if (v_isShared_2714_ == 0)
{
lean_ctor_set_tag(v___x_2713_, 3);
lean_ctor_set(v___x_2713_, 0, v___x_2717_);
v___x_2719_ = v___x_2713_;
goto v_reusejp_2718_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v___x_2717_);
v___x_2719_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2718_;
}
v_reusejp_2718_:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; uint8_t v_tag_2722_; 
v___x_2720_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2720_, 0, v___x_2715_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
v___x_2721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2721_, 0, v___x_2720_);
lean_ctor_set(v___x_2721_, 1, v_a_2668_);
v_tag_2722_ = 0;
struct lean_results_1 _res = {v___x_2721_, v_tag_2722_};
return _res;
}
}
}
}
case 3:
{
lean_object* v_a_2745_; lean_object* v_a_2746_; lean_object* v___x_2748_; uint8_t v_isShared_2749_; uint8_t v_isSharedCheck_2778_; 
v_a_2745_ = lean_ctor_get(v_a_2667_, 0);
v_a_2746_ = lean_ctor_get(v_a_2667_, 1);
v_isSharedCheck_2778_ = !lean_is_exclusive(v_a_2667_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2748_ = v_a_2667_;
v_isShared_2749_ = v_isSharedCheck_2778_;
goto v_resetjp_2747_;
}
else
{
lean_inc(v_a_2746_);
lean_inc(v_a_2745_);
lean_dec(v_a_2667_);
v___x_2748_ = lean_box(0);
v_isShared_2749_ = v_isSharedCheck_2778_;
goto v_resetjp_2747_;
}
v_resetjp_2747_:
{
lean_object* v___y_2750_; uint8_t v___y_2751_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_a_2746_, v_a_2668_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
if (v___y_2751_ == 0)
{
lean_object* v_fst_2752_; lean_object* v_snd_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2777_; 
v_fst_2752_ = lean_ctor_get(v___y_2750_, 0);
v_snd_2753_ = lean_ctor_get(v___y_2750_, 1);
v_isSharedCheck_2777_ = !lean_is_exclusive(v___y_2750_);
if (v_isSharedCheck_2777_ == 0)
{
v___x_2755_ = v___y_2750_;
v_isShared_2756_ = v_isSharedCheck_2777_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_snd_2753_);
lean_inc(v_fst_2752_);
lean_dec(v___y_2750_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2777_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2758_; 
if (v_isShared_2756_ == 0)
{
lean_ctor_set_tag(v___x_2755_, 2);
lean_ctor_set(v___x_2755_, 1, v_fst_2752_);
lean_ctor_set(v___x_2755_, 0, v_a_2745_);
v___x_2758_ = v___x_2755_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v_a_2745_);
lean_ctor_set(v_reuseFailAlloc_2776_, 1, v_fst_2752_);
v___x_2758_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
lean_object* v___y_2759_; uint8_t v___y_2760_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(v___x_2758_, v_snd_2753_);
v___y_2759_ = _res.v0;
v___y_2760_ = _res.v1;
}
if (v___y_2760_ == 0)
{
lean_object* v_fst_2761_; lean_object* v_snd_2762_; lean_object* v___x_2764_; uint8_t v_isShared_2765_; uint8_t v_isSharedCheck_2774_; 
v_fst_2761_ = lean_ctor_get(v___y_2759_, 0);
v_snd_2762_ = lean_ctor_get(v___y_2759_, 1);
v_isSharedCheck_2774_ = !lean_is_exclusive(v___y_2759_);
if (v_isSharedCheck_2774_ == 0)
{
v___x_2764_ = v___y_2759_;
v_isShared_2765_ = v_isSharedCheck_2774_;
goto v_resetjp_2763_;
}
else
{
lean_inc(v_snd_2762_);
lean_inc(v_fst_2761_);
lean_dec(v___y_2759_);
v___x_2764_ = lean_box(0);
v_isShared_2765_ = v_isSharedCheck_2774_;
goto v_resetjp_2763_;
}
v_resetjp_2763_:
{
lean_object* v___x_2766_; lean_object* v___x_2768_; 
v___x_2766_ = lean_box(0);
if (v_isShared_2749_ == 0)
{
lean_ctor_set_tag(v___x_2748_, 7);
lean_ctor_set(v___x_2748_, 1, v___x_2766_);
lean_ctor_set(v___x_2748_, 0, v_fst_2761_);
v___x_2768_ = v___x_2748_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2773_; 
v_reuseFailAlloc_2773_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2773_, 0, v_fst_2761_);
lean_ctor_set(v_reuseFailAlloc_2773_, 1, v___x_2766_);
v___x_2768_ = v_reuseFailAlloc_2773_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
lean_object* v___x_2770_; 
if (v_isShared_2765_ == 0)
{
lean_ctor_set(v___x_2764_, 0, v___x_2768_);
v___x_2770_ = v___x_2764_;
goto v_reusejp_2769_;
}
else
{
lean_object* v_reuseFailAlloc_2772_; 
v_reuseFailAlloc_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2772_, 0, v___x_2768_);
lean_ctor_set(v_reuseFailAlloc_2772_, 1, v_snd_2762_);
v___x_2770_ = v_reuseFailAlloc_2772_;
goto v_reusejp_2769_;
}
v_reusejp_2769_:
{
uint8_t v_tag_2771_; 
v_tag_2771_ = 0;
struct lean_results_1 _res = {v___x_2770_, v_tag_2771_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2775_; 
lean_del_object(v___x_2748_);
v_tag_2775_ = 1;
struct lean_results_1 _res = {v___y_2759_, v_tag_2775_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_2748_);
lean_dec_ref(v_a_2745_);
struct lean_results_1 _res = {v___y_2750_, v___y_2751_};
return _res;
}
}
}
case 4:
{
lean_object* v_a_2779_; lean_object* v_a_2780_; lean_object* v___x_2781_; 
lean_dec(v_a_2666_);
v_a_2779_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_a_2779_);
v_a_2780_ = lean_ctor_get(v_a_2667_, 1);
lean_inc_ref(v_a_2780_);
lean_dec_ref_known(v_a_2667_, 2);
v___x_2781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2781_, 0, v_a_2779_);
v_a_2666_ = v___x_2781_;
v_a_2667_ = v_a_2780_;
goto _start;
}
case 5:
{
lean_object* v_a_2784_; lean_object* v_a_2785_; 
lean_dec_ref(v_nCtx_2665_);
v_a_2784_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_a_2784_);
v_a_2785_ = lean_ctor_get(v_a_2667_, 1);
lean_inc_ref(v_a_2785_);
lean_dec_ref_known(v_a_2667_, 2);
v_nCtx_2665_ = v_a_2784_;
v_a_2667_ = v_a_2785_;
goto _start;
}
case 6:
{
lean_object* v_a_2788_; lean_object* v_a_2789_; lean_object* v___x_2791_; uint8_t v_isShared_2792_; uint8_t v_isSharedCheck_2809_; 
v_a_2788_ = lean_ctor_get(v_a_2667_, 0);
v_a_2789_ = lean_ctor_get(v_a_2667_, 1);
v_isSharedCheck_2809_ = !lean_is_exclusive(v_a_2667_);
if (v_isSharedCheck_2809_ == 0)
{
v___x_2791_ = v_a_2667_;
v_isShared_2792_ = v_isSharedCheck_2809_;
goto v_resetjp_2790_;
}
else
{
lean_inc(v_a_2789_);
lean_inc(v_a_2788_);
lean_dec(v_a_2667_);
v___x_2791_ = lean_box(0);
v_isShared_2792_ = v_isSharedCheck_2809_;
goto v_resetjp_2790_;
}
v_resetjp_2790_:
{
lean_object* v___y_2793_; uint8_t v___y_2794_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_a_2789_, v_a_2668_);
v___y_2793_ = _res.v0;
v___y_2794_ = _res.v1;
}
if (v___y_2794_ == 0)
{
lean_object* v_fst_2795_; lean_object* v_snd_2796_; lean_object* v___x_2798_; uint8_t v_isShared_2799_; uint8_t v_isSharedCheck_2808_; 
v_fst_2795_ = lean_ctor_get(v___y_2793_, 0);
v_snd_2796_ = lean_ctor_get(v___y_2793_, 1);
v_isSharedCheck_2808_ = !lean_is_exclusive(v___y_2793_);
if (v_isSharedCheck_2808_ == 0)
{
v___x_2798_ = v___y_2793_;
v_isShared_2799_ = v_isSharedCheck_2808_;
goto v_resetjp_2797_;
}
else
{
lean_inc(v_snd_2796_);
lean_inc(v_fst_2795_);
lean_dec(v___y_2793_);
v___x_2798_ = lean_box(0);
v_isShared_2799_ = v_isSharedCheck_2808_;
goto v_resetjp_2797_;
}
v_resetjp_2797_:
{
lean_object* v___x_2800_; lean_object* v___x_2802_; 
v___x_2800_ = lean_nat_to_int(v_a_2788_);
if (v_isShared_2792_ == 0)
{
lean_ctor_set_tag(v___x_2791_, 4);
lean_ctor_set(v___x_2791_, 1, v_fst_2795_);
lean_ctor_set(v___x_2791_, 0, v___x_2800_);
v___x_2802_ = v___x_2791_;
goto v_reusejp_2801_;
}
else
{
lean_object* v_reuseFailAlloc_2807_; 
v_reuseFailAlloc_2807_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2807_, 0, v___x_2800_);
lean_ctor_set(v_reuseFailAlloc_2807_, 1, v_fst_2795_);
v___x_2802_ = v_reuseFailAlloc_2807_;
goto v_reusejp_2801_;
}
v_reusejp_2801_:
{
lean_object* v___x_2804_; 
if (v_isShared_2799_ == 0)
{
lean_ctor_set(v___x_2798_, 0, v___x_2802_);
v___x_2804_ = v___x_2798_;
goto v_reusejp_2803_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_snd_2796_);
v___x_2804_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2803_;
}
v_reusejp_2803_:
{
uint8_t v_tag_2805_; 
v_tag_2805_ = 0;
struct lean_results_1 _res = {v___x_2804_, v_tag_2805_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_2791_);
lean_dec(v_a_2788_);
struct lean_results_1 _res = {v___y_2793_, v___y_2794_};
return _res;
}
}
}
case 7:
{
lean_object* v_a_2810_; lean_object* v___y_2811_; uint8_t v___y_2812_; 
v_a_2810_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_a_2810_);
lean_dec_ref_known(v_a_2667_, 1);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_a_2810_, v_a_2668_);
v___y_2811_ = _res.v0;
v___y_2812_ = _res.v1;
}
if (v___y_2812_ == 0)
{
lean_object* v_fst_2813_; lean_object* v_snd_2814_; lean_object* v___x_2816_; uint8_t v_isShared_2817_; uint8_t v_isSharedCheck_2824_; 
v_fst_2813_ = lean_ctor_get(v___y_2811_, 0);
v_snd_2814_ = lean_ctor_get(v___y_2811_, 1);
v_isSharedCheck_2824_ = !lean_is_exclusive(v___y_2811_);
if (v_isSharedCheck_2824_ == 0)
{
v___x_2816_ = v___y_2811_;
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
else
{
lean_inc(v_snd_2814_);
lean_inc(v_fst_2813_);
lean_dec(v___y_2811_);
v___x_2816_ = lean_box(0);
v_isShared_2817_ = v_isSharedCheck_2824_;
goto v_resetjp_2815_;
}
v_resetjp_2815_:
{
uint8_t v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2821_; 
v___x_2818_ = 0;
v___x_2819_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_2819_, 0, v_fst_2813_);
lean_ctor_set_uint8(v___x_2819_, sizeof(void*)*1, v___x_2818_);
if (v_isShared_2817_ == 0)
{
lean_ctor_set(v___x_2816_, 0, v___x_2819_);
v___x_2821_ = v___x_2816_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2819_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_snd_2814_);
v___x_2821_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
uint8_t v_tag_2822_; 
v_tag_2822_ = 0;
struct lean_results_1 _res = {v___x_2821_, v_tag_2822_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_2811_, v___y_2812_};
return _res;
}
}
case 8:
{
lean_object* v_a_2825_; lean_object* v_a_2826_; lean_object* v___y_2827_; uint8_t v___y_2828_; 
v_a_2825_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_a_2825_);
v_a_2826_ = lean_ctor_get(v_a_2667_, 1);
lean_inc_ref(v_a_2826_);
lean_dec_ref_known(v_a_2667_, 2);
lean_inc(v_a_2666_);
lean_inc_ref(v_nCtx_2665_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_a_2825_, v_a_2668_);
v___y_2827_ = _res.v0;
v___y_2828_ = _res.v1;
}
if (v___y_2828_ == 0)
{
lean_object* v_fst_2829_; lean_object* v_snd_2830_; lean_object* v___x_2832_; uint8_t v_isShared_2833_; uint8_t v_isSharedCheck_2849_; 
v_fst_2829_ = lean_ctor_get(v___y_2827_, 0);
v_snd_2830_ = lean_ctor_get(v___y_2827_, 1);
v_isSharedCheck_2849_ = !lean_is_exclusive(v___y_2827_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2832_ = v___y_2827_;
v_isShared_2833_ = v_isSharedCheck_2849_;
goto v_resetjp_2831_;
}
else
{
lean_inc(v_snd_2830_);
lean_inc(v_fst_2829_);
lean_dec(v___y_2827_);
v___x_2832_ = lean_box(0);
v_isShared_2833_ = v_isSharedCheck_2849_;
goto v_resetjp_2831_;
}
v_resetjp_2831_:
{
lean_object* v___y_2834_; uint8_t v___y_2835_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_a_2826_, v_snd_2830_);
v___y_2834_ = _res.v0;
v___y_2835_ = _res.v1;
}
if (v___y_2835_ == 0)
{
lean_object* v_fst_2836_; lean_object* v_snd_2837_; lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2848_; 
v_fst_2836_ = lean_ctor_get(v___y_2834_, 0);
v_snd_2837_ = lean_ctor_get(v___y_2834_, 1);
v_isSharedCheck_2848_ = !lean_is_exclusive(v___y_2834_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2839_ = v___y_2834_;
v_isShared_2840_ = v_isSharedCheck_2848_;
goto v_resetjp_2838_;
}
else
{
lean_inc(v_snd_2837_);
lean_inc(v_fst_2836_);
lean_dec(v___y_2834_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2848_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v___x_2842_; 
if (v_isShared_2833_ == 0)
{
lean_ctor_set_tag(v___x_2832_, 5);
lean_ctor_set(v___x_2832_, 1, v_fst_2836_);
v___x_2842_ = v___x_2832_;
goto v_reusejp_2841_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v_fst_2829_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v_fst_2836_);
v___x_2842_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2841_;
}
v_reusejp_2841_:
{
lean_object* v___x_2844_; 
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2842_);
v___x_2844_ = v___x_2839_;
goto v_reusejp_2843_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v___x_2842_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_snd_2837_);
v___x_2844_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2843_;
}
v_reusejp_2843_:
{
uint8_t v_tag_2845_; 
v_tag_2845_ = 0;
struct lean_results_1 _res = {v___x_2844_, v_tag_2845_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_2832_);
lean_dec(v_fst_2829_);
struct lean_results_1 _res = {v___y_2834_, v___y_2835_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_2826_);
lean_dec(v_a_2666_);
lean_dec_ref(v_nCtx_2665_);
struct lean_results_1 _res = {v___y_2827_, v___y_2828_};
return _res;
}
}
case 10:
{
lean_object* v_data_2850_; lean_object* v_msg_2851_; lean_object* v_children_2852_; lean_object* v_cls_2853_; lean_object* v_result_x3f_2854_; double v_startTime_2855_; double v_stopTime_2856_; uint8_t v_collapsed_2857_; lean_object* v___y_2859_; lean_object* v_nodes_2860_; lean_object* v___y_2861_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2890_; lean_object* v___y_2891_; lean_object* v___y_2892_; lean_object* v___y_2893_; lean_object* v___y_2894_; lean_object* v___y_2900_; lean_object* v___y_2901_; lean_object* v___y_2902_; lean_object* v___y_2903_; lean_object* v_header_2907_; lean_object* v___y_2908_; uint8_t v___x_2920_; 
v_data_2850_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_data_2850_);
v_msg_2851_ = lean_ctor_get(v_a_2667_, 1);
lean_inc_ref(v_msg_2851_);
v_children_2852_ = lean_ctor_get(v_a_2667_, 2);
lean_inc_ref(v_children_2852_);
lean_dec_ref_known(v_a_2667_, 3);
v_cls_2853_ = lean_ctor_get(v_data_2850_, 0);
lean_inc(v_cls_2853_);
v_result_x3f_2854_ = lean_ctor_get(v_data_2850_, 1);
lean_inc(v_result_x3f_2854_);
v_startTime_2855_ = lean_ctor_get_float(v_data_2850_, sizeof(void*)*3);
v_stopTime_2856_ = lean_ctor_get_float(v_data_2850_, sizeof(void*)*3 + 8);
v_collapsed_2857_ = lean_ctor_get_uint8(v_data_2850_, sizeof(void*)*3 + 16);
lean_dec_ref(v_data_2850_);
v___x_2920_ = l_Lean_Name_isAnonymous(v_cls_2853_);
if (v___x_2920_ == 0)
{
lean_object* v___y_2921_; uint8_t v___y_2922_; 
lean_inc(v_a_2666_);
lean_inc_ref(v_nCtx_2665_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2665_, v_a_2666_, v_msg_2851_, v_a_2668_);
v___y_2921_ = _res.v0;
v___y_2922_ = _res.v1;
}
if (v___y_2922_ == 0)
{
lean_object* v_fst_2923_; lean_object* v_snd_2924_; lean_object* v___x_2926_; uint8_t v_isShared_2927_; uint8_t v_isSharedCheck_2957_; 
v_fst_2923_ = lean_ctor_get(v___y_2921_, 0);
v_snd_2924_ = lean_ctor_get(v___y_2921_, 1);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___y_2921_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2926_ = v___y_2921_;
v_isShared_2927_ = v_isSharedCheck_2957_;
goto v_resetjp_2925_;
}
else
{
lean_inc(v_snd_2924_);
lean_inc(v_fst_2923_);
lean_dec(v___y_2921_);
v___x_2926_ = lean_box(0);
v_isShared_2927_ = v_isSharedCheck_2957_;
goto v_resetjp_2925_;
}
v_resetjp_2925_:
{
lean_object* v___y_2929_; lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2942_ = lean_obj_once(&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6, &l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6_once, _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__6);
v___x_2943_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2943_, 0, v___x_2942_);
lean_ctor_set(v___x_2943_, 1, v_fst_2923_);
if (!lean_is_scalar(v_result_x3f_2854_))
{
lean_object* v_val_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2956_; 
v_val_2944_ = lean_ctor_get(v_result_x3f_2854_, 0);
v_isSharedCheck_2956_ = !lean_is_exclusive(v_result_x3f_2854_);
if (v_isSharedCheck_2956_ == 0)
{
v___x_2946_ = v_result_x3f_2854_;
v_isShared_2947_ = v_isSharedCheck_2956_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_val_2944_);
lean_dec(v_result_x3f_2854_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2956_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
uint8_t v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2951_; 
v___x_2948_ = lean_unbox(v_val_2944_);
lean_dec(v_val_2944_);
v___x_2949_ = l_Lean_TraceResult_toEmoji(v___x_2948_);
if (v_isShared_2947_ == 0)
{
lean_ctor_set_tag(v___x_2946_, 3);
lean_ctor_set(v___x_2946_, 0, v___x_2949_);
v___x_2951_ = v___x_2946_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2955_; 
v_reuseFailAlloc_2955_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2955_, 0, v___x_2949_);
v___x_2951_ = v_reuseFailAlloc_2955_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2952_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__8));
v___x_2953_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2951_);
lean_ctor_set(v___x_2953_, 1, v___x_2952_);
v___x_2954_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2954_, 0, v___x_2953_);
lean_ctor_set(v___x_2954_, 1, v___x_2943_);
v___y_2929_ = v___x_2954_;
goto v___jp_2928_;
}
}
}
else
{
v___y_2929_ = v___x_2943_;
goto v___jp_2928_;
}
v___jp_2928_:
{
double v___x_2930_; uint8_t v___x_2931_; 
v___x_2930_ = lean_float_of_bits(0ULL);
v___x_2931_ = lean_float_beq(v_startTime_2855_, v___x_2930_);
if (v___x_2931_ == 0)
{
lean_object* v___x_2932_; double v___x_2933_; lean_object* v___x_2934_; lean_object* v___x_2935_; lean_object* v___x_2937_; 
v___x_2932_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__3));
v___x_2933_ = lean_float_sub(v_stopTime_2856_, v_startTime_2855_);
v___x_2934_ = lean_float_to_string(v___x_2933_);
v___x_2935_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2935_, 0, v___x_2934_);
if (v_isShared_2927_ == 0)
{
lean_ctor_set_tag(v___x_2926_, 5);
lean_ctor_set(v___x_2926_, 1, v___x_2935_);
lean_ctor_set(v___x_2926_, 0, v___x_2932_);
v___x_2937_ = v___x_2926_;
goto v_reusejp_2936_;
}
else
{
lean_object* v_reuseFailAlloc_2941_; 
v_reuseFailAlloc_2941_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2941_, 0, v___x_2932_);
lean_ctor_set(v_reuseFailAlloc_2941_, 1, v___x_2935_);
v___x_2937_ = v_reuseFailAlloc_2941_;
goto v_reusejp_2936_;
}
v_reusejp_2936_:
{
lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v___x_2940_; 
v___x_2938_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__5));
v___x_2939_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2939_, 0, v___x_2937_);
lean_ctor_set(v___x_2939_, 1, v___x_2938_);
v___x_2940_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2940_, 0, v___x_2939_);
lean_ctor_set(v___x_2940_, 1, v___y_2929_);
v_header_2907_ = v___x_2940_;
v___y_2908_ = v_snd_2924_;
goto v___jp_2906_;
}
}
else
{
lean_del_object(v___x_2926_);
v_header_2907_ = v___y_2929_;
v___y_2908_ = v_snd_2924_;
goto v___jp_2906_;
}
}
}
}
else
{
lean_dec(v_result_x3f_2854_);
lean_dec(v_cls_2853_);
lean_dec_ref(v_children_2852_);
lean_dec(v_a_2666_);
lean_dec_ref(v_nCtx_2665_);
struct lean_results_1 _res = {v___y_2921_, v___y_2922_};
return _res;
}
}
else
{
size_t v_sz_2958_; size_t v___x_2959_; lean_object* v___y_2960_; uint8_t v___y_2961_; 
lean_dec(v_result_x3f_2854_);
lean_dec(v_cls_2853_);
lean_dec_ref(v_msg_2851_);
v_sz_2958_ = lean_array_size(v_children_2852_);
v___x_2959_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1(v_nCtx_2665_, v_a_2666_, v_sz_2958_, v___x_2959_, v_children_2852_, v_a_2668_);
v___y_2960_ = _res.v0;
v___y_2961_ = _res.v1;
}
if (v___y_2961_ == 0)
{
lean_object* v_fst_2962_; lean_object* v_snd_2963_; lean_object* v___x_2965_; uint8_t v_isShared_2966_; uint8_t v_isSharedCheck_2973_; 
v_fst_2962_ = lean_ctor_get(v___y_2960_, 0);
v_snd_2963_ = lean_ctor_get(v___y_2960_, 1);
v_isSharedCheck_2973_ = !lean_is_exclusive(v___y_2960_);
if (v_isSharedCheck_2973_ == 0)
{
v___x_2965_ = v___y_2960_;
v_isShared_2966_ = v_isSharedCheck_2973_;
goto v_resetjp_2964_;
}
else
{
lean_inc(v_snd_2963_);
lean_inc(v_fst_2962_);
lean_dec(v___y_2960_);
v___x_2965_ = lean_box(0);
v_isShared_2966_ = v_isSharedCheck_2973_;
goto v_resetjp_2964_;
}
v_resetjp_2964_:
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2970_; 
v___x_2967_ = lean_array_to_list(v_fst_2962_);
v___x_2968_ = l_Std_Format_join(v___x_2967_);
if (v_isShared_2966_ == 0)
{
lean_ctor_set(v___x_2965_, 0, v___x_2968_);
v___x_2970_ = v___x_2965_;
goto v_reusejp_2969_;
}
else
{
lean_object* v_reuseFailAlloc_2972_; 
v_reuseFailAlloc_2972_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2972_, 0, v___x_2968_);
lean_ctor_set(v_reuseFailAlloc_2972_, 1, v_snd_2963_);
v___x_2970_ = v_reuseFailAlloc_2972_;
goto v_reusejp_2969_;
}
v_reusejp_2969_:
{
uint8_t v_tag_2971_; 
v_tag_2971_ = 0;
struct lean_results_1 _res = {v___x_2970_, v_tag_2971_};
return _res;
}
}
}
else
{
uint8_t v_tag_2974_; 
v_tag_2974_ = 1;
struct lean_results_1 _res = {v___y_2960_, v_tag_2974_};
return _res;
}
}
v___jp_2858_:
{
lean_object* v___x_2862_; lean_object* v___y_2863_; uint8_t v___y_2864_; 
v___x_2862_ = lean_alloc_ctor(3, 3, 1);
lean_ctor_set(v___x_2862_, 0, v_cls_2853_);
lean_ctor_set(v___x_2862_, 1, v___y_2859_);
lean_ctor_set(v___x_2862_, 2, v_nodes_2860_);
lean_ctor_set_uint8(v___x_2862_, sizeof(void*)*3, v_collapsed_2857_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_pushEmbed(v___x_2862_, v___y_2861_);
v___y_2863_ = _res.v0;
v___y_2864_ = _res.v1;
}
if (v___y_2864_ == 0)
{
lean_object* v_fst_2865_; lean_object* v_snd_2866_; lean_object* v___x_2868_; uint8_t v_isShared_2869_; uint8_t v_isSharedCheck_2876_; 
v_fst_2865_ = lean_ctor_get(v___y_2863_, 0);
v_snd_2866_ = lean_ctor_get(v___y_2863_, 1);
v_isSharedCheck_2876_ = !lean_is_exclusive(v___y_2863_);
if (v_isSharedCheck_2876_ == 0)
{
v___x_2868_ = v___y_2863_;
v_isShared_2869_ = v_isSharedCheck_2876_;
goto v_resetjp_2867_;
}
else
{
lean_inc(v_snd_2866_);
lean_inc(v_fst_2865_);
lean_dec(v___y_2863_);
v___x_2868_ = lean_box(0);
v_isShared_2869_ = v_isSharedCheck_2876_;
goto v_resetjp_2867_;
}
v_resetjp_2867_:
{
lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
v___x_2870_ = lean_box(0);
v___x_2871_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2871_, 0, v_fst_2865_);
lean_ctor_set(v___x_2871_, 1, v___x_2870_);
if (v_isShared_2869_ == 0)
{
lean_ctor_set(v___x_2868_, 0, v___x_2871_);
v___x_2873_ = v___x_2868_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v___x_2871_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v_snd_2866_);
v___x_2873_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
uint8_t v_tag_2874_; 
v_tag_2874_ = 0;
struct lean_results_1 _res = {v___x_2873_, v_tag_2874_};
return _res;
}
}
}
else
{
uint8_t v_tag_2877_; 
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2863_, v_tag_2877_};
return _res;
}
}
v___jp_2878_:
{
size_t v_sz_2881_; size_t v___x_2882_; lean_object* v___y_2883_; uint8_t v___y_2884_; 
v_sz_2881_ = lean_array_size(v_children_2852_);
v___x_2882_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1(v_nCtx_2665_, v_a_2666_, v_sz_2881_, v___x_2882_, v_children_2852_, v___y_2880_);
v___y_2883_ = _res.v0;
v___y_2884_ = _res.v1;
}
if (v___y_2884_ == 0)
{
lean_object* v_fst_2885_; lean_object* v_snd_2886_; lean_object* v___x_2887_; 
v_fst_2885_ = lean_ctor_get(v___y_2883_, 0);
lean_inc(v_fst_2885_);
v_snd_2886_ = lean_ctor_get(v___y_2883_, 1);
lean_inc(v_snd_2886_);
lean_dec(v___y_2883_);
v___x_2887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2887_, 0, v_fst_2885_);
v___y_2859_ = v___y_2879_;
v_nodes_2860_ = v___x_2887_;
v___y_2861_ = v_snd_2886_;
goto v___jp_2858_;
}
else
{
uint8_t v_tag_2888_; 
lean_dec(v___y_2879_);
lean_dec(v_cls_2853_);
v_tag_2888_ = 1;
struct lean_results_1 _res = {v___y_2883_, v_tag_2888_};
return _res;
}
}
v___jp_2889_:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2895_ = lean_array_get_size(v___y_2893_);
v___x_2896_ = l_Array_toSubarray___redArg(v___y_2893_, v___y_2892_, v___x_2895_);
lean_inc(v_cls_2853_);
v___x_2897_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_chopUpChildren(v_cls_2853_, v___y_2894_, v___x_2896_);
lean_dec(v___y_2894_);
v___x_2898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2898_, 0, v___x_2897_);
v___y_2859_ = v___y_2890_;
v_nodes_2860_ = v___x_2898_;
v___y_2861_ = v___y_2891_;
goto v___jp_2858_;
}
v___jp_2899_:
{
lean_object* v___x_2904_; lean_object* v_defValue_2905_; 
v___x_2904_ = l_Lean_MessageData_maxTraceChildren;
v_defValue_2905_ = lean_ctor_get(v___x_2904_, 1);
lean_inc(v_defValue_2905_);
v___y_2890_ = v___y_2901_;
v___y_2891_ = v___y_2900_;
v___y_2892_ = v___y_2902_;
v___y_2893_ = v___y_2903_;
v___y_2894_ = v_defValue_2905_;
goto v___jp_2889_;
}
v___jp_2906_:
{
if (v_collapsed_2857_ == 0)
{
v___y_2879_ = v_header_2907_;
v___y_2880_ = v___y_2908_;
goto v___jp_2878_;
}
else
{
lean_object* v___x_2909_; lean_object* v___x_2910_; uint8_t v___x_2911_; 
v___x_2909_ = lean_array_get_size(v_children_2852_);
v___x_2910_ = lean_unsigned_to_nat(0u);
v___x_2911_ = lean_nat_dec_eq(v___x_2909_, v___x_2910_);
if (v___x_2911_ == 0)
{
size_t v_sz_2912_; size_t v___x_2913_; lean_object* v___x_2914_; 
v_sz_2912_ = lean_array_size(v_children_2852_);
v___x_2913_ = ((size_t)0ULL);
v___x_2914_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__2(v_a_2666_, v_nCtx_2665_, v_sz_2912_, v___x_2913_, v_children_2852_);
if (!lean_is_scalar(v_a_2666_))
{
lean_object* v_val_2915_; lean_object* v_opts_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; 
v_val_2915_ = lean_ctor_get(v_a_2666_, 0);
lean_inc(v_val_2915_);
lean_dec_ref_known(v_a_2666_, 1);
v_opts_2916_ = lean_ctor_get(v_val_2915_, 3);
lean_inc_ref(v_opts_2916_);
lean_dec(v_val_2915_);
v___x_2917_ = l_Lean_MessageData_maxTraceChildren;
v___x_2918_ = l_Lean_Option_get_x3f___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__3(v_opts_2916_, v___x_2917_);
lean_dec_ref(v_opts_2916_);
if (!lean_is_scalar(v___x_2918_))
{
lean_object* v_val_2919_; 
v_val_2919_ = lean_ctor_get(v___x_2918_, 0);
lean_inc(v_val_2919_);
lean_dec_ref_known(v___x_2918_, 1);
v___y_2890_ = v_header_2907_;
v___y_2891_ = v___y_2908_;
v___y_2892_ = v___x_2910_;
v___y_2893_ = v___x_2914_;
v___y_2894_ = v_val_2919_;
goto v___jp_2889_;
}
else
{
v___y_2900_ = v___y_2908_;
v___y_2901_ = v_header_2907_;
v___y_2902_ = v___x_2910_;
v___y_2903_ = v___x_2914_;
goto v___jp_2899_;
}
}
else
{
v___y_2900_ = v___y_2908_;
v___y_2901_ = v_header_2907_;
v___y_2902_ = v___x_2910_;
v___y_2903_ = v___x_2914_;
goto v___jp_2899_;
}
}
else
{
v___y_2879_ = v_header_2907_;
v___y_2880_ = v___y_2908_;
goto v___jp_2878_;
}
}
}
}
case 11:
{
lean_object* v_f_2975_; lean_object* v___x_2976_; lean_object* v___y_2978_; 
v_f_2975_ = lean_ctor_get(v_a_2667_, 0);
lean_inc_ref(v_f_2975_);
lean_dec_ref_known(v_a_2667_, 2);
v___x_2976_ = l_Lean_instImpl_00___x40_Lean_Message_4238524789____hygCtx___hyg_134_;
if (!lean_is_scalar(v_a_2666_))
{
lean_object* v_val_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v_val_2987_ = lean_ctor_get(v_a_2666_, 0);
v___x_2988_ = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_mkPPContext(v_nCtx_2665_, v_val_2987_);
v___x_2989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2988_);
v___y_2978_ = v___x_2989_;
goto v___jp_2977_;
}
else
{
lean_object* v___x_2986_; 
v___x_2986_ = lean_box(0);
v___y_2978_ = v___x_2986_;
goto v___jp_2977_;
}
v___jp_2977_:
{
lean_object* v___x_2979_; lean_object* v___x_2980_; 
v___x_2979_ = lean_apply_2(v_f_2975_, v___y_2978_, lean_box(0));
v___x_2980_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v___x_2979_, v___x_2976_);
lean_dec(v___x_2979_);
if (lean_obj_tag(v___x_2980_) == 1)
{
lean_object* v_val_2981_; 
v_val_2981_ = lean_ctor_get(v___x_2980_, 0);
lean_inc(v_val_2981_);
lean_dec_ref_known(v___x_2980_, 1);
v_a_2667_ = v_val_2981_;
goto _start;
}
else
{
lean_object* v___x_2984_; uint8_t v_tag_2985_; 
lean_dec(v___x_2980_);
lean_dec_ref(v_a_2668_);
lean_dec(v_a_2666_);
lean_dec_ref(v_nCtx_2665_);
v___x_2984_ = lean_obj_once(&l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10, &l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10_once, _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___closed__10);
v_tag_2985_ = 1;
struct lean_results_1 _res = {v___x_2984_, v_tag_2985_};
return _res;
}
}
}
default: 
{
lean_object* v_a_2990_; 
v_a_2990_ = lean_ctor_get(v_a_2667_, 1);
lean_inc_ref(v_a_2990_);
lean_dec_ref(v_a_2667_);
v_a_2667_ = v_a_2990_;
goto _start;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1(lean_object* v_nCtx_2993_, lean_object* v_a_2994_, size_t v_sz_2995_, size_t v_i_2996_, lean_object* v_bs_2997_, lean_object* v___y_2998_){
_start:
{
uint8_t v___x_3000_; 
v___x_3000_ = lean_usize_dec_lt(v_i_2996_, v_sz_2995_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3001_; uint8_t v_tag_3002_; 
lean_dec(v_a_2994_);
lean_dec_ref(v_nCtx_2993_);
v___x_3001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3001_, 0, v_bs_2997_);
lean_ctor_set(v___x_3001_, 1, v___y_2998_);
v_tag_3002_ = 0;
struct lean_results_1 _res = {v___x_3001_, v_tag_3002_};
return _res;
}
else
{
lean_object* v_v_3003_; lean_object* v___x_3004_; lean_object* v_bs_x27_3005_; lean_object* v___y_3006_; uint8_t v___y_3007_; 
v_v_3003_ = lean_array_uget(v_bs_2997_, v_i_2996_);
v___x_3004_ = lean_unsigned_to_nat(0u);
v_bs_x27_3005_ = lean_array_uset(v_bs_2997_, v_i_2996_, v___x_3004_);
lean_inc(v_a_2994_);
lean_inc_ref(v_nCtx_2993_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_2993_, v_a_2994_, v_v_3003_, v___y_2998_);
v___y_3006_ = _res.v0;
v___y_3007_ = _res.v1;
}
if (v___y_3007_ == 0)
{
lean_object* v_fst_3008_; lean_object* v_snd_3009_; size_t v___x_3010_; size_t v___x_3011_; lean_object* v___x_3012_; 
v_fst_3008_ = lean_ctor_get(v___y_3006_, 0);
lean_inc(v_fst_3008_);
v_snd_3009_ = lean_ctor_get(v___y_3006_, 1);
lean_inc(v_snd_3009_);
lean_dec(v___y_3006_);
v___x_3010_ = ((size_t)1ULL);
v___x_3011_ = lean_usize_add(v_i_2996_, v___x_3010_);
v___x_3012_ = lean_array_uset(v_bs_x27_3005_, v_i_2996_, v_fst_3008_);
v_i_2996_ = v___x_3011_;
v_bs_2997_ = v___x_3012_;
v___y_2998_ = v_snd_3009_;
goto _start;
}
else
{
uint8_t v_tag_3015_; 
lean_dec_ref(v_bs_x27_3005_);
lean_dec(v_a_2994_);
lean_dec_ref(v_nCtx_2993_);
v_tag_3015_ = 1;
struct lean_results_1 _res = {v___y_3006_, v_tag_3015_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1___boxed(lean_object* v_nCtx_3016_, lean_object* v_a_3017_, lean_object* v_sz_3018_, lean_object* v_i_3019_, lean_object* v_bs_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_){
_start:
{
size_t v_sz_boxed_3023_; size_t v_i_boxed_3024_; lean_object* v_res_3025_; 
v_sz_boxed_3023_ = lean_unbox_usize(v_sz_3018_);
lean_dec(v_sz_3018_);
v_i_boxed_3024_ = lean_unbox_usize(v_i_3019_);
lean_dec(v_i_3019_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go_spec__1(v_nCtx_3016_, v_a_3017_, v_sz_boxed_3023_, v_i_boxed_3024_, v_bs_3020_, v___y_3021_);
v_res_3025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3025_, 0, _res.v0);
}
return v_res_3025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go___boxed(lean_object* v_nCtx_3026_, lean_object* v_a_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_){
_start:
{
lean_object* v_res_3031_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v_nCtx_3026_, v_a_3027_, v_a_3028_, v_a_3029_);
v_res_3031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3031_, 0, _res.v0);
}
return v_res_3031_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux(lean_object* v_msgData_3037_){
_start:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3039_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__0));
v___x_3040_ = lean_box(0);
v___x_3041_ = ((lean_object*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___closed__1));
return l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux_go(v___x_3039_, v___x_3040_, v_msgData_3037_, v___x_3041_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux___boxed(lean_object* v_msgData_3044_, lean_object* v_a_3045_){
_start:
{
lean_object* v_res_3046_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux(v_msgData_3044_);
v_res_3046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3046_, 0, _res.v0);
}
return v_res_3046_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0(lean_object* v_g_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_){
_start:
{
lean_object* v___y_3053_; uint8_t v___y_3054_; 
{
struct lean_results_1 _res = l_Lean_Widget_goalToInteractive(v_g_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_);
v___y_3053_ = _res.v0;
v___y_3054_ = _res.v1;
}
if (v___y_3054_ == 0)
{
lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v_tag_3058_; 
v___x_3055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3055_, 0, v___y_3053_);
v___x_3056_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0);
v___x_3057_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3057_, 0, v___x_3055_);
lean_ctor_set(v___x_3057_, 1, v___x_3056_);
v_tag_3058_ = 0;
struct lean_results_1 _res = {v___x_3057_, v_tag_3058_};
return _res;
}
else
{
uint8_t v_tag_3059_; 
v_tag_3059_ = 1;
struct lean_results_1 _res = {v___y_3053_, v_tag_3059_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0___boxed(lean_object* v_g_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_){
_start:
{
lean_object* v_res_3066_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0(v_g_3060_, v___y_3061_, v___y_3062_, v___y_3063_, v___y_3064_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v___y_3064_);
lean_dec_ref(v___y_3063_);
lean_dec(v___y_3062_);
lean_dec_ref(v___y_3061_);
return v_res_3066_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg(lean_object* v_f_3067_, size_t v_sz_3068_, size_t v_i_3069_, lean_object* v_bs_3070_){
_start:
{
uint8_t v___x_3072_; 
v___x_3072_ = lean_usize_dec_lt(v_i_3069_, v_sz_3068_);
if (v___x_3072_ == 0)
{
uint8_t v_tag_3073_; 
lean_dec_ref(v_f_3067_);
v_tag_3073_ = 0;
struct lean_results_1 _res = {v_bs_3070_, v_tag_3073_};
return _res;
}
else
{
lean_object* v_v_3074_; lean_object* v___x_3075_; lean_object* v_bs_x27_3076_; lean_object* v___y_3077_; uint8_t v___y_3078_; 
v_v_3074_ = lean_array_uget(v_bs_3070_, v_i_3069_);
v___x_3075_ = lean_unsigned_to_nat(0u);
v_bs_x27_3076_ = lean_array_uset(v_bs_3070_, v_i_3069_, v___x_3075_);
lean_inc_ref(v_f_3067_);
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(v_f_3067_, v_v_3074_);
v___y_3077_ = _res.v0;
v___y_3078_ = _res.v1;
}
if (v___y_3078_ == 0)
{
size_t v___x_3079_; size_t v___x_3080_; lean_object* v___x_3081_; 
v___x_3079_ = ((size_t)1ULL);
v___x_3080_ = lean_usize_add(v_i_3069_, v___x_3079_);
v___x_3081_ = lean_array_uset(v_bs_x27_3076_, v_i_3069_, v___y_3077_);
v_i_3069_ = v___x_3080_;
v_bs_3070_ = v___x_3081_;
goto _start;
}
else
{
uint8_t v_tag_3084_; 
lean_dec_ref(v_bs_x27_3076_);
lean_dec_ref(v_f_3067_);
v_tag_3084_ = 1;
struct lean_results_1 _res = {v___y_3077_, v_tag_3084_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(lean_object* v_f_3085_, lean_object* v_x_3086_){
_start:
{
switch(lean_ptr_tag(v_x_3086_))
{
case 0:
{
lean_object* v_a_3088_; lean_object* v___x_3090_; uint8_t v_isShared_3091_; uint8_t v_isSharedCheck_3096_; 
lean_dec_ref(v_f_3085_);
v_a_3088_ = lean_ctor_get(v_x_3086_, 0);
v_isSharedCheck_3096_ = !lean_is_exclusive(v_x_3086_);
if (v_isSharedCheck_3096_ == 0)
{
v___x_3090_ = v_x_3086_;
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
else
{
lean_inc(v_a_3088_);
lean_dec(v_x_3086_);
v___x_3090_ = lean_box(0);
v_isShared_3091_ = v_isSharedCheck_3096_;
goto v_resetjp_3089_;
}
v_resetjp_3089_:
{
lean_object* v___x_3093_; 
if (v_isShared_3091_ == 0)
{
v___x_3093_ = v___x_3090_;
goto v_reusejp_3092_;
}
else
{
lean_object* v_reuseFailAlloc_3095_; 
v_reuseFailAlloc_3095_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3095_, 0, v_a_3088_);
v___x_3093_ = v_reuseFailAlloc_3095_;
goto v_reusejp_3092_;
}
v_reusejp_3092_:
{
uint8_t v_tag_3094_; 
v_tag_3094_ = 0;
struct lean_results_1 _res = {v___x_3093_, v_tag_3094_};
return _res;
}
}
}
case 1:
{
lean_object* v_a_3097_; lean_object* v___x_3099_; uint8_t v_isShared_3100_; uint8_t v_isSharedCheck_3110_; 
v_a_3097_ = lean_ctor_get(v_x_3086_, 0);
v_isSharedCheck_3110_ = !lean_is_exclusive(v_x_3086_);
if (v_isSharedCheck_3110_ == 0)
{
v___x_3099_ = v_x_3086_;
v_isShared_3100_ = v_isSharedCheck_3110_;
goto v_resetjp_3098_;
}
else
{
lean_inc(v_a_3097_);
lean_dec(v_x_3086_);
v___x_3099_ = lean_box(0);
v_isShared_3100_ = v_isSharedCheck_3110_;
goto v_resetjp_3098_;
}
v_resetjp_3098_:
{
size_t v_sz_3101_; size_t v___x_3102_; lean_object* v___y_3103_; uint8_t v___y_3104_; 
v_sz_3101_ = lean_array_size(v_a_3097_);
v___x_3102_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg(v_f_3085_, v_sz_3101_, v___x_3102_, v_a_3097_);
v___y_3103_ = _res.v0;
v___y_3104_ = _res.v1;
}
if (v___y_3104_ == 0)
{
lean_object* v___x_3106_; 
if (v_isShared_3100_ == 0)
{
lean_ctor_set(v___x_3099_, 0, v___y_3103_);
v___x_3106_ = v___x_3099_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v___y_3103_);
v___x_3106_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
uint8_t v_tag_3107_; 
v_tag_3107_ = 0;
struct lean_results_1 _res = {v___x_3106_, v_tag_3107_};
return _res;
}
}
else
{
uint8_t v_tag_3109_; 
lean_del_object(v___x_3099_);
v_tag_3109_ = 1;
struct lean_results_1 _res = {v___y_3103_, v_tag_3109_};
return _res;
}
}
}
case 2:
{
lean_object* v_a_3111_; lean_object* v_a_3112_; lean_object* v___x_3113_; 
v_a_3111_ = lean_ctor_get(v_x_3086_, 0);
lean_inc(v_a_3111_);
v_a_3112_ = lean_ctor_get(v_x_3086_, 1);
lean_inc_ref(v_a_3112_);
lean_dec_ref_known(v_x_3086_, 2);
v___x_3113_ = lean_apply_3(v_f_3085_, v_a_3111_, v_a_3112_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3113_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3113_);
lean_dec_ref(v___x_3113_);
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg___boxed(lean_object* v_f_3114_, lean_object* v_x_3115_, lean_object* v___y_3116_){
_start:
{
lean_object* v_res_3117_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(v_f_3114_, v_x_3115_);
v_res_3117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3117_, 0, _res.v0);
}
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg___boxed(lean_object* v_f_3118_, lean_object* v_sz_3119_, lean_object* v_i_3120_, lean_object* v_bs_3121_, lean_object* v___y_3122_){
_start:
{
size_t v_sz_boxed_3123_; size_t v_i_boxed_3124_; lean_object* v_res_3125_; 
v_sz_boxed_3123_ = lean_unbox_usize(v_sz_3119_);
lean_dec(v_sz_3119_);
v_i_boxed_3124_ = lean_unbox_usize(v_i_3120_);
lean_dec(v_i_3120_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg(v_f_3118_, v_sz_boxed_3123_, v_i_boxed_3124_, v_bs_3121_);
v_res_3125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3125_, 0, _res.v0);
}
return v_res_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1(size_t v_sz_3126_, size_t v_i_3127_, lean_object* v_bs_3128_){
_start:
{
uint8_t v___x_3130_; 
v___x_3130_ = lean_usize_dec_lt(v_i_3127_, v_sz_3126_);
if (v___x_3130_ == 0)
{
uint8_t v_tag_3131_; 
v_tag_3131_ = 0;
struct lean_results_1 _res = {v_bs_3128_, v_tag_3131_};
return _res;
}
else
{
lean_object* v_v_3132_; lean_object* v___x_3133_; lean_object* v_bs_x27_3134_; lean_object* v___x_3135_; size_t v___x_3136_; size_t v___x_3137_; lean_object* v___x_3138_; 
v_v_3132_ = lean_array_uget(v_bs_3128_, v_i_3127_);
v___x_3133_ = lean_unsigned_to_nat(0u);
v_bs_x27_3134_ = lean_array_uset(v_bs_3128_, v_i_3127_, v___x_3133_);
v___x_3135_ = l_Lean_Server_WithRpcRef_mk___redArg(v_v_3132_);
v___x_3136_ = ((size_t)1ULL);
v___x_3137_ = lean_usize_add(v_i_3127_, v___x_3136_);
v___x_3138_ = lean_array_uset(v_bs_x27_3134_, v_i_3127_, v___x_3135_);
v_i_3127_ = v___x_3137_;
v_bs_3128_ = v___x_3138_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1___boxed(lean_object* v_sz_3141_, lean_object* v_i_3142_, lean_object* v_bs_3143_, lean_object* v___y_3144_){
_start:
{
size_t v_sz_boxed_3145_; size_t v_i_boxed_3146_; lean_object* v_res_3147_; 
v_sz_boxed_3145_ = lean_unbox_usize(v_sz_3141_);
lean_dec(v_sz_3141_);
v_i_boxed_3146_ = lean_unbox_usize(v_i_3142_);
lean_dec(v_i_3142_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1(v_sz_boxed_3145_, v_i_boxed_3146_, v_bs_3143_);
v_res_3147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3147_, 0, _res.v0);
}
return v_res_3147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0(lean_object* v_col_3148_, lean_object* v_embeds_3149_, size_t v_sz_3150_, size_t v_i_3151_, lean_object* v_bs_3152_){
_start:
{
uint8_t v___x_3154_; 
v___x_3154_ = lean_usize_dec_lt(v_i_3151_, v_sz_3150_);
if (v___x_3154_ == 0)
{
uint8_t v_tag_3155_; 
lean_dec_ref(v_embeds_3149_);
v_tag_3155_ = 0;
struct lean_results_1 _res = {v_bs_3152_, v_tag_3155_};
return _res;
}
else
{
lean_object* v_v_3156_; lean_object* v___x_3157_; lean_object* v_bs_x27_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___y_3161_; uint8_t v___y_3162_; 
v_v_3156_ = lean_array_uget(v_bs_3152_, v_i_3151_);
v___x_3157_ = lean_unsigned_to_nat(0u);
v_bs_x27_3158_ = lean_array_uset(v_bs_3152_, v_i_3151_, v___x_3157_);
v___x_3159_ = lean_unsigned_to_nat(2u);
v___x_3160_ = lean_nat_add(v_col_3148_, v___x_3159_);
lean_inc_ref(v_embeds_3149_);
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(v_embeds_3149_, v_v_3156_, v___x_3160_);
v___y_3161_ = _res.v0;
v___y_3162_ = _res.v1;
}
if (v___y_3162_ == 0)
{
size_t v___x_3163_; size_t v___x_3164_; lean_object* v___x_3165_; 
v___x_3163_ = ((size_t)1ULL);
v___x_3164_ = lean_usize_add(v_i_3151_, v___x_3163_);
v___x_3165_ = lean_array_uset(v_bs_x27_3158_, v_i_3151_, v___y_3161_);
v_i_3151_ = v___x_3164_;
v_bs_3152_ = v___x_3165_;
goto _start;
}
else
{
uint8_t v_tag_3168_; 
lean_dec_ref(v_bs_x27_3158_);
lean_dec_ref(v_embeds_3149_);
v_tag_3168_ = 1;
struct lean_results_1 _res = {v___y_3161_, v_tag_3168_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1(lean_object* v___x_3169_, lean_object* v_embeds_3170_, lean_object* v_indent_3171_, lean_object* v_x_3172_, lean_object* v_tt_3173_){
_start:
{
lean_object* v_fst_3175_; lean_object* v_snd_3176_; lean_object* v___x_3178_; uint8_t v_isShared_3179_; uint8_t v_isSharedCheck_3261_; 
v_fst_3175_ = lean_ctor_get(v_x_3172_, 0);
v_snd_3176_ = lean_ctor_get(v_x_3172_, 1);
v_isSharedCheck_3261_ = !lean_is_exclusive(v_x_3172_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3178_ = v_x_3172_;
v_isShared_3179_ = v_isSharedCheck_3261_;
goto v_resetjp_3177_;
}
else
{
lean_inc(v_snd_3176_);
lean_inc(v_fst_3175_);
lean_dec(v_x_3172_);
v___x_3178_ = lean_box(0);
v_isShared_3179_ = v_isSharedCheck_3261_;
goto v_resetjp_3177_;
}
v_resetjp_3177_:
{
lean_object* v___x_3180_; 
v___x_3180_ = lean_array_get(v___x_3169_, v_embeds_3170_, v_fst_3175_);
lean_dec(v_fst_3175_);
switch(lean_obj_tag(v___x_3180_))
{
case 0:
{
lean_object* v_ctx_3181_; lean_object* v_infos_3182_; lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3193_; 
lean_del_object(v___x_3178_);
lean_dec(v_snd_3176_);
lean_dec(v_indent_3171_);
lean_dec_ref(v_embeds_3170_);
v_ctx_3181_ = lean_ctor_get(v___x_3180_, 0);
v_infos_3182_ = lean_ctor_get(v___x_3180_, 1);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3180_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3184_ = v___x_3180_;
v_isShared_3185_ = v_isSharedCheck_3193_;
goto v_resetjp_3183_;
}
else
{
lean_inc(v_infos_3182_);
lean_inc(v_ctx_3181_);
lean_dec(v___x_3180_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3193_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; lean_object* v___x_3190_; 
v___x_3186_ = l_Lean_Widget_tagCodeInfos(v_ctx_3181_, v_infos_3182_, v_tt_3173_);
v___x_3187_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
v___x_3188_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0);
if (v_isShared_3185_ == 0)
{
lean_ctor_set_tag(v___x_3184_, 2);
lean_ctor_set(v___x_3184_, 1, v___x_3188_);
lean_ctor_set(v___x_3184_, 0, v___x_3187_);
v___x_3190_ = v___x_3184_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v___x_3187_);
lean_ctor_set(v_reuseFailAlloc_3192_, 1, v___x_3188_);
v___x_3190_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
uint8_t v_tag_3191_; 
v_tag_3191_ = 0;
struct lean_results_1 _res = {v___x_3190_, v_tag_3191_};
return _res;
}
}
}
case 1:
{
lean_object* v_ctx_3194_; lean_object* v_lctx_3195_; lean_object* v_g_3196_; lean_object* v___f_3197_; 
lean_del_object(v___x_3178_);
lean_dec(v_snd_3176_);
lean_dec_ref(v_tt_3173_);
lean_dec(v_indent_3171_);
lean_dec_ref(v_embeds_3170_);
v_ctx_3194_ = lean_ctor_get(v___x_3180_, 0);
lean_inc_ref(v_ctx_3194_);
v_lctx_3195_ = lean_ctor_get(v___x_3180_, 1);
lean_inc_ref(v_lctx_3195_);
v_g_3196_ = lean_ctor_get(v___x_3180_, 2);
lean_inc(v_g_3196_);
lean_dec_ref_known(v___x_3180_, 3);
v___f_3197_ = lean_alloc_closure((void*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3197_, 0, v_g_3196_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_3194_, v_lctx_3195_, v___f_3197_);
}
case 2:
{
lean_object* v_wi_3200_; lean_object* v_alt_3201_; lean_object* v___x_3203_; uint8_t v_isShared_3204_; uint8_t v_isSharedCheck_3215_; 
lean_dec_ref(v_tt_3173_);
lean_dec(v_indent_3171_);
v_wi_3200_ = lean_ctor_get(v___x_3180_, 0);
v_alt_3201_ = lean_ctor_get(v___x_3180_, 1);
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3180_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3203_ = v___x_3180_;
v_isShared_3204_ = v_isSharedCheck_3215_;
goto v_resetjp_3202_;
}
else
{
lean_inc(v_alt_3201_);
lean_inc(v_wi_3200_);
lean_dec(v___x_3180_);
v___x_3203_ = lean_box(0);
v_isShared_3204_ = v_isSharedCheck_3215_;
goto v_resetjp_3202_;
}
v_resetjp_3202_:
{
lean_object* v___y_3205_; uint8_t v___y_3206_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(v_embeds_3170_, v_alt_3201_, v_snd_3176_);
v___y_3205_ = _res.v0;
v___y_3206_ = _res.v1;
}
if (v___y_3206_ == 0)
{
lean_object* v___x_3208_; 
if (v_isShared_3204_ == 0)
{
lean_ctor_set(v___x_3203_, 1, v___y_3205_);
v___x_3208_ = v___x_3203_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3214_; 
v_reuseFailAlloc_3214_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3214_, 0, v_wi_3200_);
lean_ctor_set(v_reuseFailAlloc_3214_, 1, v___y_3205_);
v___x_3208_ = v_reuseFailAlloc_3214_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
lean_object* v___x_3209_; lean_object* v___x_3211_; 
v___x_3209_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0);
if (v_isShared_3179_ == 0)
{
lean_ctor_set_tag(v___x_3178_, 2);
lean_ctor_set(v___x_3178_, 1, v___x_3209_);
lean_ctor_set(v___x_3178_, 0, v___x_3208_);
v___x_3211_ = v___x_3178_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3208_);
lean_ctor_set(v_reuseFailAlloc_3213_, 1, v___x_3209_);
v___x_3211_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
uint8_t v_tag_3212_; 
v_tag_3212_ = 0;
struct lean_results_1 _res = {v___x_3211_, v_tag_3212_};
return _res;
}
}
}
else
{
lean_del_object(v___x_3203_);
lean_dec_ref(v_wi_3200_);
lean_del_object(v___x_3178_);
struct lean_results_1 _res = {v___y_3205_, v___y_3206_};
return _res;
}
}
}
case 3:
{
lean_object* v_cls_3216_; lean_object* v_msg_3217_; uint8_t v_collapsed_3218_; lean_object* v_children_3219_; lean_object* v_col_3220_; lean_object* v_children_3222_; 
lean_dec_ref(v_tt_3173_);
v_cls_3216_ = lean_ctor_get(v___x_3180_, 0);
lean_inc(v_cls_3216_);
v_msg_3217_ = lean_ctor_get(v___x_3180_, 1);
lean_inc(v_msg_3217_);
v_collapsed_3218_ = lean_ctor_get_uint8(v___x_3180_, sizeof(void*)*3);
v_children_3219_ = lean_ctor_get(v___x_3180_, 2);
lean_inc_ref(v_children_3219_);
lean_dec_ref_known(v___x_3180_, 3);
v_col_3220_ = lean_nat_add(v_indent_3171_, v_snd_3176_);
lean_dec(v_snd_3176_);
if (lean_ptr_tag(v_children_3219_) == 0)
{
lean_object* v_a_3231_; lean_object* v___x_3233_; uint8_t v_isShared_3234_; uint8_t v_isSharedCheck_3243_; 
v_a_3231_ = lean_ctor_get(v_children_3219_, 0);
v_isSharedCheck_3243_ = !lean_is_exclusive(v_children_3219_);
if (v_isSharedCheck_3243_ == 0)
{
v___x_3233_ = v_children_3219_;
v_isShared_3234_ = v_isSharedCheck_3243_;
goto v_resetjp_3232_;
}
else
{
lean_inc(v_a_3231_);
lean_dec(v_children_3219_);
v___x_3233_ = lean_box(0);
v_isShared_3234_ = v_isSharedCheck_3243_;
goto v_resetjp_3232_;
}
v_resetjp_3232_:
{
size_t v_sz_3235_; size_t v___x_3236_; lean_object* v___y_3237_; uint8_t v___y_3238_; 
v_sz_3235_ = lean_array_size(v_a_3231_);
v___x_3236_ = ((size_t)0ULL);
lean_inc_ref(v_embeds_3170_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0(v_col_3220_, v_embeds_3170_, v_sz_3235_, v___x_3236_, v_a_3231_);
v___y_3237_ = _res.v0;
v___y_3238_ = _res.v1;
}
if (v___y_3238_ == 0)
{
lean_object* v___x_3240_; 
if (v_isShared_3234_ == 0)
{
lean_ctor_set(v___x_3233_, 0, v___y_3237_);
v___x_3240_ = v___x_3233_;
goto v_reusejp_3239_;
}
else
{
lean_object* v_reuseFailAlloc_3241_; 
v_reuseFailAlloc_3241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3241_, 0, v___y_3237_);
v___x_3240_ = v_reuseFailAlloc_3241_;
goto v_reusejp_3239_;
}
v_reusejp_3239_:
{
v_children_3222_ = v___x_3240_;
goto v___jp_3221_;
}
}
else
{
uint8_t v_tag_3242_; 
lean_del_object(v___x_3233_);
lean_dec(v_col_3220_);
lean_dec(v_msg_3217_);
lean_dec(v_cls_3216_);
lean_del_object(v___x_3178_);
lean_dec(v_indent_3171_);
lean_dec_ref(v_embeds_3170_);
v_tag_3242_ = 1;
struct lean_results_1 _res = {v___y_3237_, v_tag_3242_};
return _res;
}
}
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3260_; 
v_a_3244_ = lean_ctor_get(v_children_3219_, 0);
v_isSharedCheck_3260_ = !lean_is_exclusive(v_children_3219_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3246_ = v_children_3219_;
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v_children_3219_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3260_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
size_t v_sz_3248_; size_t v___x_3249_; lean_object* v___y_3250_; uint8_t v___y_3251_; 
v_sz_3248_ = lean_array_size(v_a_3244_);
v___x_3249_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__1(v_sz_3248_, v___x_3249_, v_a_3244_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; lean_object* v___x_3255_; lean_object* v___x_3257_; 
v___x_3252_ = lean_unsigned_to_nat(2u);
v___x_3253_ = lean_nat_add(v_col_3220_, v___x_3252_);
v___x_3254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3254_, 0, v___x_3253_);
lean_ctor_set(v___x_3254_, 1, v___y_3250_);
v___x_3255_ = l_Lean_Server_WithRpcRef_mk___redArg(v___x_3254_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v___x_3255_);
v___x_3257_ = v___x_3246_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v___x_3255_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
v_children_3222_ = v___x_3257_;
goto v___jp_3221_;
}
}
else
{
uint8_t v_tag_3259_; 
lean_del_object(v___x_3246_);
lean_dec(v_col_3220_);
lean_dec(v_msg_3217_);
lean_dec(v_cls_3216_);
lean_del_object(v___x_3178_);
lean_dec(v_indent_3171_);
lean_dec_ref(v_embeds_3170_);
v_tag_3259_ = 1;
struct lean_results_1 _res = {v___y_3250_, v_tag_3259_};
return _res;
}
}
}
v___jp_3221_:
{
lean_object* v___y_3223_; uint8_t v___y_3224_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(v_embeds_3170_, v_msg_3217_, v_col_3220_);
v___y_3223_ = _res.v0;
v___y_3224_ = _res.v1;
}
if (v___y_3224_ == 0)
{
lean_object* v___x_3225_; lean_object* v___x_3226_; lean_object* v___x_3228_; 
v___x_3225_ = lean_alloc_ctor(3, 4, 1);
lean_ctor_set(v___x_3225_, 0, v_indent_3171_);
lean_ctor_set(v___x_3225_, 1, v_cls_3216_);
lean_ctor_set(v___x_3225_, 2, v___y_3223_);
lean_ctor_set(v___x_3225_, 3, v_children_3222_);
lean_ctor_set_uint8(v___x_3225_, sizeof(void*)*4, v_collapsed_3218_);
v___x_3226_ = lean_obj_once(&l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0, &l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0_once, _init_l_Lean_Widget_instInhabitedMsgEmbed_default___closed__0);
if (v_isShared_3179_ == 0)
{
lean_ctor_set_tag(v___x_3178_, 2);
lean_ctor_set(v___x_3178_, 1, v___x_3226_);
lean_ctor_set(v___x_3178_, 0, v___x_3225_);
v___x_3228_ = v___x_3178_;
goto v_reusejp_3227_;
}
else
{
lean_object* v_reuseFailAlloc_3230_; 
v_reuseFailAlloc_3230_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3230_, 0, v___x_3225_);
lean_ctor_set(v_reuseFailAlloc_3230_, 1, v___x_3226_);
v___x_3228_ = v_reuseFailAlloc_3230_;
goto v_reusejp_3227_;
}
v_reusejp_3227_:
{
uint8_t v_tag_3229_; 
v_tag_3229_ = 0;
struct lean_results_1 _res = {v___x_3228_, v_tag_3229_};
return _res;
}
}
else
{
lean_dec_ref(v_children_3222_);
lean_dec(v_cls_3216_);
lean_del_object(v___x_3178_);
lean_dec(v_indent_3171_);
struct lean_results_1 _res = {v___y_3223_, v___y_3224_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1___boxed(lean_object* v___x_3262_, lean_object* v_embeds_3263_, lean_object* v_indent_3264_, lean_object* v_x_3265_, lean_object* v_tt_3266_, lean_object* v___y_3267_){
_start:
{
lean_object* v_res_3268_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1(v___x_3262_, v_embeds_3263_, v_indent_3264_, v_x_3265_, v_tt_3266_);
v_res_3268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3268_, 0, _res.v0);
}
lean_dec_ref(v___x_3262_);
return v_res_3268_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(lean_object* v_embeds_3269_, lean_object* v_fmt_3270_, lean_object* v_indent_3271_){
_start:
{
lean_object* v___x_3273_; lean_object* v___f_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; 
v___x_3273_ = l_Lean_Widget_instInhabitedEmbedFmt_default;
lean_inc(v_indent_3271_);
v___f_3274_ = lean_alloc_closure((void*)(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___lam__1___boxed), 6, 3);
lean_closure_set(v___f_3274_, 0, v___x_3273_);
lean_closure_set(v___f_3274_, 1, v_embeds_3269_);
lean_closure_set(v___f_3274_, 2, v_indent_3271_);
v___x_3275_ = l_Std_Format_defWidth;
v___x_3276_ = l_Lean_Widget_TaggedText_prettyTagged(v_fmt_3270_, v_indent_3271_, v___x_3275_);
return l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(v___f_3274_, v___x_3276_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT___boxed(lean_object* v_embeds_3279_, lean_object* v_fmt_3280_, lean_object* v_indent_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v_res_3283_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(v_embeds_3279_, v_fmt_3280_, v_indent_3281_);
v_res_3283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3283_, 0, _res.v0);
}
return v_res_3283_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0___boxed(lean_object* v_col_3284_, lean_object* v_embeds_3285_, lean_object* v_sz_3286_, lean_object* v_i_3287_, lean_object* v_bs_3288_, lean_object* v___y_3289_){
_start:
{
size_t v_sz_boxed_3290_; size_t v_i_boxed_3291_; lean_object* v_res_3292_; 
v_sz_boxed_3290_ = lean_unbox_usize(v_sz_3286_);
lean_dec(v_sz_3286_);
v_i_boxed_3291_ = lean_unbox_usize(v_i_3287_);
lean_dec(v_i_3287_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__0(v_col_3284_, v_embeds_3285_, v_sz_boxed_3290_, v_i_boxed_3291_, v_bs_3288_);
v_res_3292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3292_, 0, _res.v0);
}
lean_dec(v_col_3284_);
return v_res_3292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2(lean_object* v_00_u03b1_3293_, lean_object* v_00_u03b2_3294_, lean_object* v_f_3295_, lean_object* v_x_3296_){
_start:
{
return l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___redArg(v_f_3295_, v_x_3296_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2___boxed(lean_object* v_00_u03b1_3300_, lean_object* v_00_u03b2_3301_, lean_object* v_f_3302_, lean_object* v_x_3303_, lean_object* v___y_3304_){
_start:
{
lean_object* v_res_3305_; 
{
struct lean_results_1 _res = l_Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2(v_00_u03b1_3300_, v_00_u03b2_3301_, v_f_3302_, v_x_3303_);
v_res_3305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3305_, 0, _res.v0);
}
return v_res_3305_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2(lean_object* v_00_u03b1_3306_, lean_object* v_00_u03b2_3307_, lean_object* v_f_3308_, size_t v_sz_3309_, size_t v_i_3310_, lean_object* v_bs_3311_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___redArg(v_f_3308_, v_sz_3309_, v_i_3310_, v_bs_3311_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2___boxed(lean_object* v_00_u03b1_3315_, lean_object* v_00_u03b2_3316_, lean_object* v_f_3317_, lean_object* v_sz_3318_, lean_object* v_i_3319_, lean_object* v_bs_3320_, lean_object* v___y_3321_){
_start:
{
size_t v_sz_boxed_3322_; size_t v_i_boxed_3323_; lean_object* v_res_3324_; 
v_sz_boxed_3322_ = lean_unbox_usize(v_sz_3318_);
lean_dec(v_sz_3318_);
v_i_boxed_3323_ = lean_unbox_usize(v_i_3319_);
lean_dec(v_i_3319_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_TaggedText_rewriteM___at___00__private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT_spec__2_spec__2(v_00_u03b1_3315_, v_00_u03b2_3316_, v_f_3317_, v_sz_boxed_3322_, v_i_boxed_3323_, v_bs_3320_);
v_res_3324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3324_, 0, _res.v0);
}
return v_res_3324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___lam__0(lean_object* v_x_3325_, lean_object* v_tt_3326_){
_start:
{
lean_object* v___x_3327_; lean_object* v___x_3328_; 
v___x_3327_ = l_Lean_Widget_TaggedText_stripTags___redArg(v_tt_3326_);
v___x_3328_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3328_, 0, v___x_3327_);
return v___x_3328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___lam__0___boxed(lean_object* v_x_3329_, lean_object* v_tt_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l_Lean_Widget_msgToInteractive___lam__0(v_x_3329_, v_tt_3330_);
lean_dec_ref(v_x_3329_);
return v_res_3331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_msgToInteractive(lean_object* v_msgData_3333_, uint8_t v_hasWidgets_3334_, lean_object* v_indent_3335_){
_start:
{
if (v_hasWidgets_3334_ == 0)
{
lean_object* v___f_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; uint8_t v_tag_3344_; 
lean_dec(v_indent_3335_);
v___f_3337_ = ((lean_object*)(l_Lean_Widget_msgToInteractive___closed__0));
v___x_3338_ = lean_box(0);
v___x_3339_ = l_Lean_MessageData_format(v_msgData_3333_, v___x_3338_);
v___x_3340_ = lean_unsigned_to_nat(0u);
v___x_3341_ = l_Std_Format_defWidth;
v___x_3342_ = l_Lean_Widget_TaggedText_prettyTagged(v___x_3339_, v___x_3340_, v___x_3341_);
v___x_3343_ = l_Lean_Widget_TaggedText_rewrite___redArg(v___f_3337_, v___x_3342_);
v_tag_3344_ = 0;
struct lean_results_1 _res = {v___x_3343_, v_tag_3344_};
return _res;
}
else
{
lean_object* v___y_3345_; uint8_t v___y_3346_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractiveAux(v_msgData_3333_);
v___y_3345_ = _res.v0;
v___y_3346_ = _res.v1;
}
if (v___y_3346_ == 0)
{
lean_object* v_fst_3347_; lean_object* v_snd_3348_; 
v_fst_3347_ = lean_ctor_get(v___y_3345_, 0);
lean_inc(v_fst_3347_);
v_snd_3348_ = lean_ctor_get(v___y_3345_, 1);
lean_inc(v_snd_3348_);
lean_dec(v___y_3345_);
return l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_msgToInteractive_fmtToTT(v_snd_3348_, v_fst_3347_, v_indent_3335_);
}
else
{
uint8_t v_tag_3351_; 
lean_dec(v_indent_3335_);
v_tag_3351_ = 1;
struct lean_results_1 _res = {v___y_3345_, v_tag_3351_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractive___boxed(lean_object* v_msgData_3352_, lean_object* v_hasWidgets_3353_, lean_object* v_indent_3354_, lean_object* v_a_3355_){
_start:
{
uint8_t v_hasWidgets_boxed_3356_; lean_object* v_res_3357_; 
v_hasWidgets_boxed_3356_ = lean_unbox(v_hasWidgets_3353_);
{
struct lean_results_1 _res = l_Lean_Widget_msgToInteractive(v_msgData_3352_, v_hasWidgets_boxed_3356_, v_indent_3354_);
v_res_3357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3357_, 0, _res.v0);
}
return v_res_3357_;
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_msgToInteractiveDiagnostic___lam__0(lean_object* v_x_3363_){
_start:
{
lean_object* v___x_3364_; uint8_t v___x_3365_; 
v___x_3364_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___closed__2));
v___x_3365_ = lean_name_eq(v_x_3363_, v___x_3364_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__0___boxed(lean_object* v_x_3366_){
_start:
{
uint8_t v_res_3367_; lean_object* v_r_3368_; 
v_res_3367_ = l_Lean_Widget_msgToInteractiveDiagnostic___lam__0(v_x_3366_);
lean_dec(v_x_3366_);
v_r_3368_ = lean_box(v_res_3367_);
return v_r_3368_;
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_msgToInteractiveDiagnostic___lam__1(lean_object* v_x_3372_){
_start:
{
lean_object* v___x_3373_; uint8_t v___x_3374_; 
v___x_3373_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___closed__1));
v___x_3374_ = lean_name_eq(v_x_3372_, v___x_3373_);
return v___x_3374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___lam__1___boxed(lean_object* v_x_3375_){
_start:
{
uint8_t v_res_3376_; lean_object* v_r_3377_; 
v_res_3376_ = l_Lean_Widget_msgToInteractiveDiagnostic___lam__1(v_x_3375_);
lean_dec(v_x_3375_);
v_r_3377_ = lean_box(v_res_3376_);
return v_r_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic(lean_object* v_text_3416_, lean_object* v_m_3417_, uint8_t v_hasWidgets_3418_){
_start:
{
lean_object* v___y_3421_; lean_object* v___y_3422_; lean_object* v___y_3423_; lean_object* v___y_3424_; lean_object* v___y_3425_; lean_object* v___y_3426_; lean_object* v___y_3427_; lean_object* v___y_3428_; lean_object* v___y_3429_; lean_object* v_pos_3433_; lean_object* v_endPos_3434_; uint8_t v_keepFullRange_3435_; uint8_t v_severity_3436_; uint8_t v_isSilent_3437_; lean_object* v_data_3438_; uint8_t v___y_3440_; lean_object* v___y_3441_; lean_object* v___y_3442_; lean_object* v___y_3443_; lean_object* v___y_3444_; lean_object* v___y_3445_; lean_object* v___y_3446_; lean_object* v___y_3447_; lean_object* v___y_3448_; uint8_t v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; lean_object* v___y_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___f_3480_; lean_object* v___f_3481_; uint8_t v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v___y_3486_; lean_object* v___y_3487_; lean_object* v___y_3488_; lean_object* v___y_3489_; uint8_t v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3508_; lean_object* v___y_3509_; uint8_t v___y_3510_; lean_object* v_low_3516_; lean_object* v___y_3518_; lean_object* v___y_3519_; lean_object* v___y_3526_; 
v_pos_3433_ = lean_ctor_get(v_m_3417_, 1);
lean_inc_ref_n(v_pos_3433_, 2);
v_endPos_3434_ = lean_ctor_get(v_m_3417_, 2);
lean_inc(v_endPos_3434_);
v_keepFullRange_3435_ = lean_ctor_get_uint8(v_m_3417_, sizeof(void*)*5);
v_severity_3436_ = lean_ctor_get_uint8(v_m_3417_, sizeof(void*)*5 + 1);
v_isSilent_3437_ = lean_ctor_get_uint8(v_m_3417_, sizeof(void*)*5 + 2);
v_data_3438_ = lean_ctor_get(v_m_3417_, 4);
lean_inc(v_data_3438_);
lean_dec_ref(v_m_3417_);
v___f_3480_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__2));
v___f_3481_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__3));
lean_inc_ref(v_text_3416_);
v_low_3516_ = l_Lean_FileMap_leanPosToLspPos(v_text_3416_, v_pos_3433_);
if (!lean_is_scalar(v_endPos_3434_))
{
lean_object* v_val_3548_; 
v_val_3548_ = lean_ctor_get(v_endPos_3434_, 0);
lean_inc(v_val_3548_);
v___y_3526_ = v_val_3548_;
goto v___jp_3525_;
}
else
{
lean_inc_ref(v_pos_3433_);
v___y_3526_ = v_pos_3433_;
goto v___jp_3525_;
}
v___jp_3420_:
{
lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; 
v___x_3430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___y_3423_);
v___x_3431_ = lean_box(0);
lean_inc(v___y_3421_);
lean_inc(v___y_3428_);
lean_inc(v___y_3427_);
lean_inc(v___y_3426_);
v___x_3432_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3432_, 0, v___y_3424_);
lean_ctor_set(v___x_3432_, 1, v___x_3430_);
lean_ctor_set(v___x_3432_, 2, v___y_3422_);
lean_ctor_set(v___x_3432_, 3, v___y_3426_);
lean_ctor_set(v___x_3432_, 4, v___y_3429_);
lean_ctor_set(v___x_3432_, 5, v___y_3427_);
lean_ctor_set(v___x_3432_, 6, v___y_3425_);
lean_ctor_set(v___x_3432_, 7, v___y_3428_);
lean_ctor_set(v___x_3432_, 8, v___y_3421_);
lean_ctor_set(v___x_3432_, 9, v___x_3431_);
lean_ctor_set(v___x_3432_, 10, v___x_3431_);
return v___x_3432_;
}
v___jp_3439_:
{
lean_object* v___x_3449_; lean_object* v___x_3450_; 
v___x_3449_ = l_Lean_MessageData_kind(v_data_3438_);
lean_dec(v_data_3438_);
v___x_3450_ = l_Lean_errorNameOfKind_x3f(v___x_3449_);
lean_dec(v___x_3449_);
if (!lean_is_scalar(v___x_3450_))
{
lean_object* v_val_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3461_; 
v_val_3452_ = lean_ctor_get(v___x_3450_, 0);
v_isSharedCheck_3461_ = !lean_is_exclusive(v___x_3450_);
if (v_isSharedCheck_3461_ == 0)
{
v___x_3454_ = v___x_3450_;
v_isShared_3455_ = v_isSharedCheck_3461_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_val_3452_);
lean_dec(v___x_3450_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3461_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3459_; 
v___x_3456_ = l_Lean_Name_toString(v_val_3452_, v___y_3440_);
v___x_3457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3456_);
if (v_isShared_3455_ == 0)
{
lean_ctor_set(v___x_3454_, 0, v___x_3457_);
v___x_3459_ = v___x_3454_;
goto v_reusejp_3458_;
}
else
{
lean_object* v_reuseFailAlloc_3460_; 
v_reuseFailAlloc_3460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3460_, 0, v___x_3457_);
v___x_3459_ = v_reuseFailAlloc_3460_;
goto v_reusejp_3458_;
}
v_reusejp_3458_:
{
v___y_3421_ = v___y_3441_;
v___y_3422_ = v___y_3442_;
v___y_3423_ = v___y_3443_;
v___y_3424_ = v___y_3444_;
v___y_3425_ = v___y_3448_;
v___y_3426_ = v___y_3445_;
v___y_3427_ = v___y_3446_;
v___y_3428_ = v___y_3447_;
v___y_3429_ = v___x_3459_;
goto v___jp_3420_;
}
}
}
else
{
lean_object* v___x_3451_; 
v___x_3451_ = lean_box(0);
v___y_3421_ = v___y_3441_;
v___y_3422_ = v___y_3442_;
v___y_3423_ = v___y_3443_;
v___y_3424_ = v___y_3444_;
v___y_3425_ = v___y_3448_;
v___y_3426_ = v___y_3445_;
v___y_3427_ = v___y_3446_;
v___y_3428_ = v___y_3447_;
v___y_3429_ = v___x_3451_;
goto v___jp_3420_;
}
}
v___jp_3462_:
{
lean_object* v___x_3471_; lean_object* v___y_3472_; uint8_t v___y_3473_; 
v___x_3471_ = lean_unsigned_to_nat(0u);
lean_inc(v_data_3438_);
{
struct lean_results_1 _res = l_Lean_Widget_msgToInteractive(v_data_3438_, v_hasWidgets_3418_, v___x_3471_);
v___y_3472_ = _res.v0;
v___y_3473_ = _res.v1;
}
if (v___y_3473_ == 0)
{
v___y_3440_ = v___y_3463_;
v___y_3441_ = v___y_3470_;
v___y_3442_ = v___y_3464_;
v___y_3443_ = v___y_3465_;
v___y_3444_ = v___y_3466_;
v___y_3445_ = v___y_3467_;
v___y_3446_ = v___y_3468_;
v___y_3447_ = v___y_3469_;
v___y_3448_ = v___y_3472_;
goto v___jp_3439_;
}
else
{
lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; 
v___x_3474_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__0));
v___x_3475_ = lean_io_error_to_string(v___y_3472_);
v___x_3476_ = lean_string_append(v___x_3474_, v___x_3475_);
lean_dec_ref(v___x_3475_);
v___x_3477_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__1));
v___x_3478_ = lean_string_append(v___x_3476_, v___x_3477_);
v___x_3479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3479_, 0, v___x_3478_);
v___y_3440_ = v___y_3463_;
v___y_3441_ = v___y_3470_;
v___y_3442_ = v___y_3464_;
v___y_3443_ = v___y_3465_;
v___y_3444_ = v___y_3466_;
v___y_3445_ = v___y_3467_;
v___y_3446_ = v___y_3468_;
v___y_3447_ = v___y_3469_;
v___y_3448_ = v___x_3479_;
goto v___jp_3439_;
}
}
v___jp_3482_:
{
uint8_t v___x_3490_; 
lean_inc(v_data_3438_);
v___x_3490_ = l_Lean_MessageData_hasTag(v___f_3480_, v_data_3438_);
if (v___x_3490_ == 0)
{
uint8_t v___x_3491_; 
lean_inc(v_data_3438_);
v___x_3491_ = l_Lean_MessageData_hasTag(v___f_3481_, v_data_3438_);
if (v___x_3491_ == 0)
{
lean_object* v___x_3492_; 
v___x_3492_ = lean_box(0);
v___y_3463_ = v___y_3483_;
v___y_3464_ = v___y_3484_;
v___y_3465_ = v___y_3485_;
v___y_3466_ = v___y_3486_;
v___y_3467_ = v___y_3487_;
v___y_3468_ = v___y_3488_;
v___y_3469_ = v___y_3489_;
v___y_3470_ = v___x_3492_;
goto v___jp_3462_;
}
else
{
lean_object* v___x_3493_; 
v___x_3493_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__5));
v___y_3463_ = v___y_3483_;
v___y_3464_ = v___y_3484_;
v___y_3465_ = v___y_3485_;
v___y_3466_ = v___y_3486_;
v___y_3467_ = v___y_3487_;
v___y_3468_ = v___y_3488_;
v___y_3469_ = v___y_3489_;
v___y_3470_ = v___x_3493_;
goto v___jp_3462_;
}
}
else
{
lean_object* v___x_3494_; 
v___x_3494_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__7));
v___y_3463_ = v___y_3483_;
v___y_3464_ = v___y_3484_;
v___y_3465_ = v___y_3485_;
v___y_3466_ = v___y_3486_;
v___y_3467_ = v___y_3487_;
v___y_3468_ = v___y_3488_;
v___y_3469_ = v___y_3489_;
v___y_3470_ = v___x_3494_;
goto v___jp_3462_;
}
}
v___jp_3495_:
{
lean_object* v_source_x3f_3501_; uint8_t v___x_3502_; 
v_source_x3f_3501_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__9));
lean_inc(v_data_3438_);
v___x_3502_ = l_Lean_MessageData_isDeprecationWarning(v_data_3438_);
if (v___x_3502_ == 0)
{
uint8_t v___x_3503_; 
lean_inc(v_data_3438_);
v___x_3503_ = l_Lean_MessageData_isUnusedVariableWarning(v_data_3438_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3504_; 
v___x_3504_ = lean_box(0);
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3498_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v_source_x3f_3501_;
v___y_3489_ = v___x_3504_;
goto v___jp_3482_;
}
else
{
lean_object* v___x_3505_; 
v___x_3505_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__11));
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3498_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v_source_x3f_3501_;
v___y_3489_ = v___x_3505_;
goto v___jp_3482_;
}
}
else
{
lean_object* v___x_3506_; 
v___x_3506_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__13));
v___y_3483_ = v___y_3496_;
v___y_3484_ = v___y_3497_;
v___y_3485_ = v___y_3498_;
v___y_3486_ = v___y_3499_;
v___y_3487_ = v___y_3500_;
v___y_3488_ = v_source_x3f_3501_;
v___y_3489_ = v___x_3506_;
goto v___jp_3482_;
}
}
v___jp_3507_:
{
lean_object* v___x_3511_; lean_object* v_severity_x3f_3512_; uint8_t v___x_3513_; 
v___x_3511_ = lean_box(v___y_3510_);
v_severity_x3f_3512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_severity_x3f_3512_, 0, v___x_3511_);
v___x_3513_ = 1;
if (v_isSilent_3437_ == 0)
{
lean_object* v___x_3514_; 
v___x_3514_ = lean_box(0);
v___y_3496_ = v___x_3513_;
v___y_3497_ = v_severity_x3f_3512_;
v___y_3498_ = v___y_3508_;
v___y_3499_ = v___y_3509_;
v___y_3500_ = v___x_3514_;
goto v___jp_3495_;
}
else
{
lean_object* v___x_3515_; 
v___x_3515_ = ((lean_object*)(l_Lean_Widget_msgToInteractiveDiagnostic___closed__14));
v___y_3496_ = v___x_3513_;
v___y_3497_ = v_severity_x3f_3512_;
v___y_3498_ = v___y_3508_;
v___y_3499_ = v___y_3509_;
v___y_3500_ = v___x_3515_;
goto v___jp_3495_;
}
}
v___jp_3517_:
{
lean_object* v_range_3520_; lean_object* v_fullRange_3521_; 
lean_inc_ref(v_low_3516_);
v_range_3520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_range_3520_, 0, v_low_3516_);
lean_ctor_set(v_range_3520_, 1, v___y_3519_);
v_fullRange_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_fullRange_3521_, 0, v_low_3516_);
lean_ctor_set(v_fullRange_3521_, 1, v___y_3518_);
switch(v_severity_3436_)
{
case 0:
{
uint8_t v___x_3522_; 
v___x_3522_ = 2;
v___y_3508_ = v_fullRange_3521_;
v___y_3509_ = v_range_3520_;
v___y_3510_ = v___x_3522_;
goto v___jp_3507_;
}
case 1:
{
uint8_t v___x_3523_; 
v___x_3523_ = 1;
v___y_3508_ = v_fullRange_3521_;
v___y_3509_ = v_range_3520_;
v___y_3510_ = v___x_3523_;
goto v___jp_3507_;
}
case 2:
{
uint8_t v___x_3524_; 
v___x_3524_ = 0;
v___y_3508_ = v_fullRange_3521_;
v___y_3509_ = v_range_3520_;
v___y_3510_ = v___x_3524_;
goto v___jp_3507_;
}
default: LEAN_UNREACHABLE();
}
}
v___jp_3525_:
{
lean_object* v_fullHigh_3527_; 
lean_inc_ref(v_text_3416_);
v_fullHigh_3527_ = l_Lean_FileMap_leanPosToLspPos(v_text_3416_, v___y_3526_);
if (!lean_is_scalar(v_endPos_3434_))
{
if (v_keepFullRange_3435_ == 0)
{
lean_object* v_val_3528_; lean_object* v_line_3529_; lean_object* v_line_3530_; uint8_t v___x_3531_; 
v_val_3528_ = lean_ctor_get(v_endPos_3434_, 0);
lean_inc(v_val_3528_);
lean_dec_ref_known(v_endPos_3434_, 1);
v_line_3529_ = lean_ctor_get(v_pos_3433_, 0);
lean_inc(v_line_3529_);
lean_dec_ref(v_pos_3433_);
v_line_3530_ = lean_ctor_get(v_val_3528_, 0);
v___x_3531_ = lean_nat_dec_lt(v_line_3529_, v_line_3530_);
if (v___x_3531_ == 0)
{
lean_object* v___x_3532_; 
lean_dec(v_line_3529_);
v___x_3532_ = l_Lean_FileMap_leanPosToLspPos(v_text_3416_, v_val_3528_);
v___y_3518_ = v_fullHigh_3527_;
v___y_3519_ = v___x_3532_;
goto v___jp_3517_;
}
else
{
lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3543_; 
v_isSharedCheck_3543_ = !lean_is_exclusive(v_val_3528_);
if (v_isSharedCheck_3543_ == 0)
{
lean_object* v_unused_3544_; lean_object* v_unused_3545_; 
v_unused_3544_ = lean_ctor_get(v_val_3528_, 1);
lean_dec(v_unused_3544_);
v_unused_3545_ = lean_ctor_get(v_val_3528_, 0);
lean_dec(v_unused_3545_);
v___x_3534_ = v_val_3528_;
v_isShared_3535_ = v_isSharedCheck_3543_;
goto v_resetjp_3533_;
}
else
{
lean_dec(v_val_3528_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3543_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3540_; 
v___x_3536_ = lean_unsigned_to_nat(1u);
v___x_3537_ = lean_nat_add(v_line_3529_, v___x_3536_);
lean_dec(v_line_3529_);
v___x_3538_ = lean_unsigned_to_nat(0u);
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 1, v___x_3538_);
lean_ctor_set(v___x_3534_, 0, v___x_3537_);
v___x_3540_ = v___x_3534_;
goto v_reusejp_3539_;
}
else
{
lean_object* v_reuseFailAlloc_3542_; 
v_reuseFailAlloc_3542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3542_, 0, v___x_3537_);
lean_ctor_set(v_reuseFailAlloc_3542_, 1, v___x_3538_);
v___x_3540_ = v_reuseFailAlloc_3542_;
goto v_reusejp_3539_;
}
v_reusejp_3539_:
{
lean_object* v___x_3541_; 
v___x_3541_ = l_Lean_FileMap_leanPosToLspPos(v_text_3416_, v___x_3540_);
v___y_3518_ = v_fullHigh_3527_;
v___y_3519_ = v___x_3541_;
goto v___jp_3517_;
}
}
}
}
else
{
lean_object* v_val_3546_; lean_object* v___x_3547_; 
lean_dec_ref(v_pos_3433_);
v_val_3546_ = lean_ctor_get(v_endPos_3434_, 0);
lean_inc(v_val_3546_);
lean_dec_ref_known(v_endPos_3434_, 1);
v___x_3547_ = l_Lean_FileMap_leanPosToLspPos(v_text_3416_, v_val_3546_);
v___y_3518_ = v_fullHigh_3527_;
v___y_3519_ = v___x_3547_;
goto v___jp_3517_;
}
}
else
{
lean_dec_ref(v_pos_3433_);
lean_dec_ref(v_text_3416_);
lean_inc_ref(v_low_3516_);
v___y_3518_ = v_fullHigh_3527_;
v___y_3519_ = v_low_3516_;
goto v___jp_3517_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_msgToInteractiveDiagnostic___boxed(lean_object* v_text_3549_, lean_object* v_m_3550_, lean_object* v_hasWidgets_3551_, lean_object* v_a_3552_){
_start:
{
uint8_t v_hasWidgets_boxed_3553_; lean_object* v_res_3554_; 
v_hasWidgets_boxed_3553_ = lean_unbox(v_hasWidgets_3551_);
v_res_3554_ = l_Lean_Widget_msgToInteractiveDiagnostic(v_text_3549_, v_m_3550_, v_hasWidgets_boxed_3553_);
return v_res_3554_;
}
}
lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Widget_InteractiveGoal(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Subarray_Split(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_UnusedVariables(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_InteractiveDiagnostic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_InteractiveGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Subarray_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_UnusedVariables(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Widget_instInhabitedMsgEmbed_default = _init_l_Lean_Widget_instInhabitedMsgEmbed_default();
lean_mark_persistent(l_Lean_Widget_instInhabitedMsgEmbed_default);
l_Lean_Widget_instInhabitedMsgEmbed = _init_l_Lean_Widget_instInhabitedMsgEmbed();
lean_mark_persistent(l_Lean_Widget_instInhabitedMsgEmbed);
l_Lean_Widget_instInhabitedEmbedFmt_default = _init_l_Lean_Widget_instInhabitedEmbedFmt_default();
lean_mark_persistent(l_Lean_Widget_instInhabitedEmbedFmt_default);
l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_instInhabitedEmbedFmt = _init_l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_instInhabitedEmbedFmt();
lean_mark_persistent(l___private_Lean_Widget_InteractiveDiagnostic_0__Lean_Widget_instInhabitedEmbedFmt);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_InteractiveDiagnostic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* initialize_Lean_Widget_InteractiveGoal(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Subarray_Split(uint8_t builtin);
lean_object* initialize_Lean_Linter_UnusedVariables(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_InteractiveDiagnostic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Widget_InteractiveGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Subarray_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_UnusedVariables(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_InteractiveDiagnostic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_InteractiveDiagnostic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_InteractiveDiagnostic(builtin);
}
#ifdef __cplusplus
}
#endif
