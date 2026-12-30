// Lean compiler output
// Module: Lean.Meta.CongrTheorems
// Imports: public import Lean.AddDecl public import Lean.ReservedNameAction import Lean.Structure import Lean.Meta.Tactic.Subst import Lean.Meta.FunInfo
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
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_LocalContext_getFVar_x21(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* lean_name_append_after(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_isSubobjectField_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedParamInfo_default;
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* lean_expr_instantiate(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FunInfo_getArity(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_setBinderInfo(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkMapDeclarationExtension___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_LocalDecl_binderInfo(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_Expr_replaceFVars(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_find_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Meta_mkEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_appendBefore(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
uint8_t l_String_Slice_isNat(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_ConstantInfo_levelParams(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_MapDeclarationExtension_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addDecl(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_realizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_toNatImpl_x21(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
uint8_t l_Lean_Environment_containsOnBranch(lean_object*, lean_object*);
struct lean_results_1 l_Lean_executeReservedNameAction(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
struct lean_results_1 l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerReservedNameAction(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_instInhabitedCongrArgKind_default;
LEAN_EXPORT uint8_t l_Lean_Meta_instInhabitedCongrArgKind;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.CongrArgKind.fixed"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__0 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__1 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__1_value;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.CongrArgKind.fixedNoParam"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__2 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__2_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__2_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__3 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__3_value;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Meta.CongrArgKind.eq"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__4 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__4_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__4_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__5 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__5_value;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Meta.CongrArgKind.cast"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__6 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__6_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__6_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__7 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__7_value;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.CongrArgKind.heq"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__8 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__8_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__8_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__9 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__9_value;
static const lean_string_object l_Lean_Meta_instReprCongrArgKind_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.CongrArgKind.subsingletonInst"};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__10 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__10_value;
static const lean_ctor_object l_Lean_Meta_instReprCongrArgKind_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__10_value)}};
static const lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__11 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind_repr___closed__11_value;
static lean_once_cell_t l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__12;
static lean_once_cell_t l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_instReprCongrArgKind_repr___closed__13;
LEAN_EXPORT lean_object* l_Lean_Meta_instReprCongrArgKind_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_instReprCongrArgKind_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instReprCongrArgKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instReprCongrArgKind_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instReprCongrArgKind___closed__0 = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instReprCongrArgKind = (const lean_object*)&l_Lean_Meta_instReprCongrArgKind___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_instBEqCongrArgKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_instBEqCongrArgKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_instBEqCongrArgKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instBEqCongrArgKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_instBEqCongrArgKind___closed__0 = (const lean_object*)&l_Lean_Meta_instBEqCongrArgKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instBEqCongrArgKind = (const lean_object*)&l_Lean_Meta_instBEqCongrArgKind___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "e"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 154, 90, 102, 217, 192, 49, 255)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__3 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__4 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkHCongrWithArity___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "failed to generate `hcongr` theorem: expected "};
static const lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_mkHCongrWithArity___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = " arguments, but got "};
static const lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3;
static const lean_string_object l_Lean_Meta_mkHCongrWithArity___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " for"};
static const lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_getCongrSimpKinds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_getCongrSimpKinds___closed__0 = (const lean_object*)&l_Lean_Meta_getCongrSimpKinds___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCongrSimpKinds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCongrSimpKinds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCongrSimpKindsForArgZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getCongrSimpKindsForArgZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_hyp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_hyp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_decSubsingleton_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_decSubsingleton_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Subsingleton"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 130, 42, 228, 248, 162, 23, 186)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(79, 85, 152, 16, 239, 41, 62, 212)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__3_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2_value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.mkCongrSimpCore\?.mkProof.go"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.CongrTheorems"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.CongrTheorems.0.Lean.Meta.mkCongrSimpCore\?.mk\?.go"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "e_"};
static const lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpCore_x3f(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimp_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_hcongrThmSuffixBase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "hcongr"};
static const lean_object* l_Lean_Meta_hcongrThmSuffixBase___closed__0 = (const lean_object*)&l_Lean_Meta_hcongrThmSuffixBase___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_hcongrThmSuffixBase = (const lean_object*)&l_Lean_Meta_hcongrThmSuffixBase___closed__0_value;
static const lean_string_object l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "hcongr_"};
static const lean_object* l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0 = (const lean_object*)&l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_hcongrThmSuffixBasePrefix = (const lean_object*)&l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_Meta_isHCongrReservedNameSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isHCongrReservedNameSuffix___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_congrSimpSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "congr_simp"};
static const lean_object* l_Lean_Meta_congrSimpSuffix___closed__0 = (const lean_object*)&l_Lean_Meta_congrSimpSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_congrSimpSuffix = (const lean_object*)&l_Lean_Meta_congrSimpSuffix___closed__0_value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "congr"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "thm"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(56, 82, 209, 127, 228, 246, 91, 162)}};
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(207, 141, 208, 58, 7, 230, 107, 112)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "CongrTheorems"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(95, 224, 213, 6, 189, 51, 239, 200)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(146, 140, 44, 156, 105, 54, 226, 29)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(147, 41, 252, 212, 29, 253, 12, 67)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(27, 81, 65, 75, 45, 89, 43, 189)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 167, 132, 254, 103, 165, 136, 43)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(67, 26, 60, 185, 66, 206, 188, 95)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(14, 26, 15, 119, 133, 253, 114, 42)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 116, 182, 41, 116, 135, 13, 170)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(243, 27, 116, 143, 64, 80, 226, 54)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
static const lean_array_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "congrKindsExt"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(239, 7, 195, 199, 246, 152, 65, 143)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_congrKindsExt;
LEAN_EXPORT uint8_t l_Lean_Meta_isCongrReservedNameSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isCongrReservedNameSuffix___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_isCongrReservedNameSuffix___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "declared `"};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__2(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static const lean_array_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.mkHCongrWithArityForConst\?"};
static const lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArityForConst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.mkCongrSimpForConst\?"};
static const lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCongrSimpForConst_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "failed to generate `"};
static const lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_mkCongrSimpForConst_x3f___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1;
static const lean_string_object l_Lean_Meta_mkCongrSimpForConst_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "` "};
static const lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_mkCongrSimpForConst_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Meta_CongrArgKind_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Meta_CongrArgKind_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Meta_CongrArgKind_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___redArg(lean_object* v_fixed_22_){
_start:
{
lean_inc(v_fixed_22_);
return v_fixed_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___redArg___boxed(lean_object* v_fixed_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Meta_CongrArgKind_fixed_elim___redArg(v_fixed_23_);
lean_dec(v_fixed_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_fixed_28_){
_start:
{
lean_inc(v_fixed_28_);
return v_fixed_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixed_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_fixed_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Meta_CongrArgKind_fixed_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_fixed_32_);
lean_dec(v_fixed_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___redArg(lean_object* v_fixedNoParam_35_){
_start:
{
lean_inc(v_fixedNoParam_35_);
return v_fixedNoParam_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___redArg___boxed(lean_object* v_fixedNoParam_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Meta_CongrArgKind_fixedNoParam_elim___redArg(v_fixedNoParam_36_);
lean_dec(v_fixedNoParam_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_fixedNoParam_41_){
_start:
{
lean_inc(v_fixedNoParam_41_);
return v_fixedNoParam_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_fixedNoParam_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_fixedNoParam_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Meta_CongrArgKind_fixedNoParam_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_fixedNoParam_45_);
lean_dec(v_fixedNoParam_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___redArg(lean_object* v_eq_48_){
_start:
{
lean_inc(v_eq_48_);
return v_eq_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___redArg___boxed(lean_object* v_eq_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Meta_CongrArgKind_eq_elim___redArg(v_eq_49_);
lean_dec(v_eq_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_eq_54_){
_start:
{
lean_inc(v_eq_54_);
return v_eq_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_eq_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_eq_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Meta_CongrArgKind_eq_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_eq_58_);
lean_dec(v_eq_58_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___redArg(lean_object* v_cast_61_){
_start:
{
lean_inc(v_cast_61_);
return v_cast_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___redArg___boxed(lean_object* v_cast_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Lean_Meta_CongrArgKind_cast_elim___redArg(v_cast_62_);
lean_dec(v_cast_62_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim(lean_object* v_motive_64_, uint8_t v_t_65_, lean_object* v_h_66_, lean_object* v_cast_67_){
_start:
{
lean_inc(v_cast_67_);
return v_cast_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_cast_elim___boxed(lean_object* v_motive_68_, lean_object* v_t_69_, lean_object* v_h_70_, lean_object* v_cast_71_){
_start:
{
uint8_t v_t_boxed_72_; lean_object* v_res_73_; 
v_t_boxed_72_ = lean_unbox(v_t_69_);
v_res_73_ = l_Lean_Meta_CongrArgKind_cast_elim(v_motive_68_, v_t_boxed_72_, v_h_70_, v_cast_71_);
lean_dec(v_cast_71_);
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___redArg(lean_object* v_heq_74_){
_start:
{
lean_inc(v_heq_74_);
return v_heq_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___redArg___boxed(lean_object* v_heq_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_Meta_CongrArgKind_heq_elim___redArg(v_heq_75_);
lean_dec(v_heq_75_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim(lean_object* v_motive_77_, uint8_t v_t_78_, lean_object* v_h_79_, lean_object* v_heq_80_){
_start:
{
lean_inc(v_heq_80_);
return v_heq_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_heq_elim___boxed(lean_object* v_motive_81_, lean_object* v_t_82_, lean_object* v_h_83_, lean_object* v_heq_84_){
_start:
{
uint8_t v_t_boxed_85_; lean_object* v_res_86_; 
v_t_boxed_85_ = lean_unbox(v_t_82_);
v_res_86_ = l_Lean_Meta_CongrArgKind_heq_elim(v_motive_81_, v_t_boxed_85_, v_h_83_, v_heq_84_);
lean_dec(v_heq_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___redArg(lean_object* v_subsingletonInst_87_){
_start:
{
lean_inc(v_subsingletonInst_87_);
return v_subsingletonInst_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___redArg___boxed(lean_object* v_subsingletonInst_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_Lean_Meta_CongrArgKind_subsingletonInst_elim___redArg(v_subsingletonInst_88_);
lean_dec(v_subsingletonInst_88_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim(lean_object* v_motive_90_, uint8_t v_t_91_, lean_object* v_h_92_, lean_object* v_subsingletonInst_93_){
_start:
{
lean_inc(v_subsingletonInst_93_);
return v_subsingletonInst_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_CongrArgKind_subsingletonInst_elim___boxed(lean_object* v_motive_94_, lean_object* v_t_95_, lean_object* v_h_96_, lean_object* v_subsingletonInst_97_){
_start:
{
uint8_t v_t_boxed_98_; lean_object* v_res_99_; 
v_t_boxed_98_ = lean_unbox(v_t_95_);
v_res_99_ = l_Lean_Meta_CongrArgKind_subsingletonInst_elim(v_motive_94_, v_t_boxed_98_, v_h_96_, v_subsingletonInst_97_);
lean_dec(v_subsingletonInst_97_);
return v_res_99_;
}
}
static uint8_t _init_l_Lean_Meta_instInhabitedCongrArgKind_default(void){
_start:
{
uint8_t v___x_100_; 
v___x_100_ = 0;
return v___x_100_;
}
}
static uint8_t _init_l_Lean_Meta_instInhabitedCongrArgKind(void){
_start:
{
uint8_t v___x_101_; 
v___x_101_ = 0;
return v___x_101_;
}
}
static lean_object* _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12(void){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_unsigned_to_nat(2u);
v___x_121_ = lean_nat_to_int(v___x_120_);
return v___x_121_;
}
}
static lean_object* _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_unsigned_to_nat(1u);
v___x_123_ = lean_nat_to_int(v___x_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprCongrArgKind_repr(uint8_t v_x_124_, lean_object* v_prec_125_){
_start:
{
lean_object* v___y_127_; lean_object* v___y_134_; lean_object* v___y_141_; lean_object* v___y_148_; lean_object* v___y_155_; lean_object* v___y_162_; 
switch(v_x_124_)
{
case 0:
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = lean_unsigned_to_nat(1024u);
v___x_169_ = lean_nat_dec_le(v___x_168_, v_prec_125_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_127_ = v___x_170_;
goto v___jp_126_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_127_ = v___x_171_;
goto v___jp_126_;
}
}
case 1:
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = lean_unsigned_to_nat(1024u);
v___x_173_ = lean_nat_dec_le(v___x_172_, v_prec_125_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; 
v___x_174_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_134_ = v___x_174_;
goto v___jp_133_;
}
else
{
lean_object* v___x_175_; 
v___x_175_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_134_ = v___x_175_;
goto v___jp_133_;
}
}
case 2:
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = lean_unsigned_to_nat(1024u);
v___x_177_ = lean_nat_dec_le(v___x_176_, v_prec_125_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; 
v___x_178_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_141_ = v___x_178_;
goto v___jp_140_;
}
else
{
lean_object* v___x_179_; 
v___x_179_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_141_ = v___x_179_;
goto v___jp_140_;
}
}
case 3:
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = lean_unsigned_to_nat(1024u);
v___x_181_ = lean_nat_dec_le(v___x_180_, v_prec_125_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
v___x_182_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_148_ = v___x_182_;
goto v___jp_147_;
}
else
{
lean_object* v___x_183_; 
v___x_183_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_148_ = v___x_183_;
goto v___jp_147_;
}
}
case 4:
{
lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_184_ = lean_unsigned_to_nat(1024u);
v___x_185_ = lean_nat_dec_le(v___x_184_, v_prec_125_);
if (v___x_185_ == 0)
{
lean_object* v___x_186_; 
v___x_186_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_155_ = v___x_186_;
goto v___jp_154_;
}
else
{
lean_object* v___x_187_; 
v___x_187_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_155_ = v___x_187_;
goto v___jp_154_;
}
}
case 5:
{
lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_188_ = lean_unsigned_to_nat(1024u);
v___x_189_ = lean_nat_dec_le(v___x_188_, v_prec_125_);
if (v___x_189_ == 0)
{
lean_object* v___x_190_; 
v___x_190_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__12, &l_Lean_Meta_instReprCongrArgKind_repr___closed__12_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__12);
v___y_162_ = v___x_190_;
goto v___jp_161_;
}
else
{
lean_object* v___x_191_; 
v___x_191_ = lean_obj_once(&l_Lean_Meta_instReprCongrArgKind_repr___closed__13, &l_Lean_Meta_instReprCongrArgKind_repr___closed__13_once, _init_l_Lean_Meta_instReprCongrArgKind_repr___closed__13);
v___y_162_ = v___x_191_;
goto v___jp_161_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_126_:
{
lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_128_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__1));
lean_inc(v___y_127_);
v___x_129_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_129_, 0, v___y_127_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
v___x_130_ = 0;
v___x_131_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_131_, 0, v___x_129_);
lean_ctor_set_uint8(v___x_131_, sizeof(void*)*1, v___x_130_);
v___x_132_ = l_Repr_addAppParen(v___x_131_, v_prec_125_);
return v___x_132_;
}
v___jp_133_:
{
lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_135_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__3));
lean_inc(v___y_134_);
v___x_136_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_136_, 0, v___y_134_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v___x_137_ = 0;
v___x_138_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_138_, 0, v___x_136_);
lean_ctor_set_uint8(v___x_138_, sizeof(void*)*1, v___x_137_);
v___x_139_ = l_Repr_addAppParen(v___x_138_, v_prec_125_);
return v___x_139_;
}
v___jp_140_:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_142_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__5));
lean_inc(v___y_141_);
v___x_143_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_143_, 0, v___y_141_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
v___x_144_ = 0;
v___x_145_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_145_, 0, v___x_143_);
lean_ctor_set_uint8(v___x_145_, sizeof(void*)*1, v___x_144_);
v___x_146_ = l_Repr_addAppParen(v___x_145_, v_prec_125_);
return v___x_146_;
}
v___jp_147_:
{
lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_149_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__7));
lean_inc(v___y_148_);
v___x_150_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_150_, 0, v___y_148_);
lean_ctor_set(v___x_150_, 1, v___x_149_);
v___x_151_ = 0;
v___x_152_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_152_, 0, v___x_150_);
lean_ctor_set_uint8(v___x_152_, sizeof(void*)*1, v___x_151_);
v___x_153_ = l_Repr_addAppParen(v___x_152_, v_prec_125_);
return v___x_153_;
}
v___jp_154_:
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_156_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__9));
lean_inc(v___y_155_);
v___x_157_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_157_, 0, v___y_155_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
v___x_158_ = 0;
v___x_159_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_159_, 0, v___x_157_);
lean_ctor_set_uint8(v___x_159_, sizeof(void*)*1, v___x_158_);
v___x_160_ = l_Repr_addAppParen(v___x_159_, v_prec_125_);
return v___x_160_;
}
v___jp_161_:
{
lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; 
v___x_163_ = ((lean_object*)(l_Lean_Meta_instReprCongrArgKind_repr___closed__11));
lean_inc(v___y_162_);
v___x_164_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_164_, 0, v___y_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = 0;
v___x_166_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_166_, 0, v___x_164_);
lean_ctor_set_uint8(v___x_166_, sizeof(void*)*1, v___x_165_);
v___x_167_ = l_Repr_addAppParen(v___x_166_, v_prec_125_);
return v___x_167_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instReprCongrArgKind_repr___boxed(lean_object* v_x_192_, lean_object* v_prec_193_){
_start:
{
uint8_t v_x_333__boxed_194_; lean_object* v_res_195_; 
v_x_333__boxed_194_ = lean_unbox(v_x_192_);
v_res_195_ = l_Lean_Meta_instReprCongrArgKind_repr(v_x_333__boxed_194_, v_prec_193_);
lean_dec(v_prec_193_);
return v_res_195_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_instBEqCongrArgKind_beq(uint8_t v_x_198_, uint8_t v_y_199_){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_200_ = lean_box(v_x_198_);
v___x_201_ = lean_obj_tag_nat(v___x_200_);
lean_dec(v___x_200_);
v___x_202_ = lean_box(v_y_199_);
v___x_203_ = lean_obj_tag_nat(v___x_202_);
lean_dec(v___x_202_);
v___x_204_ = lean_nat_dec_eq(v___x_201_, v___x_203_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_instBEqCongrArgKind_beq___boxed(lean_object* v_x_205_, lean_object* v_y_206_){
_start:
{
uint8_t v_x_24__boxed_207_; uint8_t v_y_25__boxed_208_; uint8_t v_res_209_; lean_object* v_r_210_; 
v_x_24__boxed_207_ = lean_unbox(v_x_205_);
v_y_25__boxed_208_ = lean_unbox(v_y_206_);
v_res_209_ = l_Lean_Meta_instBEqCongrArgKind_beq(v_x_24__boxed_207_, v_y_25__boxed_208_);
v_r_210_ = lean_box(v_res_209_);
return v_r_210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0(lean_object* v_as_214_, size_t v_sz_215_, size_t v_i_216_, lean_object* v_b_217_){
_start:
{
uint8_t v___x_218_; 
v___x_218_ = lean_usize_dec_lt(v_i_216_, v_sz_215_);
if (v___x_218_ == 0)
{
return v_b_217_;
}
else
{
lean_object* v_a_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; size_t v___x_226_; size_t v___x_227_; 
v_a_219_ = lean_array_uget_borrowed(v_as_214_, v_i_216_);
v___x_220_ = l_Lean_LocalContext_getFVar_x21(v_b_217_, v_a_219_);
v___x_221_ = l_Lean_LocalDecl_fvarId(v___x_220_);
v___x_222_ = l_Lean_LocalDecl_userName(v___x_220_);
lean_dec_ref(v___x_220_);
v___x_223_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___closed__0));
v___x_224_ = lean_name_append_after(v___x_222_, v___x_223_);
v___x_225_ = l_Lean_LocalContext_setUserName(v_b_217_, v___x_221_, v___x_224_);
lean_dec(v___x_221_);
v___x_226_ = ((size_t)1ULL);
v___x_227_ = lean_usize_add(v_i_216_, v___x_226_);
v_i_216_ = v___x_227_;
v_b_217_ = v___x_225_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0___boxed(lean_object* v_as_229_, lean_object* v_sz_230_, lean_object* v_i_231_, lean_object* v_b_232_){
_start:
{
size_t v_sz_boxed_233_; size_t v_i_boxed_234_; lean_object* v_res_235_; 
v_sz_boxed_233_ = lean_unbox_usize(v_sz_230_);
lean_dec(v_sz_230_);
v_i_boxed_234_ = lean_unbox_usize(v_i_231_);
lean_dec(v_i_231_);
v_res_235_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0(v_as_229_, v_sz_boxed_233_, v_i_boxed_234_, v_b_232_);
lean_dec_ref(v_as_229_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames(lean_object* v_ys_236_, lean_object* v_lctx_237_){
_start:
{
size_t v_sz_238_; size_t v___x_239_; lean_object* v___x_240_; 
v_sz_238_ = lean_array_size(v_ys_236_);
v___x_239_ = ((size_t)0ULL);
v___x_240_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames_spec__0(v_ys_236_, v_sz_238_, v___x_239_, v_lctx_237_);
return v___x_240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames___boxed(lean_object* v_ys_241_, lean_object* v_lctx_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames(v_ys_241_, v_lctx_242_);
lean_dec_ref(v_ys_241_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0(lean_object* v_as_244_, size_t v_sz_245_, size_t v_i_246_, lean_object* v_b_247_){
_start:
{
uint8_t v___x_248_; 
v___x_248_ = lean_usize_dec_lt(v_i_246_, v_sz_245_);
if (v___x_248_ == 0)
{
return v_b_247_;
}
else
{
lean_object* v_a_249_; lean_object* v___x_250_; lean_object* v___x_251_; uint8_t v___x_252_; lean_object* v___x_253_; size_t v___x_254_; size_t v___x_255_; 
v_a_249_ = lean_array_uget_borrowed(v_as_244_, v_i_246_);
v___x_250_ = l_Lean_LocalContext_getFVar_x21(v_b_247_, v_a_249_);
v___x_251_ = l_Lean_LocalDecl_fvarId(v___x_250_);
lean_dec_ref(v___x_250_);
v___x_252_ = 0;
v___x_253_ = l_Lean_LocalContext_setBinderInfo(v_b_247_, v___x_251_, v___x_252_);
lean_dec(v___x_251_);
v___x_254_ = ((size_t)1ULL);
v___x_255_ = lean_usize_add(v_i_246_, v___x_254_);
v_i_246_ = v___x_255_;
v_b_247_ = v___x_253_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0___boxed(lean_object* v_as_257_, lean_object* v_sz_258_, lean_object* v_i_259_, lean_object* v_b_260_){
_start:
{
size_t v_sz_boxed_261_; size_t v_i_boxed_262_; lean_object* v_res_263_; 
v_sz_boxed_261_ = lean_unbox_usize(v_sz_258_);
lean_dec(v_sz_258_);
v_i_boxed_262_ = lean_unbox_usize(v_i_259_);
lean_dec(v_i_259_);
v_res_263_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0(v_as_257_, v_sz_boxed_261_, v_i_boxed_262_, v_b_260_);
lean_dec_ref(v_as_257_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD(lean_object* v_ys_264_, lean_object* v_lctx_265_){
_start:
{
size_t v_sz_266_; size_t v___x_267_; lean_object* v___x_268_; 
v_sz_266_ = lean_array_size(v_ys_264_);
v___x_267_ = ((size_t)0ULL);
v___x_268_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD_spec__0(v_ys_264_, v_sz_266_, v___x_267_, v_lctx_265_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD___boxed(lean_object* v_ys_269_, lean_object* v_lctx_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD(v_ys_269_, v_lctx_270_);
lean_dec_ref(v_ys_269_);
return v_res_271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(lean_object* v_k_272_, lean_object* v_b_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; 
lean_inc(v___y_277_);
lean_inc_ref(v___y_276_);
lean_inc(v___y_275_);
lean_inc_ref(v___y_274_);
v___x_279_ = lean_apply_6(v_k_272_, v_b_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_279_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_279_);
lean_dec_ref(v___x_279_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_280_, lean_object* v_b_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_){
_start:
{
lean_object* v_res_287_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0(v_k_280_, v_b_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_);
v_res_287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_287_, 0, _res.v0);
}
lean_dec(v___y_285_);
lean_dec_ref(v___y_284_);
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
return v_res_287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg(lean_object* v_name_288_, uint8_t v_bi_289_, lean_object* v_type_290_, lean_object* v_k_291_, uint8_t v_kind_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
lean_object* v___f_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v___f_298_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_298_, 0, v_k_291_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_288_, v_bi_289_, v_type_290_, v___f_298_, v_kind_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
uint8_t v_tag_301_; 
v_tag_301_ = 0;
struct lean_results_1 _res = {v___y_299_, v_tag_301_};
return _res;
}
else
{
uint8_t v_tag_302_; 
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_302_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg___boxed(lean_object* v_name_303_, lean_object* v_bi_304_, lean_object* v_type_305_, lean_object* v_k_306_, lean_object* v_kind_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_){
_start:
{
uint8_t v_bi_boxed_313_; uint8_t v_kind_boxed_314_; lean_object* v_res_315_; 
v_bi_boxed_313_ = lean_unbox(v_bi_304_);
v_kind_boxed_314_ = lean_unbox(v_kind_307_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg(v_name_303_, v_bi_boxed_313_, v_type_305_, v_k_306_, v_kind_boxed_314_, v___y_308_, v___y_309_, v___y_310_, v___y_311_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(lean_object* v_name_316_, lean_object* v_type_317_, lean_object* v_k_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
uint8_t v___x_324_; uint8_t v___x_325_; 
v___x_324_ = 0;
v___x_325_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg(v_name_316_, v___x_324_, v_type_317_, v_k_318_, v___x_325_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg___boxed(lean_object* v_name_328_, lean_object* v_type_329_, lean_object* v_k_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_){
_start:
{
lean_object* v_res_336_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v_name_328_, v_type_329_, v_k_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0___boxed(lean_object* v_eqs_340_, lean_object* v_kinds_341_, lean_object* v_xs_342_, lean_object* v_ys_343_, lean_object* v_k_344_, lean_object* v___x_345_, lean_object* v_h_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0(v_eqs_340_, v_kinds_341_, v_xs_342_, v_ys_343_, v_k_344_, v___x_345_, v_h_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___x_345_);
return v_res_352_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1(lean_object* v_eqs_353_, lean_object* v_kinds_354_, lean_object* v_xs_355_, lean_object* v_ys_356_, lean_object* v_k_357_, lean_object* v___x_358_, lean_object* v_h_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v___x_365_; uint8_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_365_ = lean_array_push(v_eqs_353_, v_h_359_);
v___x_366_ = 2;
v___x_367_ = lean_box(v___x_366_);
v___x_368_ = lean_array_push(v_kinds_354_, v___x_367_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(v_xs_355_, v_ys_356_, v_k_357_, v___x_358_, v___x_365_, v___x_368_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1___boxed(lean_object* v_eqs_371_, lean_object* v_kinds_372_, lean_object* v_xs_373_, lean_object* v_ys_374_, lean_object* v_k_375_, lean_object* v___x_376_, lean_object* v_h_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1(v_eqs_371_, v_kinds_372_, v_xs_373_, v_ys_374_, v_k_375_, v___x_376_, v_h_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
lean_dec(v___x_376_);
return v_res_383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(lean_object* v_xs_384_, lean_object* v_ys_385_, lean_object* v_k_386_, lean_object* v_i_387_, lean_object* v_eqs_388_, lean_object* v_kinds_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = lean_array_get_size(v_xs_384_);
v___x_396_ = lean_nat_dec_lt(v_i_387_, v___x_395_);
if (v___x_396_ == 0)
{
lean_object* v___x_397_; 
lean_dec_ref(v_ys_385_);
lean_dec_ref(v_xs_384_);
lean_inc(v_a_393_);
lean_inc_ref(v_a_392_);
lean_inc(v_a_391_);
lean_inc_ref(v_a_390_);
v___x_397_ = lean_apply_7(v_k_386_, v_eqs_388_, v_kinds_389_, v_a_390_, v_a_391_, v_a_392_, v_a_393_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_397_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_397_);
lean_dec_ref(v___x_397_);
return _res;
}
else
{
lean_object* v___x_398_; lean_object* v_x_399_; lean_object* v_y_400_; lean_object* v___x_401_; 
v___x_398_ = l_Lean_instInhabitedExpr;
v_x_399_ = lean_array_get_borrowed(v___x_398_, v_xs_384_, v_i_387_);
v_y_400_ = lean_array_get_borrowed(v___x_398_, v_ys_385_, v_i_387_);
lean_inc(v_x_399_);
v___x_401_ = lean_infer_type(v_x_399_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
if (lean_ptr_tag(v___x_401_) == 0)
{
lean_object* v_a_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_a_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_a_402_);
lean_dec_ref_known(v___x_401_, 1);
v___x_403_ = l_Lean_Expr_cleanupAnnotations(v_a_402_);
lean_dec(v_a_402_);
lean_inc(v_y_400_);
v___x_404_ = lean_infer_type(v_y_400_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
if (lean_ptr_tag(v___x_404_) == 0)
{
lean_object* v_a_405_; lean_object* v___x_406_; uint8_t v___x_407_; 
v_a_405_ = lean_ctor_get(v___x_404_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_404_, 1);
v___x_406_ = l_Lean_Expr_cleanupAnnotations(v_a_405_);
lean_dec(v_a_405_);
v___x_407_ = lean_expr_eqv(v___x_403_, v___x_406_);
lean_dec_ref(v___x_406_);
lean_dec_ref(v___x_403_);
if (v___x_407_ == 0)
{
lean_object* v___y_408_; uint8_t v___y_409_; 
lean_inc(v_y_400_);
lean_inc(v_x_399_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v_x_399_, v_y_400_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___f_413_; lean_object* v___x_414_; 
v___x_410_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__1));
v___x_411_ = lean_unsigned_to_nat(1u);
v___x_412_ = lean_nat_add(v_i_387_, v___x_411_);
lean_inc(v___x_412_);
v___f_413_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_413_, 0, v_eqs_388_);
lean_closure_set(v___f_413_, 1, v_kinds_389_);
lean_closure_set(v___f_413_, 2, v_xs_384_);
lean_closure_set(v___f_413_, 3, v_ys_385_);
lean_closure_set(v___f_413_, 4, v_k_386_);
lean_closure_set(v___f_413_, 5, v___x_412_);
v___x_414_ = lean_name_append_index_after(v___x_410_, v___x_412_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v___x_414_, v___y_408_, v___f_413_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
}
else
{
uint8_t v_tag_417_; 
lean_dec_ref(v_kinds_389_);
lean_dec_ref(v_eqs_388_);
lean_dec_ref(v_k_386_);
lean_dec_ref(v_ys_385_);
lean_dec_ref(v_xs_384_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_417_};
return _res;
}
}
else
{
lean_object* v___y_418_; uint8_t v___y_419_; 
lean_inc(v_y_400_);
lean_inc(v_x_399_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_x_399_, v_y_400_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___f_423_; lean_object* v___x_424_; 
v___x_420_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___closed__1));
v___x_421_ = lean_unsigned_to_nat(1u);
v___x_422_ = lean_nat_add(v_i_387_, v___x_421_);
lean_inc(v___x_422_);
v___f_423_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__1___boxed), 12, 6);
lean_closure_set(v___f_423_, 0, v_eqs_388_);
lean_closure_set(v___f_423_, 1, v_kinds_389_);
lean_closure_set(v___f_423_, 2, v_xs_384_);
lean_closure_set(v___f_423_, 3, v_ys_385_);
lean_closure_set(v___f_423_, 4, v_k_386_);
lean_closure_set(v___f_423_, 5, v___x_422_);
v___x_424_ = lean_name_append_index_after(v___x_420_, v___x_422_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v___x_424_, v___y_418_, v___f_423_, v_a_390_, v_a_391_, v_a_392_, v_a_393_);
}
else
{
uint8_t v_tag_427_; 
lean_dec_ref(v_kinds_389_);
lean_dec_ref(v_eqs_388_);
lean_dec_ref(v_k_386_);
lean_dec_ref(v_ys_385_);
lean_dec_ref(v_xs_384_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_427_};
return _res;
}
}
}
else
{
lean_object* v_a_428_; uint8_t v_tag_429_; 
lean_dec_ref(v___x_403_);
lean_dec_ref(v_kinds_389_);
lean_dec_ref(v_eqs_388_);
lean_dec_ref(v_k_386_);
lean_dec_ref(v_ys_385_);
lean_dec_ref(v_xs_384_);
v_a_428_ = lean_ctor_get(v___x_404_, 0);
lean_inc(v_a_428_);
lean_dec_ref_known(v___x_404_, 1);
v_tag_429_ = 1;
struct lean_results_1 _res = {v_a_428_, v_tag_429_};
return _res;
}
}
else
{
lean_object* v_a_430_; uint8_t v_tag_431_; 
lean_dec_ref(v_kinds_389_);
lean_dec_ref(v_eqs_388_);
lean_dec_ref(v_k_386_);
lean_dec_ref(v_ys_385_);
lean_dec_ref(v_xs_384_);
v_a_430_ = lean_ctor_get(v___x_401_, 0);
lean_inc(v_a_430_);
lean_dec_ref_known(v___x_401_, 1);
v_tag_431_ = 1;
struct lean_results_1 _res = {v_a_430_, v_tag_431_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___lam__0(lean_object* v_eqs_432_, lean_object* v_kinds_433_, lean_object* v_xs_434_, lean_object* v_ys_435_, lean_object* v_k_436_, lean_object* v___x_437_, lean_object* v_h_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
lean_object* v___x_444_; uint8_t v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_444_ = lean_array_push(v_eqs_432_, v_h_438_);
v___x_445_ = 4;
v___x_446_ = lean_box(v___x_445_);
v___x_447_ = lean_array_push(v_kinds_433_, v___x_446_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(v_xs_434_, v_ys_435_, v_k_436_, v___x_437_, v___x_444_, v___x_447_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg___boxed(lean_object* v_xs_450_, lean_object* v_ys_451_, lean_object* v_k_452_, lean_object* v_i_453_, lean_object* v_eqs_454_, lean_object* v_kinds_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(v_xs_450_, v_ys_451_, v_k_452_, v_i_453_, v_eqs_454_, v_kinds_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_i_453_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop(lean_object* v_00_u03b1_462_, lean_object* v_xs_463_, lean_object* v_ys_464_, lean_object* v_k_465_, lean_object* v_i_466_, lean_object* v_eqs_467_, lean_object* v_kinds_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_){
_start:
{
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(v_xs_463_, v_ys_464_, v_k_465_, v_i_466_, v_eqs_467_, v_kinds_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___boxed(lean_object* v_00_u03b1_476_, lean_object* v_xs_477_, lean_object* v_ys_478_, lean_object* v_k_479_, lean_object* v_i_480_, lean_object* v_eqs_481_, lean_object* v_kinds_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_){
_start:
{
lean_object* v_res_488_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop(v_00_u03b1_476_, v_xs_477_, v_ys_478_, v_k_479_, v_i_480_, v_eqs_481_, v_kinds_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v_a_486_);
lean_dec_ref(v_a_485_);
lean_dec(v_a_484_);
lean_dec_ref(v_a_483_);
lean_dec(v_i_480_);
return v_res_488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0(lean_object* v_00_u03b1_489_, lean_object* v_name_490_, uint8_t v_bi_491_, lean_object* v_type_492_, lean_object* v_k_493_, uint8_t v_kind_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___redArg(v_name_490_, v_bi_491_, v_type_492_, v_k_493_, v_kind_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_502_, lean_object* v_name_503_, lean_object* v_bi_504_, lean_object* v_type_505_, lean_object* v_k_506_, lean_object* v_kind_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
uint8_t v_bi_boxed_513_; uint8_t v_kind_boxed_514_; lean_object* v_res_515_; 
v_bi_boxed_513_ = lean_unbox(v_bi_504_);
v_kind_boxed_514_ = lean_unbox(v_kind_507_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0(v_00_u03b1_502_, v_name_503_, v_bi_boxed_513_, v_type_505_, v_k_506_, v_kind_boxed_514_, v___y_508_, v___y_509_, v___y_510_, v___y_511_);
v_res_515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_515_, 0, _res.v0);
}
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
lean_dec(v___y_509_);
lean_dec_ref(v___y_508_);
return v_res_515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0(lean_object* v_00_u03b1_516_, lean_object* v_name_517_, lean_object* v_type_518_, lean_object* v_k_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v_name_517_, v_type_518_, v_k_519_, v___y_520_, v___y_521_, v___y_522_, v___y_523_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___boxed(lean_object* v_00_u03b1_527_, lean_object* v_name_528_, lean_object* v_type_529_, lean_object* v_k_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0(v_00_u03b1_527_, v_name_528_, v_type_529_, v_k_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg(lean_object* v_xs_539_, lean_object* v_ys_540_, lean_object* v_k_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0));
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop___redArg(v_xs_539_, v_ys_540_, v_k_541_, v___x_547_, v___x_548_, v___x_548_, v_a_542_, v_a_543_, v_a_544_, v_a_545_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___boxed(lean_object* v_xs_551_, lean_object* v_ys_552_, lean_object* v_k_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg(v_xs_551_, v_ys_552_, v_k_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v_a_557_);
lean_dec_ref(v_a_556_);
lean_dec(v_a_555_);
lean_dec_ref(v_a_554_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs(lean_object* v_00_u03b1_560_, lean_object* v_xs_561_, lean_object* v_ys_562_, lean_object* v_k_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_, lean_object* v_a_567_){
_start:
{
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg(v_xs_561_, v_ys_562_, v_k_563_, v_a_564_, v_a_565_, v_a_566_, v_a_567_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___boxed(lean_object* v_00_u03b1_571_, lean_object* v_xs_572_, lean_object* v_ys_573_, lean_object* v_k_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs(v_00_u03b1_571_, v_xs_572_, v_ys_573_, v_k_574_, v_a_575_, v_a_576_, v_a_577_, v_a_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v_a_578_);
lean_dec_ref(v_a_577_);
lean_dec(v_a_576_);
lean_dec_ref(v_a_575_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0(lean_object* v_k_581_, lean_object* v_b_582_, lean_object* v_c_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v___x_589_; 
lean_inc(v___y_587_);
lean_inc_ref(v___y_586_);
lean_inc(v___y_585_);
lean_inc_ref(v___y_584_);
v___x_589_ = lean_apply_7(v_k_581_, v_b_582_, v_c_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_589_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_589_);
lean_dec_ref(v___x_589_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0___boxed(lean_object* v_k_590_, lean_object* v_b_591_, lean_object* v_c_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_){
_start:
{
lean_object* v_res_598_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0(v_k_590_, v_b_591_, v_c_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_);
v_res_598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_598_, 0, _res.v0);
}
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
lean_dec(v___y_594_);
lean_dec_ref(v___y_593_);
return v_res_598_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(lean_object* v_type_599_, lean_object* v_maxFVars_x3f_600_, lean_object* v_k_601_, uint8_t v_cleanupAnnotations_602_, uint8_t v_whnfType_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v___f_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v___f_609_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_609_, 0, v_k_601_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_599_, v_maxFVars_x3f_600_, v___f_609_, v_cleanupAnnotations_602_, v_whnfType_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
uint8_t v_tag_612_; 
v_tag_612_ = 0;
struct lean_results_1 _res = {v___y_610_, v_tag_612_};
return _res;
}
else
{
uint8_t v_tag_613_; 
v_tag_613_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___boxed(lean_object* v_type_614_, lean_object* v_maxFVars_x3f_615_, lean_object* v_k_616_, lean_object* v_cleanupAnnotations_617_, lean_object* v_whnfType_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_624_; uint8_t v_whnfType_boxed_625_; lean_object* v_res_626_; 
v_cleanupAnnotations_boxed_624_ = lean_unbox(v_cleanupAnnotations_617_);
v_whnfType_boxed_625_ = lean_unbox(v_whnfType_618_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_type_614_, v_maxFVars_x3f_615_, v_k_616_, v_cleanupAnnotations_boxed_624_, v_whnfType_boxed_625_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0(lean_object* v_00_u03b1_627_, lean_object* v_type_628_, lean_object* v_maxFVars_x3f_629_, lean_object* v_k_630_, uint8_t v_cleanupAnnotations_631_, uint8_t v_whnfType_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_type_628_, v_maxFVars_x3f_629_, v_k_630_, v_cleanupAnnotations_631_, v_whnfType_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___boxed(lean_object* v_00_u03b1_640_, lean_object* v_type_641_, lean_object* v_maxFVars_x3f_642_, lean_object* v_k_643_, lean_object* v_cleanupAnnotations_644_, lean_object* v_whnfType_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_651_; uint8_t v_whnfType_boxed_652_; lean_object* v_res_653_; 
v_cleanupAnnotations_boxed_651_ = lean_unbox(v_cleanupAnnotations_644_);
v_whnfType_boxed_652_ = lean_unbox(v_whnfType_645_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0(v_00_u03b1_640_, v_type_641_, v_maxFVars_x3f_642_, v_k_643_, v_cleanupAnnotations_boxed_651_, v_whnfType_boxed_652_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2___boxed(lean_object* v___x_662_, lean_object* v___x_663_, lean_object* v___x_664_, lean_object* v___x_665_, lean_object* v___x_666_, lean_object* v_a_667_, lean_object* v_type_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
uint8_t v___x_1623__boxed_674_; lean_object* v_res_675_; 
v___x_1623__boxed_674_ = lean_unbox(v___x_664_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2(v___x_662_, v___x_663_, v___x_1623__boxed_674_, v___x_665_, v___x_666_, v_a_667_, v_type_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec_ref(v_a_667_);
return v_res_675_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof(lean_object* v_type_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_682_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__1));
v___x_683_ = lean_unsigned_to_nat(3u);
v___x_684_ = l_Lean_Expr_isAppOfArity(v_type_676_, v___x_682_, v___x_683_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_685_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__3));
v___x_686_ = lean_unsigned_to_nat(4u);
v___x_687_ = l_Lean_Expr_isAppOfArity(v_type_676_, v___x_685_, v___x_686_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___f_692_; uint8_t v___x_693_; 
v___x_688_ = l_Lean_instInhabitedExpr;
v___x_689_ = lean_unsigned_to_nat(1u);
v___x_690_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__4));
v___x_691_ = lean_box(v___x_687_);
v___f_692_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2___boxed), 12, 5);
lean_closure_set(v___f_692_, 0, v___x_688_);
lean_closure_set(v___f_692_, 1, v___x_689_);
lean_closure_set(v___f_692_, 2, v___x_691_);
lean_closure_set(v___f_692_, 3, v___x_683_);
lean_closure_set(v___f_692_, 4, v___x_690_);
v___x_693_ = 1;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_type_676_, v___x_690_, v___f_692_, v___x_693_, v___x_687_, v_a_677_, v_a_678_, v_a_679_, v_a_680_);
}
else
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = l_Lean_Expr_appFn_x21(v_type_676_);
lean_dec_ref(v_type_676_);
v___x_697_ = l_Lean_Expr_appFn_x21(v___x_696_);
lean_dec_ref(v___x_696_);
v___x_698_ = l_Lean_Expr_appArg_x21(v___x_697_);
lean_dec_ref(v___x_697_);
return l_Lean_Meta_mkHEqRefl(v___x_698_, v_a_677_, v_a_678_, v_a_679_, v_a_680_);
}
}
else
{
lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_701_ = l_Lean_Expr_appFn_x21(v_type_676_);
lean_dec_ref(v_type_676_);
v___x_702_ = l_Lean_Expr_appArg_x21(v___x_701_);
lean_dec_ref(v___x_701_);
return l_Lean_Meta_mkEqRefl(v___x_702_, v_a_677_, v_a_678_, v_a_679_, v_a_680_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0(lean_object* v_type_705_, lean_object* v_motive_706_, lean_object* v___x_707_, lean_object* v_b_708_, uint8_t v___x_709_, lean_object* v___x_710_, lean_object* v_a_711_, lean_object* v_eqPr_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
lean_object* v_type_718_; lean_object* v_motive_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
v_type_718_ = l_Lean_Expr_bindingBody_x21(v_type_705_);
v_motive_719_ = l_Lean_Expr_bindingBody_x21(v_motive_706_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof(v_type_718_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
lean_object* v_major_723_; lean_object* v___y_724_; lean_object* v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___x_742_; 
lean_inc_ref(v_eqPr_712_);
v___x_742_ = lean_infer_type(v_eqPr_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
if (lean_ptr_tag(v___x_742_) == 0)
{
lean_object* v_a_743_; lean_object* v___x_744_; 
v_a_743_ = lean_ctor_get(v___x_742_, 0);
lean_inc(v_a_743_);
lean_dec_ref_known(v___x_742_, 1);
v___x_744_ = lean_whnf(v_a_743_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
if (lean_ptr_tag(v___x_744_) == 0)
{
lean_object* v_a_745_; uint8_t v___x_746_; 
v_a_745_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_745_);
lean_dec_ref_known(v___x_744_, 1);
v___x_746_ = l_Lean_Expr_isHEq(v_a_745_);
lean_dec(v_a_745_);
if (v___x_746_ == 0)
{
lean_inc_ref(v_eqPr_712_);
v_major_723_ = v_eqPr_712_;
v___y_724_ = v___y_713_;
v___y_725_ = v___y_714_;
v___y_726_ = v___y_715_;
v___y_727_ = v___y_716_;
goto v___jp_722_;
}
else
{
lean_object* v___y_747_; uint8_t v___y_748_; 
lean_inc_ref(v_eqPr_712_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v_eqPr_712_, v___x_746_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
v_major_723_ = v___y_747_;
v___y_724_ = v___y_713_;
v___y_725_ = v___y_714_;
v___y_726_ = v___y_715_;
v___y_727_ = v___y_716_;
goto v___jp_722_;
}
else
{
lean_dec(v___y_720_);
lean_dec_ref(v_motive_719_);
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res = {v___y_747_, v___y_748_};
return _res;
}
}
}
else
{
lean_dec(v___y_720_);
lean_dec_ref(v_motive_719_);
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_744_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_744_);
lean_dec_ref(v___x_744_);
return _res;
}
}
else
{
lean_dec(v___y_720_);
lean_dec_ref(v_motive_719_);
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_742_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_742_);
lean_dec_ref(v___x_742_);
return _res;
}
v___jp_722_:
{
lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; uint8_t v___x_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
v___x_728_ = lean_mk_empty_array_with_capacity(v___x_707_);
lean_inc_ref(v_b_708_);
v___x_729_ = lean_array_push(v___x_728_, v_b_708_);
v___x_730_ = 1;
v___x_731_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_729_, v_motive_719_, v___x_709_, v___x_730_, v___x_709_, v___x_730_, v___x_731_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
lean_dec_ref(v___x_729_);
if (v___y_733_ == 0)
{
lean_object* v___y_734_; uint8_t v___y_735_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___y_732_, v___y_720_, v_major_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___y_740_; uint8_t v___y_741_; 
v___x_736_ = lean_mk_empty_array_with_capacity(v___x_710_);
v___x_737_ = lean_array_push(v___x_736_, v_a_711_);
v___x_738_ = lean_array_push(v___x_737_, v_b_708_);
v___x_739_ = lean_array_push(v___x_738_, v_eqPr_712_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_739_, v___y_734_, v___x_709_, v___x_730_, v___x_709_, v___x_730_, v___x_731_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v___y_740_ = _res.v0;
v___y_741_ = _res.v1;
}
lean_dec_ref(v___x_739_);
struct lean_results_1 _res = {v___y_740_, v___y_741_};
return _res;
}
else
{
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res = {v___y_734_, v___y_735_};
return _res;
}
}
else
{
lean_dec_ref(v_major_723_);
lean_dec(v___y_720_);
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res = {v___y_732_, v___y_733_};
return _res;
}
}
}
else
{
lean_dec_ref(v_motive_719_);
lean_dec_ref(v_eqPr_712_);
lean_dec_ref(v_a_711_);
lean_dec_ref(v_b_708_);
struct lean_results_1 _res = {v___y_720_, v___y_721_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0___boxed(lean_object* v_type_749_, lean_object* v_motive_750_, lean_object* v___x_751_, lean_object* v_b_752_, lean_object* v___x_753_, lean_object* v___x_754_, lean_object* v_a_755_, lean_object* v_eqPr_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
uint8_t v___x_1684__boxed_762_; lean_object* v_res_763_; 
v___x_1684__boxed_762_ = lean_unbox(v___x_753_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0(v_type_749_, v_motive_750_, v___x_751_, v_b_752_, v___x_1684__boxed_762_, v___x_754_, v_a_755_, v_eqPr_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
v_res_763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_763_, 0, _res.v0);
}
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
lean_dec(v___x_754_);
lean_dec(v___x_751_);
lean_dec_ref(v_motive_750_);
lean_dec_ref(v_type_749_);
return v_res_763_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1(lean_object* v___x_764_, lean_object* v___x_765_, lean_object* v_type_766_, lean_object* v_a_767_, lean_object* v___x_768_, uint8_t v___x_769_, lean_object* v___x_770_, lean_object* v_b_771_, lean_object* v_motive_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_b_778_; lean_object* v___x_779_; lean_object* v_type_780_; lean_object* v___x_781_; lean_object* v___f_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_b_778_ = lean_array_get_borrowed(v___x_764_, v_b_771_, v___x_765_);
v___x_779_ = l_Lean_Expr_bindingBody_x21(v_type_766_);
v_type_780_ = lean_expr_instantiate1(v___x_779_, v_a_767_);
lean_dec_ref(v___x_779_);
v___x_781_ = lean_box(v___x_769_);
lean_inc(v_b_778_);
lean_inc_ref(v_motive_772_);
v___f_782_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__0___boxed), 13, 7);
lean_closure_set(v___f_782_, 0, v_type_780_);
lean_closure_set(v___f_782_, 1, v_motive_772_);
lean_closure_set(v___f_782_, 2, v___x_768_);
lean_closure_set(v___f_782_, 3, v_b_778_);
lean_closure_set(v___f_782_, 4, v___x_781_);
lean_closure_set(v___f_782_, 5, v___x_770_);
lean_closure_set(v___f_782_, 6, v_a_767_);
v___x_783_ = l_Lean_Expr_bindingName_x21(v_motive_772_);
v___x_784_ = l_Lean_Expr_bindingDomain_x21(v_motive_772_);
lean_dec_ref(v_motive_772_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v___x_783_, v___x_784_, v___f_782_, v___y_773_, v___y_774_, v___y_775_, v___y_776_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1___boxed(lean_object* v___x_787_, lean_object* v___x_788_, lean_object* v_type_789_, lean_object* v_a_790_, lean_object* v___x_791_, lean_object* v___x_792_, lean_object* v___x_793_, lean_object* v_b_794_, lean_object* v_motive_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
uint8_t v___x_1639__boxed_801_; lean_object* v_res_802_; 
v___x_1639__boxed_801_ = lean_unbox(v___x_792_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1(v___x_787_, v___x_788_, v_type_789_, v_a_790_, v___x_791_, v___x_1639__boxed_801_, v___x_793_, v_b_794_, v_motive_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
lean_dec(v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec_ref(v_b_794_);
lean_dec_ref(v_type_789_);
lean_dec(v___x_788_);
lean_dec_ref(v___x_787_);
return v_res_802_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__2(lean_object* v___x_803_, lean_object* v___x_804_, uint8_t v___x_805_, lean_object* v___x_806_, lean_object* v___x_807_, lean_object* v_a_808_, lean_object* v_type_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_){
_start:
{
lean_object* v___x_815_; lean_object* v_a_816_; lean_object* v___x_817_; lean_object* v___f_818_; uint8_t v___x_819_; 
v___x_815_ = lean_unsigned_to_nat(0u);
v_a_816_ = lean_array_get(v___x_803_, v_a_808_, v___x_815_);
v___x_817_ = lean_box(v___x_805_);
lean_inc_ref(v_type_809_);
v___f_818_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___lam__1___boxed), 14, 7);
lean_closure_set(v___f_818_, 0, v___x_803_);
lean_closure_set(v___f_818_, 1, v___x_815_);
lean_closure_set(v___f_818_, 2, v_type_809_);
lean_closure_set(v___f_818_, 3, v_a_816_);
lean_closure_set(v___f_818_, 4, v___x_804_);
lean_closure_set(v___f_818_, 5, v___x_817_);
lean_closure_set(v___f_818_, 6, v___x_806_);
v___x_819_ = 1;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_type_809_, v___x_807_, v___f_818_, v___x_819_, v___x_805_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___boxed(lean_object* v_type_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_){
_start:
{
lean_object* v_res_828_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof(v_type_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v_a_826_);
lean_dec_ref(v_a_825_);
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
return v_res_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg(lean_object* v_lctx_829_, lean_object* v_localInsts_830_, lean_object* v_x_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___y_837_; uint8_t v___y_838_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_829_, v_localInsts_830_, v_x_831_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v___y_837_ = _res.v0;
v___y_838_ = _res.v1;
}
if (v___y_838_ == 0)
{
uint8_t v_tag_839_; 
v_tag_839_ = 0;
struct lean_results_1 _res = {v___y_837_, v_tag_839_};
return _res;
}
else
{
uint8_t v_tag_840_; 
v_tag_840_ = 1;
struct lean_results_1 _res = {v___y_837_, v_tag_840_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg___boxed(lean_object* v_lctx_841_, lean_object* v_localInsts_842_, lean_object* v_x_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_){
_start:
{
lean_object* v_res_849_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg(v_lctx_841_, v_localInsts_842_, v_x_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_);
v_res_849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_849_, 0, _res.v0);
}
lean_dec(v___y_847_);
lean_dec_ref(v___y_846_);
lean_dec(v___y_845_);
lean_dec_ref(v___y_844_);
return v_res_849_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2(lean_object* v_00_u03b1_850_, lean_object* v_lctx_851_, lean_object* v_localInsts_852_, lean_object* v_x_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg(v_lctx_851_, v_localInsts_852_, v_x_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___boxed(lean_object* v_00_u03b1_861_, lean_object* v_lctx_862_, lean_object* v_localInsts_863_, lean_object* v_x_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2(v_00_u03b1_861_, v_lctx_862_, v_localInsts_863_, v_x_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg(lean_object* v_as_871_, size_t v_sz_872_, size_t v_i_873_, lean_object* v_b_874_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = lean_usize_dec_lt(v_i_873_, v_sz_872_);
if (v___x_876_ == 0)
{
uint8_t v_tag_877_; 
v_tag_877_ = 0;
struct lean_results_1 _res = {v_b_874_, v_tag_877_};
return _res;
}
else
{
lean_object* v_snd_878_; lean_object* v_snd_879_; lean_object* v_fst_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_951_; 
v_snd_878_ = lean_ctor_get(v_b_874_, 1);
lean_inc(v_snd_878_);
v_snd_879_ = lean_ctor_get(v_snd_878_, 1);
lean_inc(v_snd_879_);
v_fst_880_ = lean_ctor_get(v_b_874_, 0);
v_isSharedCheck_951_ = !lean_is_exclusive(v_b_874_);
if (v_isSharedCheck_951_ == 0)
{
lean_object* v_unused_952_; 
v_unused_952_ = lean_ctor_get(v_b_874_, 1);
lean_dec(v_unused_952_);
v___x_882_ = v_b_874_;
v_isShared_883_ = v_isSharedCheck_951_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_fst_880_);
lean_dec(v_b_874_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_951_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v_fst_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_949_; 
v_fst_884_ = lean_ctor_get(v_snd_878_, 0);
v_isSharedCheck_949_ = !lean_is_exclusive(v_snd_878_);
if (v_isSharedCheck_949_ == 0)
{
lean_object* v_unused_950_; 
v_unused_950_ = lean_ctor_get(v_snd_878_, 1);
lean_dec(v_unused_950_);
v___x_886_ = v_snd_878_;
v_isShared_887_ = v_isSharedCheck_949_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_fst_884_);
lean_dec(v_snd_878_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_949_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v_array_888_; lean_object* v_start_889_; lean_object* v_stop_890_; uint8_t v___x_891_; 
v_array_888_ = lean_ctor_get(v_snd_879_, 0);
v_start_889_ = lean_ctor_get(v_snd_879_, 1);
v_stop_890_ = lean_ctor_get(v_snd_879_, 2);
v___x_891_ = lean_nat_dec_lt(v_start_889_, v_stop_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_893_; 
if (v_isShared_887_ == 0)
{
v___x_893_ = v___x_886_;
goto v_reusejp_892_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v_fst_884_);
lean_ctor_set(v_reuseFailAlloc_898_, 1, v_snd_879_);
v___x_893_ = v_reuseFailAlloc_898_;
goto v_reusejp_892_;
}
v_reusejp_892_:
{
lean_object* v___x_895_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v___x_893_);
v___x_895_ = v___x_882_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_fst_880_);
lean_ctor_set(v_reuseFailAlloc_897_, 1, v___x_893_);
v___x_895_ = v_reuseFailAlloc_897_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
uint8_t v_tag_896_; 
v_tag_896_ = 0;
struct lean_results_1 _res = {v___x_895_, v_tag_896_};
return _res;
}
}
}
else
{
lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_945_; 
lean_inc(v_stop_890_);
lean_inc(v_start_889_);
lean_inc_ref(v_array_888_);
v_isSharedCheck_945_ = !lean_is_exclusive(v_snd_879_);
if (v_isSharedCheck_945_ == 0)
{
lean_object* v_unused_946_; lean_object* v_unused_947_; lean_object* v_unused_948_; 
v_unused_946_ = lean_ctor_get(v_snd_879_, 2);
lean_dec(v_unused_946_);
v_unused_947_ = lean_ctor_get(v_snd_879_, 1);
lean_dec(v_unused_947_);
v_unused_948_ = lean_ctor_get(v_snd_879_, 0);
lean_dec(v_unused_948_);
v___x_900_ = v_snd_879_;
v_isShared_901_ = v_isSharedCheck_945_;
goto v_resetjp_899_;
}
else
{
lean_dec(v_snd_879_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_945_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v_array_902_; lean_object* v_start_903_; lean_object* v_stop_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
v_array_902_ = lean_ctor_get(v_fst_884_, 0);
v_start_903_ = lean_ctor_get(v_fst_884_, 1);
v_stop_904_ = lean_ctor_get(v_fst_884_, 2);
v___x_905_ = lean_array_fget(v_array_888_, v_start_889_);
v___x_906_ = lean_unsigned_to_nat(1u);
v___x_907_ = lean_nat_add(v_start_889_, v___x_906_);
lean_dec(v_start_889_);
if (v_isShared_901_ == 0)
{
lean_ctor_set(v___x_900_, 1, v___x_907_);
v___x_909_ = v___x_900_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_944_; 
v_reuseFailAlloc_944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_944_, 0, v_array_888_);
lean_ctor_set(v_reuseFailAlloc_944_, 1, v___x_907_);
lean_ctor_set(v_reuseFailAlloc_944_, 2, v_stop_890_);
v___x_909_ = v_reuseFailAlloc_944_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
uint8_t v___x_910_; 
v___x_910_ = lean_nat_dec_lt(v_start_903_, v_stop_904_);
if (v___x_910_ == 0)
{
lean_object* v___x_912_; 
lean_dec(v___x_905_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 1, v___x_909_);
v___x_912_ = v___x_886_;
goto v_reusejp_911_;
}
else
{
lean_object* v_reuseFailAlloc_917_; 
v_reuseFailAlloc_917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_917_, 0, v_fst_884_);
lean_ctor_set(v_reuseFailAlloc_917_, 1, v___x_909_);
v___x_912_ = v_reuseFailAlloc_917_;
goto v_reusejp_911_;
}
v_reusejp_911_:
{
lean_object* v___x_914_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v___x_912_);
v___x_914_ = v___x_882_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_fst_880_);
lean_ctor_set(v_reuseFailAlloc_916_, 1, v___x_912_);
v___x_914_ = v_reuseFailAlloc_916_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
uint8_t v_tag_915_; 
v_tag_915_ = 0;
struct lean_results_1 _res = {v___x_914_, v_tag_915_};
return _res;
}
}
}
else
{
lean_object* v___x_919_; uint8_t v_isShared_920_; uint8_t v_isSharedCheck_940_; 
lean_inc(v_stop_904_);
lean_inc(v_start_903_);
lean_inc_ref(v_array_902_);
v_isSharedCheck_940_ = !lean_is_exclusive(v_fst_884_);
if (v_isSharedCheck_940_ == 0)
{
lean_object* v_unused_941_; lean_object* v_unused_942_; lean_object* v_unused_943_; 
v_unused_941_ = lean_ctor_get(v_fst_884_, 2);
lean_dec(v_unused_941_);
v_unused_942_ = lean_ctor_get(v_fst_884_, 1);
lean_dec(v_unused_942_);
v_unused_943_ = lean_ctor_get(v_fst_884_, 0);
lean_dec(v_unused_943_);
v___x_919_ = v_fst_884_;
v_isShared_920_ = v_isSharedCheck_940_;
goto v_resetjp_918_;
}
else
{
lean_dec(v_fst_884_);
v___x_919_ = lean_box(0);
v_isShared_920_ = v_isSharedCheck_940_;
goto v_resetjp_918_;
}
v_resetjp_918_:
{
lean_object* v_a_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_925_; 
v_a_921_ = lean_array_uget_borrowed(v_as_871_, v_i_873_);
v___x_922_ = lean_array_fget(v_array_902_, v_start_903_);
v___x_923_ = lean_nat_add(v_start_903_, v___x_906_);
lean_dec(v_start_903_);
if (v_isShared_920_ == 0)
{
lean_ctor_set(v___x_919_, 1, v___x_923_);
v___x_925_ = v___x_919_;
goto v_reusejp_924_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_array_902_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v___x_923_);
lean_ctor_set(v_reuseFailAlloc_939_, 2, v_stop_904_);
v___x_925_ = v_reuseFailAlloc_939_;
goto v_reusejp_924_;
}
v_reusejp_924_:
{
lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
lean_inc(v_a_921_);
v___x_926_ = lean_array_push(v_fst_880_, v_a_921_);
v___x_927_ = lean_array_push(v___x_926_, v___x_922_);
v___x_928_ = lean_array_push(v___x_927_, v___x_905_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 1, v___x_909_);
lean_ctor_set(v___x_886_, 0, v___x_925_);
v___x_930_ = v___x_886_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v___x_909_);
v___x_930_ = v_reuseFailAlloc_938_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_932_; 
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v___x_930_);
lean_ctor_set(v___x_882_, 0, v___x_928_);
v___x_932_ = v___x_882_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v___x_930_);
v___x_932_ = v_reuseFailAlloc_937_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
size_t v___x_933_; size_t v___x_934_; 
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_add(v_i_873_, v___x_933_);
v_i_873_ = v___x_934_;
v_b_874_ = v___x_932_;
goto _start;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg___boxed(lean_object* v_as_953_, lean_object* v_sz_954_, lean_object* v_i_955_, lean_object* v_b_956_, lean_object* v___y_957_){
_start:
{
size_t v_sz_boxed_958_; size_t v_i_boxed_959_; lean_object* v_res_960_; 
v_sz_boxed_958_ = lean_unbox_usize(v_sz_954_);
lean_dec(v_sz_954_);
v_i_boxed_959_ = lean_unbox_usize(v_i_955_);
lean_dec(v_i_955_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg(v_as_953_, v_sz_boxed_958_, v_i_boxed_959_, v_b_956_);
v_res_960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_960_, 0, _res.v0);
}
lean_dec_ref(v_as_953_);
return v_res_960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__0(lean_object* v_ys_961_, lean_object* v_xs_962_, lean_object* v_f_963_, uint8_t v___x_964_, uint8_t v___x_965_, lean_object* v_eqs_966_, lean_object* v_argKinds_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; size_t v_sz_981_; size_t v___x_982_; lean_object* v___y_983_; uint8_t v___y_984_; 
v___x_973_ = lean_unsigned_to_nat(0u);
v___x_974_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0));
v___x_975_ = lean_array_get_size(v_ys_961_);
lean_inc_ref(v_ys_961_);
v___x_976_ = l_Array_toSubarray___redArg(v_ys_961_, v___x_973_, v___x_975_);
v___x_977_ = lean_array_get_size(v_eqs_966_);
v___x_978_ = l_Array_toSubarray___redArg(v_eqs_966_, v___x_973_, v___x_977_);
v___x_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_976_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
v___x_980_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_974_);
lean_ctor_set(v___x_980_, 1, v___x_979_);
v_sz_981_ = lean_array_size(v_xs_962_);
v___x_982_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg(v_xs_962_, v_sz_981_, v___x_982_, v___x_980_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
lean_object* v_fst_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___y_988_; uint8_t v___y_989_; 
v_fst_985_ = lean_ctor_get(v___y_983_, 0);
lean_inc(v_fst_985_);
lean_dec(v___y_983_);
lean_inc_ref(v_f_963_);
v___x_986_ = l_Lean_mkAppN(v_f_963_, v_xs_962_);
v___x_987_ = l_Lean_mkAppN(v_f_963_, v_ys_961_);
lean_dec_ref(v_ys_961_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v___x_986_, v___x_987_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
if (v___y_989_ == 0)
{
uint8_t v___x_990_; lean_object* v___y_991_; uint8_t v___y_992_; 
v___x_990_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fst_985_, v___y_988_, v___x_964_, v___x_965_, v___x_965_, v___x_990_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v___y_991_ = _res.v0;
v___y_992_ = _res.v1;
}
lean_dec(v_fst_985_);
if (v___y_992_ == 0)
{
lean_object* v___y_993_; uint8_t v___y_994_; 
lean_inc(v___y_991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof(v___y_991_, v___y_968_, v___y_969_, v___y_970_, v___y_971_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
if (v___y_994_ == 0)
{
lean_object* v___x_995_; uint8_t v_tag_996_; 
v___x_995_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_995_, 0, v___y_991_);
lean_ctor_set(v___x_995_, 1, v___y_993_);
lean_ctor_set(v___x_995_, 2, v_argKinds_967_);
v_tag_996_ = 0;
struct lean_results_1 _res = {v___x_995_, v_tag_996_};
return _res;
}
else
{
uint8_t v_tag_997_; 
lean_dec(v___y_991_);
lean_dec_ref(v_argKinds_967_);
v_tag_997_ = 1;
struct lean_results_1 _res = {v___y_993_, v_tag_997_};
return _res;
}
}
else
{
uint8_t v_tag_998_; 
lean_dec_ref(v_argKinds_967_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_991_, v_tag_998_};
return _res;
}
}
else
{
uint8_t v_tag_999_; 
lean_dec(v_fst_985_);
lean_dec_ref(v_argKinds_967_);
v_tag_999_ = 1;
struct lean_results_1 _res = {v___y_988_, v_tag_999_};
return _res;
}
}
else
{
uint8_t v_tag_1000_; 
lean_dec_ref(v_argKinds_967_);
lean_dec_ref(v_f_963_);
lean_dec_ref(v_ys_961_);
v_tag_1000_ = 1;
struct lean_results_1 _res = {v___y_983_, v_tag_1000_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__0___boxed(lean_object* v_ys_1001_, lean_object* v_xs_1002_, lean_object* v_f_1003_, lean_object* v___x_1004_, lean_object* v___x_1005_, lean_object* v_eqs_1006_, lean_object* v_argKinds_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
uint8_t v___x_3796__boxed_1013_; uint8_t v___x_3797__boxed_1014_; lean_object* v_res_1015_; 
v___x_3796__boxed_1013_ = lean_unbox(v___x_1004_);
v___x_3797__boxed_1014_ = lean_unbox(v___x_1005_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity___lam__0(v_ys_1001_, v_xs_1002_, v_f_1003_, v___x_3796__boxed_1013_, v___x_3797__boxed_1014_, v_eqs_1006_, v_argKinds_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_);
v_res_1015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1015_, 0, _res.v0);
}
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v_xs_1002_);
return v_res_1015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0(lean_object* v_msgData_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
lean_object* v___x_1022_; lean_object* v_env_1023_; uint8_t v___x_1024_; lean_object* v_env_1025_; lean_object* v___x_1026_; lean_object* v_toCold_1027_; lean_object* v_mctx_1028_; lean_object* v_lctx_1029_; lean_object* v_options_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v_tag_1033_; 
v___x_1022_ = lean_st_ref_get(v___y_1020_);
v_env_1023_ = lean_ctor_get(v___x_1022_, 0);
lean_inc_ref(v_env_1023_);
lean_dec(v___x_1022_);
v___x_1024_ = 0;
v_env_1025_ = l_Lean_Environment_setRecordingDeps(v_env_1023_, v___x_1024_);
v___x_1026_ = lean_st_ref_get(v___y_1018_);
v_toCold_1027_ = lean_ctor_get(v___y_1019_, 0);
v_mctx_1028_ = lean_ctor_get(v___x_1026_, 0);
lean_inc_ref(v_mctx_1028_);
lean_dec(v___x_1026_);
v_lctx_1029_ = lean_ctor_get(v___y_1017_, 2);
v_options_1030_ = lean_ctor_get(v_toCold_1027_, 2);
lean_inc_ref(v_options_1030_);
lean_inc_ref(v_lctx_1029_);
v___x_1031_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1031_, 0, v_env_1025_);
lean_ctor_set(v___x_1031_, 1, v_mctx_1028_);
lean_ctor_set(v___x_1031_, 2, v_lctx_1029_);
lean_ctor_set(v___x_1031_, 3, v_options_1030_);
v___x_1032_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1031_);
lean_ctor_set(v___x_1032_, 1, v_msgData_1016_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___x_1032_, v_tag_1033_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0___boxed(lean_object* v_msgData_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0(v_msgData_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(lean_object* v_msg_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_){
_start:
{
lean_object* v_ref_1047_; lean_object* v___y_1048_; uint8_t v___y_1049_; lean_object* v___x_1050_; uint8_t v_tag_1051_; 
v_ref_1047_ = lean_ctor_get(v___y_1044_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0(v_msg_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
lean_inc(v_ref_1047_);
v___x_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1050_, 0, v_ref_1047_);
lean_ctor_set(v___x_1050_, 1, v___y_1048_);
v_tag_1051_ = 1;
struct lean_results_1 _res = {v___x_1050_, v_tag_1051_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg___boxed(lean_object* v_msg_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(v_msg_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
return v_res_1058_;
}
}
static lean_object* _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1060_ = ((lean_object*)(l_Lean_Meta_mkHCongrWithArity___lam__1___closed__0));
v___x_1061_ = l_Lean_stringToMessageData(v___x_1060_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1063_ = ((lean_object*)(l_Lean_Meta_mkHCongrWithArity___lam__1___closed__2));
v___x_1064_ = l_Lean_stringToMessageData(v___x_1063_);
return v___x_1064_;
}
}
static lean_object* _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5(void){
_start:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = ((lean_object*)(l_Lean_Meta_mkHCongrWithArity___lam__1___closed__4));
v___x_1067_ = l_Lean_stringToMessageData(v___x_1066_);
return v___x_1067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__1(lean_object* v_xs_1068_, lean_object* v_numArgs_1069_, lean_object* v_f_1070_, lean_object* v_ys_1071_, lean_object* v_x_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1078_ = lean_array_get_size(v_xs_1068_);
v___x_1079_ = lean_nat_dec_eq(v___x_1078_, v_numArgs_1069_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
lean_dec_ref(v_ys_1071_);
lean_dec_ref(v_xs_1068_);
v___x_1080_ = lean_obj_once(&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1, &l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1_once, _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__1);
v___x_1081_ = l_Nat_reprFast(v_numArgs_1069_);
v___x_1082_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1082_, 0, v___x_1081_);
v___x_1083_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
v___x_1084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1084_, 0, v___x_1080_);
lean_ctor_set(v___x_1084_, 1, v___x_1083_);
v___x_1085_ = lean_obj_once(&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3, &l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3_once, _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__3);
v___x_1086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1084_);
lean_ctor_set(v___x_1086_, 1, v___x_1085_);
v___x_1087_ = l_Nat_reprFast(v___x_1078_);
v___x_1088_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
v___x_1089_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
v___x_1090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1086_);
lean_ctor_set(v___x_1090_, 1, v___x_1089_);
v___x_1091_ = lean_obj_once(&l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5, &l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5_once, _init_l_Lean_Meta_mkHCongrWithArity___lam__1___closed__5);
v___x_1092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1090_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v___x_1093_ = l_Lean_indentExpr(v_f_1070_);
v___x_1094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
return l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(v___x_1094_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
}
else
{
lean_object* v_lctx_1097_; lean_object* v_localInstances_1098_; uint8_t v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___f_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v_lctx_1097_ = lean_ctor_get(v___y_1073_, 2);
v_localInstances_1098_ = lean_ctor_get(v___y_1073_, 3);
v___x_1099_ = 0;
v___x_1100_ = lean_box(v___x_1099_);
v___x_1101_ = lean_box(v___x_1079_);
lean_inc_ref(v_xs_1068_);
lean_inc_ref(v_ys_1071_);
v___f_1102_ = lean_alloc_closure((void*)(l_Lean_Meta_mkHCongrWithArity___lam__0___boxed), 12, 5);
lean_closure_set(v___f_1102_, 0, v_ys_1071_);
lean_closure_set(v___f_1102_, 1, v_xs_1068_);
lean_closure_set(v___f_1102_, 2, v_f_1070_);
lean_closure_set(v___f_1102_, 3, v___x_1100_);
lean_closure_set(v___f_1102_, 4, v___x_1101_);
lean_inc_ref(v_lctx_1097_);
v___x_1103_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_addPrimeToFVarUserNames(v_ys_1071_, v_lctx_1097_);
v___x_1104_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD(v_ys_1071_, v___x_1103_);
v___x_1105_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_setBinderInfosD(v_xs_1068_, v___x_1104_);
v___x_1106_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___boxed), 9, 4);
lean_closure_set(v___x_1106_, 0, lean_box(0));
lean_closure_set(v___x_1106_, 1, v_xs_1068_);
lean_closure_set(v___x_1106_, 2, v_ys_1071_);
lean_closure_set(v___x_1106_, 3, v___f_1102_);
lean_inc_ref(v_localInstances_1098_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_mkHCongrWithArity_spec__2___redArg(v___x_1105_, v_localInstances_1098_, v___x_1106_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__1___boxed(lean_object* v_xs_1109_, lean_object* v_numArgs_1110_, lean_object* v_f_1111_, lean_object* v_ys_1112_, lean_object* v_x_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity___lam__1(v_xs_1109_, v_numArgs_1110_, v_f_1111_, v_ys_1112_, v_x_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec_ref(v_x_1113_);
lean_dec(v_numArgs_1110_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity___lam__2(lean_object* v_numArgs_1120_, lean_object* v_f_1121_, lean_object* v_a_1122_, lean_object* v___x_1123_, lean_object* v_xs_1124_, lean_object* v_x_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___f_1131_; uint8_t v___x_1132_; uint8_t v___x_1133_; 
v___f_1131_ = lean_alloc_closure((void*)(l_Lean_Meta_mkHCongrWithArity___lam__1___boxed), 10, 3);
lean_closure_set(v___f_1131_, 0, v_xs_1124_);
lean_closure_set(v___f_1131_, 1, v_numArgs_1120_);
lean_closure_set(v___f_1131_, 2, v_f_1121_);
v___x_1132_ = 1;
v___x_1133_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_a_1122_, v___x_1123_, v___f_1131_, v___x_1132_, v___x_1133_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___lam__2___boxed(lean_object* v_numArgs_1136_, lean_object* v_f_1137_, lean_object* v_a_1138_, lean_object* v___x_1139_, lean_object* v_xs_1140_, lean_object* v_x_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity___lam__2(v_numArgs_1136_, v_f_1137_, v_a_1138_, v___x_1139_, v_xs_1140_, v_x_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_);
v_res_1147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1147_, 0, _res.v0);
}
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec_ref(v_x_1141_);
return v_res_1147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArity(lean_object* v_f_1148_, lean_object* v_numArgs_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v___x_1155_; 
lean_inc_ref(v_f_1148_);
v___x_1155_ = lean_infer_type(v_f_1148_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
if (lean_ptr_tag(v___x_1155_) == 0)
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1168_; 
v_a_1156_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1168_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1158_ = v___x_1155_;
v_isShared_1159_ = v_isSharedCheck_1168_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1155_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1168_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
lean_inc(v_numArgs_1149_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set_tag(v___x_1158_, 1);
lean_ctor_set(v___x_1158_, 0, v_numArgs_1149_);
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_numArgs_1149_);
v___x_1161_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___f_1162_; uint8_t v___x_1163_; uint8_t v___x_1164_; 
lean_inc_ref(v___x_1161_);
lean_inc(v_a_1156_);
v___f_1162_ = lean_alloc_closure((void*)(l_Lean_Meta_mkHCongrWithArity___lam__2___boxed), 11, 4);
lean_closure_set(v___f_1162_, 0, v_numArgs_1149_);
lean_closure_set(v___f_1162_, 1, v_f_1148_);
lean_closure_set(v___f_1162_, 2, v_a_1156_);
lean_closure_set(v___f_1162_, 3, v___x_1161_);
v___x_1163_ = 1;
v___x_1164_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_a_1156_, v___x_1161_, v___f_1162_, v___x_1163_, v___x_1164_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
}
}
}
else
{
lean_object* v_a_1169_; uint8_t v_tag_1170_; 
lean_dec(v_numArgs_1149_);
lean_dec_ref(v_f_1148_);
v_a_1169_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_a_1169_);
lean_dec_ref_known(v___x_1155_, 1);
v_tag_1170_ = 1;
struct lean_results_1 _res = {v_a_1169_, v_tag_1170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArity___boxed(lean_object* v_f_1171_, lean_object* v_numArgs_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v_res_1178_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity(v_f_1171_, v_numArgs_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_);
v_res_1178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1178_, 0, _res.v0);
}
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
return v_res_1178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0(lean_object* v_00_u03b1_1179_, lean_object* v_msg_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(v_msg_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___boxed(lean_object* v_00_u03b1_1188_, lean_object* v_msg_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_){
_start:
{
lean_object* v_res_1195_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0(v_00_u03b1_1188_, v_msg_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v_res_1195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1195_, 0, _res.v0);
}
lean_dec(v___y_1193_);
lean_dec_ref(v___y_1192_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
return v_res_1195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1(lean_object* v_as_1196_, size_t v_sz_1197_, size_t v_i_1198_, lean_object* v_b_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___redArg(v_as_1196_, v_sz_1197_, v_i_1198_, v_b_1199_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1___boxed(lean_object* v_as_1207_, lean_object* v_sz_1208_, lean_object* v_i_1209_, lean_object* v_b_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_){
_start:
{
size_t v_sz_boxed_1216_; size_t v_i_boxed_1217_; lean_object* v_res_1218_; 
v_sz_boxed_1216_ = lean_unbox_usize(v_sz_1208_);
lean_dec(v_sz_1208_);
v_i_boxed_1217_ = lean_unbox_usize(v_i_1209_);
lean_dec(v_i_1209_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkHCongrWithArity_spec__1(v_as_1207_, v_sz_boxed_1216_, v_i_boxed_1217_, v_b_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_);
v_res_1218_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1218_, 0, _res.v0);
}
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec_ref(v_as_1207_);
return v_res_1218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongr(lean_object* v_f_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_){
_start:
{
lean_object* v___x_1225_; lean_object* v___y_1226_; uint8_t v___y_1227_; 
v___x_1225_ = lean_box(0);
lean_inc_ref(v_f_1219_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_1219_, v___x_1225_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
lean_object* v___x_1228_; 
v___x_1228_ = l_Lean_Meta_FunInfo_getArity(v___y_1226_);
lean_dec(v___y_1226_);
return l_Lean_Meta_mkHCongrWithArity(v_f_1219_, v___x_1228_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_);
}
else
{
uint8_t v_tag_1231_; 
lean_dec_ref(v_f_1219_);
v_tag_1231_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1231_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongr___boxed(lean_object* v_f_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v_res_1238_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongr(v_f_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
v_res_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1238_, 0, _res.v0);
}
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
lean_dec(v_a_1234_);
lean_dec_ref(v_a_1233_);
return v_res_1238_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0(lean_object* v_a_1239_, lean_object* v_as_1240_, size_t v_i_1241_, size_t v_stop_1242_){
_start:
{
uint8_t v___x_1243_; 
v___x_1243_ = lean_usize_dec_eq(v_i_1241_, v_stop_1242_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; uint8_t v___x_1245_; 
v___x_1244_ = lean_array_uget_borrowed(v_as_1240_, v_i_1241_);
v___x_1245_ = lean_nat_dec_eq(v_a_1239_, v___x_1244_);
if (v___x_1245_ == 0)
{
size_t v___x_1246_; size_t v___x_1247_; 
v___x_1246_ = ((size_t)1ULL);
v___x_1247_ = lean_usize_add(v_i_1241_, v___x_1246_);
v_i_1241_ = v___x_1247_;
goto _start;
}
else
{
return v___x_1245_;
}
}
else
{
uint8_t v___x_1249_; 
v___x_1249_ = 0;
return v___x_1249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0___boxed(lean_object* v_a_1250_, lean_object* v_as_1251_, lean_object* v_i_1252_, lean_object* v_stop_1253_){
_start:
{
size_t v_i_boxed_1254_; size_t v_stop_boxed_1255_; uint8_t v_res_1256_; lean_object* v_r_1257_; 
v_i_boxed_1254_ = lean_unbox_usize(v_i_1252_);
lean_dec(v_i_1252_);
v_stop_boxed_1255_ = lean_unbox_usize(v_stop_1253_);
lean_dec(v_stop_1253_);
v_res_1256_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0(v_a_1250_, v_as_1251_, v_i_boxed_1254_, v_stop_boxed_1255_);
lean_dec_ref(v_as_1251_);
lean_dec(v_a_1250_);
v_r_1257_ = lean_box(v_res_1256_);
return v_r_1257_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(lean_object* v_as_1258_, lean_object* v_a_1259_){
_start:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; uint8_t v___x_1262_; 
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = lean_array_get_size(v_as_1258_);
v___x_1262_ = lean_nat_dec_lt(v___x_1260_, v___x_1261_);
if (v___x_1262_ == 0)
{
return v___x_1262_;
}
else
{
size_t v___x_1263_; size_t v___x_1264_; uint8_t v___x_1265_; 
v___x_1263_ = ((size_t)0ULL);
v___x_1264_ = lean_usize_of_nat(v___x_1261_);
v___x_1265_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0_spec__0(v_a_1259_, v_as_1258_, v___x_1263_, v___x_1264_);
return v___x_1265_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0___boxed(lean_object* v_as_1266_, lean_object* v_a_1267_){
_start:
{
uint8_t v_res_1268_; lean_object* v_r_1269_; 
v_res_1268_ = l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(v_as_1266_, v_a_1267_);
lean_dec(v_a_1267_);
lean_dec_ref(v_as_1266_);
v_r_1269_ = lean_box(v_res_1268_);
return v_r_1269_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg(lean_object* v_next_1270_, lean_object* v_upperBound_1271_, lean_object* v___x_1272_, lean_object* v_a_1273_, lean_object* v_b_1274_){
_start:
{
lean_object* v_a_1276_; uint8_t v___x_1284_; 
v___x_1284_ = lean_nat_dec_lt(v_a_1273_, v_upperBound_1271_);
if (v___x_1284_ == 0)
{
lean_dec(v_a_1273_);
return v_b_1274_;
}
else
{
lean_object* v___x_1285_; lean_object* v_backDeps_1286_; uint8_t v___x_1287_; 
v___x_1285_ = lean_array_fget_borrowed(v___x_1272_, v_a_1273_);
v_backDeps_1286_ = lean_ctor_get(v___x_1285_, 0);
v___x_1287_ = l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(v_backDeps_1286_, v_next_1270_);
if (v___x_1287_ == 0)
{
v_a_1276_ = v_b_1274_;
goto v___jp_1275_;
}
else
{
uint8_t v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v___x_1288_ = 0;
v___x_1289_ = lean_box(v___x_1288_);
v___x_1290_ = lean_array_get(v___x_1289_, v_b_1274_, v_a_1273_);
lean_dec(v___x_1289_);
v___x_1291_ = lean_unbox(v___x_1290_);
lean_dec(v___x_1290_);
switch(v___x_1291_)
{
case 2:
{
lean_dec(v_a_1273_);
goto v___jp_1280_;
}
case 0:
{
lean_dec(v_a_1273_);
goto v___jp_1280_;
}
default: 
{
v_a_1276_ = v_b_1274_;
goto v___jp_1275_;
}
}
}
}
v___jp_1275_:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = lean_unsigned_to_nat(1u);
v___x_1278_ = lean_nat_add(v_a_1273_, v___x_1277_);
lean_dec(v_a_1273_);
v_a_1273_ = v___x_1278_;
v_b_1274_ = v_a_1276_;
goto _start;
}
v___jp_1280_:
{
uint8_t v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; 
v___x_1281_ = 0;
v___x_1282_ = lean_box(v___x_1281_);
v___x_1283_ = lean_array_set(v_b_1274_, v_next_1270_, v___x_1282_);
return v___x_1283_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg___boxed(lean_object* v_next_1292_, lean_object* v_upperBound_1293_, lean_object* v___x_1294_, lean_object* v_a_1295_, lean_object* v_b_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg(v_next_1292_, v_upperBound_1293_, v___x_1294_, v_a_1295_, v_b_1296_);
lean_dec_ref(v___x_1294_);
lean_dec(v_upperBound_1293_);
lean_dec(v_next_1292_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg(lean_object* v_upperBound_1298_, lean_object* v___x_1299_, lean_object* v___x_1300_, lean_object* v_a_1301_, lean_object* v_b_1302_){
_start:
{
uint8_t v___x_1303_; 
v___x_1303_ = lean_nat_dec_lt(v_a_1301_, v_upperBound_1298_);
if (v___x_1303_ == 0)
{
lean_dec(v_a_1301_);
return v_b_1302_;
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___x_1304_ = lean_unsigned_to_nat(1u);
v___x_1305_ = lean_nat_add(v_a_1301_, v___x_1304_);
lean_inc(v___x_1305_);
v___x_1306_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg(v_a_1301_, v___x_1299_, v___x_1300_, v___x_1305_, v_b_1302_);
lean_dec(v_a_1301_);
v_a_1301_ = v___x_1305_;
v_b_1302_ = v___x_1306_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg___boxed(lean_object* v_upperBound_1308_, lean_object* v___x_1309_, lean_object* v___x_1310_, lean_object* v_a_1311_, lean_object* v_b_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg(v_upperBound_1308_, v___x_1309_, v___x_1310_, v_a_1311_, v_b_1312_);
lean_dec_ref(v___x_1310_);
lean_dec(v___x_1309_);
lean_dec(v_upperBound_1308_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies(lean_object* v_info_1314_, lean_object* v_kinds_1315_){
_start:
{
lean_object* v_paramInfo_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v_paramInfo_1316_ = lean_ctor_get(v_info_1314_, 0);
v___x_1317_ = lean_array_get_size(v_paramInfo_1316_);
v___x_1318_ = lean_unsigned_to_nat(0u);
v___x_1319_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg(v___x_1317_, v___x_1317_, v_paramInfo_1316_, v___x_1318_, v_kinds_1315_);
return v___x_1319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies___boxed(lean_object* v_info_1320_, lean_object* v_kinds_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies(v_info_1320_, v_kinds_1321_);
lean_dec_ref(v_info_1320_);
return v_res_1322_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1(lean_object* v_next_1323_, lean_object* v_upperBound_1324_, lean_object* v___x_1325_, lean_object* v_inst_1326_, lean_object* v_R_1327_, lean_object* v_a_1328_, lean_object* v_b_1329_, lean_object* v_c_1330_){
_start:
{
lean_object* v___x_1331_; 
v___x_1331_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___redArg(v_next_1323_, v_upperBound_1324_, v___x_1325_, v_a_1328_, v_b_1329_);
return v___x_1331_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1___boxed(lean_object* v_next_1332_, lean_object* v_upperBound_1333_, lean_object* v___x_1334_, lean_object* v_inst_1335_, lean_object* v_R_1336_, lean_object* v_a_1337_, lean_object* v_b_1338_, lean_object* v_c_1339_){
_start:
{
lean_object* v_res_1340_; 
v_res_1340_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__1(v_next_1332_, v_upperBound_1333_, v___x_1334_, v_inst_1335_, v_R_1336_, v_a_1337_, v_b_1338_, v_c_1339_);
lean_dec_ref(v___x_1334_);
lean_dec(v_upperBound_1333_);
lean_dec(v_next_1332_);
return v_res_1340_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2(lean_object* v_upperBound_1341_, lean_object* v___x_1342_, lean_object* v___x_1343_, lean_object* v_inst_1344_, lean_object* v_R_1345_, lean_object* v_a_1346_, lean_object* v_b_1347_, lean_object* v_c_1348_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___redArg(v_upperBound_1341_, v___x_1342_, v___x_1343_, v_a_1346_, v_b_1347_);
return v___x_1349_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2___boxed(lean_object* v_upperBound_1350_, lean_object* v___x_1351_, lean_object* v___x_1352_, lean_object* v_inst_1353_, lean_object* v_R_1354_, lean_object* v_a_1355_, lean_object* v_b_1356_, lean_object* v_c_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__2(v_upperBound_1350_, v___x_1351_, v___x_1352_, v_inst_1353_, v_R_1354_, v_a_1355_, v_b_1356_, v_c_1357_);
lean_dec_ref(v___x_1352_);
lean_dec(v___x_1351_);
lean_dec(v_upperBound_1350_);
return v_res_1358_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0(lean_object* v_as_1359_, size_t v_i_1360_, size_t v_stop_1361_){
_start:
{
uint8_t v___x_1362_; 
v___x_1362_ = lean_usize_dec_eq(v_i_1360_, v_stop_1361_);
if (v___x_1362_ == 0)
{
uint8_t v___x_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; 
v___x_1363_ = 1;
v___x_1364_ = lean_array_uget_borrowed(v_as_1359_, v_i_1360_);
v___x_1365_ = lean_unbox(v___x_1364_);
switch(v___x_1365_)
{
case 3:
{
return v___x_1363_;
}
case 5:
{
return v___x_1363_;
}
default: 
{
size_t v___x_1366_; size_t v___x_1367_; 
v___x_1366_ = ((size_t)1ULL);
v___x_1367_ = lean_usize_add(v_i_1360_, v___x_1366_);
v_i_1360_ = v___x_1367_;
goto _start;
}
}
}
else
{
uint8_t v___x_1369_; 
v___x_1369_ = 0;
return v___x_1369_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0___boxed(lean_object* v_as_1370_, lean_object* v_i_1371_, lean_object* v_stop_1372_){
_start:
{
size_t v_i_boxed_1373_; size_t v_stop_boxed_1374_; uint8_t v_res_1375_; lean_object* v_r_1376_; 
v_i_boxed_1373_ = lean_unbox_usize(v_i_1371_);
lean_dec(v_i_1371_);
v_stop_boxed_1374_ = lean_unbox_usize(v_stop_1372_);
lean_dec(v_stop_1372_);
v_res_1375_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0(v_as_1370_, v_i_boxed_1373_, v_stop_boxed_1374_);
lean_dec_ref(v_as_1370_);
v_r_1376_ = lean_box(v_res_1375_);
return v_r_1376_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike(lean_object* v_kinds_1377_){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1378_ = lean_unsigned_to_nat(0u);
v___x_1379_ = lean_array_get_size(v_kinds_1377_);
v___x_1380_ = lean_nat_dec_lt(v___x_1378_, v___x_1379_);
if (v___x_1380_ == 0)
{
return v___x_1380_;
}
else
{
if (v___x_1380_ == 0)
{
return v___x_1380_;
}
else
{
size_t v___x_1381_; size_t v___x_1382_; uint8_t v___x_1383_; 
v___x_1381_ = ((size_t)0ULL);
v___x_1382_ = lean_usize_of_nat(v___x_1379_);
v___x_1383_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike_spec__0(v_kinds_1377_, v___x_1381_, v___x_1382_);
return v___x_1383_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike___boxed(lean_object* v_kinds_1384_){
_start:
{
uint8_t v_res_1385_; lean_object* v_r_1386_; 
v_res_1385_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike(v_kinds_1384_);
lean_dec_ref(v_kinds_1384_);
v_r_1386_ = lean_box(v_res_1385_);
return v_r_1386_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0(lean_object* v___x_1387_, lean_object* v_k_1388_, lean_object* v_xs_1389_, lean_object* v_type_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; 
v___x_1396_ = lean_unsigned_to_nat(0u);
v___x_1397_ = lean_array_get_borrowed(v___x_1387_, v_xs_1389_, v___x_1396_);
lean_inc(v___y_1394_);
lean_inc_ref(v___y_1393_);
lean_inc(v___y_1392_);
lean_inc_ref(v___y_1391_);
lean_inc(v___x_1397_);
v___x_1398_ = lean_apply_7(v_k_1388_, v___x_1397_, v_type_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1398_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1398_);
lean_dec_ref(v___x_1398_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0___boxed(lean_object* v___x_1399_, lean_object* v_k_1400_, lean_object* v_xs_1401_, lean_object* v_type_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0(v___x_1399_, v_k_1400_, v_xs_1401_, v_type_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
v_res_1408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1408_, 0, _res.v0);
}
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec_ref(v_xs_1401_);
lean_dec_ref(v___x_1399_);
return v_res_1408_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(lean_object* v_type_1409_, lean_object* v_k_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_){
_start:
{
lean_object* v___x_1416_; lean_object* v___f_1417_; lean_object* v___x_1418_; uint8_t v___x_1419_; uint8_t v___x_1420_; 
v___x_1416_ = l_Lean_instInhabitedExpr;
v___f_1417_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1417_, 0, v___x_1416_);
lean_closure_set(v___f_1417_, 1, v_k_1410_);
v___x_1418_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__4));
v___x_1419_ = 1;
v___x_1420_ = 0;
return l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_type_1409_, v___x_1418_, v___f_1417_, v___x_1419_, v___x_1420_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg___boxed(lean_object* v_type_1423_, lean_object* v_k_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_){
_start:
{
lean_object* v_res_1430_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_1423_, v_k_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v_a_1428_);
lean_dec_ref(v_a_1427_);
lean_dec(v_a_1426_);
lean_dec_ref(v_a_1425_);
return v_res_1430_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext(lean_object* v_00_u03b1_1431_, lean_object* v_type_1432_, lean_object* v_k_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_1432_, v_k_1433_, v_a_1434_, v_a_1435_, v_a_1436_, v_a_1437_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___boxed(lean_object* v_00_u03b1_1441_, lean_object* v_type_1442_, lean_object* v_k_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v_res_1449_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext(v_00_u03b1_1441_, v_type_1442_, v_k_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_);
v_res_1449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1449_, 0, _res.v0);
}
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
lean_dec(v_a_1445_);
lean_dec_ref(v_a_1444_);
return v_res_1449_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0(lean_object* v_kinds_1453_, uint8_t v___x_1454_, lean_object* v_as_1455_, size_t v_sz_1456_, size_t v_i_1457_, lean_object* v_b_1458_){
_start:
{
uint8_t v___x_1459_; 
v___x_1459_ = lean_usize_dec_lt(v_i_1457_, v_sz_1456_);
if (v___x_1459_ == 0)
{
lean_inc_ref(v_b_1458_);
return v_b_1458_;
}
else
{
uint8_t v___x_1460_; lean_object* v___x_1461_; lean_object* v_a_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; uint8_t v___x_1465_; 
v___x_1460_ = 0;
v___x_1461_ = lean_box(0);
v_a_1462_ = lean_array_uget_borrowed(v_as_1455_, v_i_1457_);
v___x_1463_ = lean_box(v___x_1460_);
v___x_1464_ = lean_array_get(v___x_1463_, v_kinds_1453_, v_a_1462_);
lean_dec(v___x_1463_);
v___x_1465_ = lean_unbox(v___x_1464_);
lean_dec(v___x_1464_);
if (v___x_1465_ == 2)
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1466_ = lean_box(v___x_1454_);
v___x_1467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v___x_1461_);
return v___x_1468_;
}
else
{
lean_object* v___x_1469_; size_t v___x_1470_; size_t v___x_1471_; 
v___x_1469_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___closed__0));
v___x_1470_ = ((size_t)1ULL);
v___x_1471_ = lean_usize_add(v_i_1457_, v___x_1470_);
v_i_1457_ = v___x_1471_;
v_b_1458_ = v___x_1469_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___boxed(lean_object* v_kinds_1473_, lean_object* v___x_1474_, lean_object* v_as_1475_, lean_object* v_sz_1476_, lean_object* v_i_1477_, lean_object* v_b_1478_){
_start:
{
uint8_t v___x_297__boxed_1479_; size_t v_sz_boxed_1480_; size_t v_i_boxed_1481_; lean_object* v_res_1482_; 
v___x_297__boxed_1479_ = lean_unbox(v___x_1474_);
v_sz_boxed_1480_ = lean_unbox_usize(v_sz_1476_);
lean_dec(v_sz_1476_);
v_i_boxed_1481_ = lean_unbox_usize(v_i_1477_);
lean_dec(v_i_1477_);
v_res_1482_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0(v_kinds_1473_, v___x_297__boxed_1479_, v_as_1475_, v_sz_boxed_1480_, v_i_boxed_1481_, v_b_1478_);
lean_dec_ref(v_b_1478_);
lean_dec_ref(v_as_1475_);
lean_dec_ref(v_kinds_1473_);
return v_res_1482_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst(lean_object* v_info_1483_, lean_object* v_kinds_1484_, lean_object* v_i_1485_){
_start:
{
lean_object* v_paramInfo_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; uint8_t v_isDecInst_1489_; 
v_paramInfo_1486_ = lean_ctor_get(v_info_1483_, 0);
v___x_1487_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_1488_ = lean_array_get_borrowed(v___x_1487_, v_paramInfo_1486_, v_i_1485_);
v_isDecInst_1489_ = lean_ctor_get_uint8(v___x_1488_, sizeof(void*)*1 + 3);
if (v_isDecInst_1489_ == 0)
{
return v_isDecInst_1489_;
}
else
{
lean_object* v_backDeps_1490_; lean_object* v___x_1491_; size_t v_sz_1492_; size_t v___x_1493_; lean_object* v___x_1494_; lean_object* v_fst_1495_; 
v_backDeps_1490_ = lean_ctor_get(v___x_1488_, 0);
v___x_1491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0___closed__0));
v_sz_1492_ = lean_array_size(v_backDeps_1490_);
v___x_1493_ = ((size_t)0ULL);
v___x_1494_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst_spec__0(v_kinds_1484_, v_isDecInst_1489_, v_backDeps_1490_, v_sz_1492_, v___x_1493_, v___x_1491_);
v_fst_1495_ = lean_ctor_get(v___x_1494_, 0);
lean_inc(v_fst_1495_);
lean_dec_ref(v___x_1494_);
if (!lean_is_scalar(v_fst_1495_))
{
lean_object* v_val_1497_; uint8_t v___x_1498_; 
v_val_1497_ = lean_ctor_get(v_fst_1495_, 0);
lean_inc(v_val_1497_);
lean_dec_ref_known(v_fst_1495_, 1);
v___x_1498_ = lean_unbox(v_val_1497_);
lean_dec(v_val_1497_);
return v___x_1498_;
}
else
{
uint8_t v___x_1496_; 
v___x_1496_ = 0;
return v___x_1496_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst___boxed(lean_object* v_info_1499_, lean_object* v_kinds_1500_, lean_object* v_i_1501_){
_start:
{
uint8_t v_res_1502_; lean_object* v_r_1503_; 
v_res_1502_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst(v_info_1499_, v_kinds_1500_, v_i_1501_);
lean_dec(v_i_1501_);
lean_dec_ref(v_kinds_1500_);
lean_dec_ref(v_info_1499_);
v_r_1503_ = lean_box(v_res_1502_);
return v_r_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg(lean_object* v_type_1504_, lean_object* v_k_1505_, uint8_t v_cleanupAnnotations_1506_, uint8_t v_whnfType_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v___f_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
v___f_1513_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1513_, 0, v_k_1505_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_1504_, v___f_1513_, v_cleanupAnnotations_1506_, v_whnfType_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_);
v___y_1514_ = _res.v0;
v___y_1515_ = _res.v1;
}
if (v___y_1515_ == 0)
{
uint8_t v_tag_1516_; 
v_tag_1516_ = 0;
struct lean_results_1 _res = {v___y_1514_, v_tag_1516_};
return _res;
}
else
{
uint8_t v_tag_1517_; 
v_tag_1517_ = 1;
struct lean_results_1 _res = {v___y_1514_, v_tag_1517_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg___boxed(lean_object* v_type_1518_, lean_object* v_k_1519_, lean_object* v_cleanupAnnotations_1520_, lean_object* v_whnfType_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1527_; uint8_t v_whnfType_boxed_1528_; lean_object* v_res_1529_; 
v_cleanupAnnotations_boxed_1527_ = lean_unbox(v_cleanupAnnotations_1520_);
v_whnfType_boxed_1528_ = lean_unbox(v_whnfType_1521_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg(v_type_1518_, v_k_1519_, v_cleanupAnnotations_boxed_1527_, v_whnfType_boxed_1528_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2(lean_object* v_00_u03b1_1530_, lean_object* v_type_1531_, lean_object* v_k_1532_, uint8_t v_cleanupAnnotations_1533_, uint8_t v_whnfType_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg(v_type_1531_, v_k_1532_, v_cleanupAnnotations_1533_, v_whnfType_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___boxed(lean_object* v_00_u03b1_1542_, lean_object* v_type_1543_, lean_object* v_k_1544_, lean_object* v_cleanupAnnotations_1545_, lean_object* v_whnfType_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1552_; uint8_t v_whnfType_boxed_1553_; lean_object* v_res_1554_; 
v_cleanupAnnotations_boxed_1552_ = lean_unbox(v_cleanupAnnotations_1545_);
v_whnfType_boxed_1553_ = lean_unbox(v_whnfType_1546_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2(v_00_u03b1_1542_, v_type_1543_, v_k_1544_, v_cleanupAnnotations_boxed_1552_, v_whnfType_boxed_1553_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_);
v_res_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1554_, 0, _res.v0);
}
lean_dec(v___y_1550_);
lean_dec_ref(v___y_1549_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
return v_res_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg(lean_object* v_upperBound_1555_, lean_object* v_val_1556_, lean_object* v_xs_1557_, lean_object* v___x_1558_, lean_object* v___x_1559_, uint8_t v___x_1560_, lean_object* v_a_1561_, lean_object* v_b_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_a_1568_; uint8_t v___x_1573_; 
v___x_1573_ = lean_nat_dec_lt(v_a_1561_, v_upperBound_1555_);
if (v___x_1573_ == 0)
{
uint8_t v_tag_1574_; 
lean_dec(v_a_1561_);
lean_dec(v___x_1559_);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v_b_1562_, v_tag_1574_};
return _res;
}
else
{
lean_object* v_numParams_1575_; uint8_t v___x_1576_; 
v_numParams_1575_ = lean_ctor_get(v_val_1556_, 3);
v___x_1576_ = lean_nat_dec_lt(v_a_1561_, v_numParams_1575_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___y_1579_; uint8_t v___y_1580_; 
v___x_1577_ = lean_array_fget_borrowed(v_xs_1557_, v_a_1561_);
v___x_1578_ = l_Lean_Expr_fvarId_x21(v___x_1577_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1578_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1579_ = _res.v0;
v___y_1580_ = _res.v1;
}
if (v___y_1580_ == 0)
{
uint8_t v___y_1582_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = l_Lean_LocalDecl_userName(v___y_1579_);
lean_dec(v___y_1579_);
lean_inc(v___x_1559_);
v___x_1586_ = l_Lean_isSubobjectField_x3f(v___x_1558_, v___x_1559_, v___x_1585_);
if (!lean_is_scalar(v___x_1586_))
{
lean_dec_ref_known(v___x_1586_, 1);
v___y_1582_ = v___x_1560_;
goto v___jp_1581_;
}
else
{
v___y_1582_ = v___x_1576_;
goto v___jp_1581_;
}
v___jp_1581_:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = lean_box(v___y_1582_);
v___x_1584_ = lean_array_push(v_b_1562_, v___x_1583_);
v_a_1568_ = v___x_1584_;
goto v___jp_1567_;
}
}
else
{
uint8_t v_tag_1587_; 
lean_dec_ref(v_b_1562_);
lean_dec(v_a_1561_);
lean_dec(v___x_1559_);
v_tag_1587_ = 1;
struct lean_results_1 _res = {v___y_1579_, v_tag_1587_};
return _res;
}
}
else
{
uint8_t v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1588_ = 0;
v___x_1589_ = lean_box(v___x_1588_);
v___x_1590_ = lean_array_push(v_b_1562_, v___x_1589_);
v_a_1568_ = v___x_1590_;
goto v___jp_1567_;
}
}
v___jp_1567_:
{
lean_object* v___x_1569_; lean_object* v___x_1570_; 
v___x_1569_ = lean_unsigned_to_nat(1u);
v___x_1570_ = lean_nat_add(v_a_1561_, v___x_1569_);
lean_dec(v_a_1561_);
v_a_1561_ = v___x_1570_;
v_b_1562_ = v_a_1568_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg___boxed(lean_object* v_upperBound_1591_, lean_object* v_val_1592_, lean_object* v_xs_1593_, lean_object* v___x_1594_, lean_object* v___x_1595_, lean_object* v___x_1596_, lean_object* v_a_1597_, lean_object* v_b_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_){
_start:
{
uint8_t v___x_4009__boxed_1603_; lean_object* v_res_1604_; 
v___x_4009__boxed_1603_ = lean_unbox(v___x_1596_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg(v_upperBound_1591_, v_val_1592_, v_xs_1593_, v___x_1594_, v___x_1595_, v___x_4009__boxed_1603_, v_a_1597_, v_b_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec_ref(v___x_1594_);
lean_dec_ref(v_xs_1593_);
lean_dec_ref(v_val_1592_);
lean_dec(v_upperBound_1591_);
return v_res_1604_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0(lean_object* v_val_1607_, lean_object* v_induct_1608_, uint8_t v___x_1609_, lean_object* v_xs_1610_, lean_object* v_x_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v___x_1617_; lean_object* v_env_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___y_1622_; uint8_t v___y_1623_; 
v___x_1617_ = lean_st_ref_get(v___y_1615_);
v_env_1618_ = lean_ctor_get(v___x_1617_, 0);
lean_inc_ref(v_env_1618_);
lean_dec(v___x_1617_);
v___x_1619_ = lean_array_get_size(v_xs_1610_);
v___x_1620_ = lean_unsigned_to_nat(0u);
v___x_1621_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg(v___x_1619_, v_val_1607_, v_xs_1610_, v_env_1618_, v_induct_1608_, v___x_1609_, v___x_1620_, v___x_1621_, v___y_1612_, v___y_1614_, v___y_1615_);
v___y_1622_ = _res.v0;
v___y_1623_ = _res.v1;
}
lean_dec_ref(v_env_1618_);
if (v___y_1623_ == 0)
{
lean_object* v___x_1624_; uint8_t v_tag_1625_; 
v___x_1624_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1624_, 0, v___y_1622_);
v_tag_1625_ = 0;
struct lean_results_1 _res = {v___x_1624_, v_tag_1625_};
return _res;
}
else
{
uint8_t v_tag_1626_; 
v_tag_1626_ = 1;
struct lean_results_1 _res = {v___y_1622_, v_tag_1626_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___boxed(lean_object* v_val_1627_, lean_object* v_induct_1628_, lean_object* v___x_1629_, lean_object* v_xs_1630_, lean_object* v_x_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_){
_start:
{
uint8_t v___x_4088__boxed_1637_; lean_object* v_res_1638_; 
v___x_4088__boxed_1637_ = lean_unbox(v___x_1629_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0(v_val_1627_, v_induct_1628_, v___x_4088__boxed_1637_, v_xs_1630_, v_x_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_);
v_res_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1638_, 0, _res.v0);
}
lean_dec(v___y_1635_);
lean_dec_ref(v___y_1634_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec_ref(v_x_1631_);
lean_dec_ref(v_xs_1630_);
lean_dec_ref(v_val_1627_);
return v_res_1638_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_1639_; 
v___x_1639_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1639_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1640_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_1641_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1640_);
return v___x_1641_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1642_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_1643_ = lean_unsigned_to_nat(0u);
v___x_1644_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1643_);
lean_ctor_set(v___x_1644_, 1, v___x_1643_);
lean_ctor_set(v___x_1644_, 2, v___x_1643_);
lean_ctor_set(v___x_1644_, 3, v___x_1643_);
lean_ctor_set(v___x_1644_, 4, v___x_1642_);
lean_ctor_set(v___x_1644_, 5, v___x_1642_);
lean_ctor_set(v___x_1644_, 6, v___x_1642_);
lean_ctor_set(v___x_1644_, 7, v___x_1642_);
lean_ctor_set(v___x_1644_, 8, v___x_1642_);
lean_ctor_set(v___x_1644_, 9, v___x_1642_);
lean_ctor_set(v___x_1644_, 10, v___x_1642_);
return v___x_1644_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1645_ = lean_unsigned_to_nat(32u);
v___x_1646_ = lean_mk_empty_array_with_capacity(v___x_1645_);
v___x_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1646_);
return v___x_1647_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; 
v___x_1648_ = ((size_t)5ULL);
v___x_1649_ = lean_unsigned_to_nat(0u);
v___x_1650_ = lean_unsigned_to_nat(32u);
v___x_1651_ = lean_mk_empty_array_with_capacity(v___x_1650_);
v___x_1652_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__3);
v___x_1653_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
lean_ctor_set(v___x_1653_, 1, v___x_1651_);
lean_ctor_set(v___x_1653_, 2, v___x_1649_);
lean_ctor_set(v___x_1653_, 3, v___x_1649_);
lean_ctor_set_usize(v___x_1653_, 4, v___x_1648_);
return v___x_1653_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v___x_1654_ = lean_box(1);
v___x_1655_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_1656_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_1657_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
lean_ctor_set(v___x_1657_, 1, v___x_1655_);
lean_ctor_set(v___x_1657_, 2, v___x_1654_);
return v___x_1657_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__6));
v___x_1660_ = l_Lean_stringToMessageData(v___x_1659_);
return v___x_1660_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1662_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__8));
v___x_1663_ = l_Lean_stringToMessageData(v___x_1662_);
return v___x_1663_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11(void){
_start:
{
lean_object* v___x_1665_; lean_object* v___x_1666_; 
v___x_1665_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__10));
v___x_1666_ = l_Lean_stringToMessageData(v___x_1665_);
return v___x_1666_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13(void){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; 
v___x_1668_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__12));
v___x_1669_ = l_Lean_stringToMessageData(v___x_1668_);
return v___x_1669_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15(void){
_start:
{
lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1671_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__14));
v___x_1672_ = l_Lean_stringToMessageData(v___x_1671_);
return v___x_1672_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17(void){
_start:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__16));
v___x_1675_ = l_Lean_stringToMessageData(v___x_1674_);
return v___x_1675_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19(void){
_start:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; 
v___x_1677_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__18));
v___x_1678_ = l_Lean_stringToMessageData(v___x_1677_);
return v___x_1678_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21(void){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1680_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__20));
v___x_1681_ = l_Lean_stringToMessageData(v___x_1680_);
return v___x_1681_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23(void){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1683_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__22));
v___x_1684_ = l_Lean_stringToMessageData(v___x_1683_);
return v___x_1684_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25(void){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1686_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__24));
v___x_1687_ = l_Lean_stringToMessageData(v___x_1686_);
return v___x_1687_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27(void){
_start:
{
lean_object* v___x_1689_; lean_object* v___x_1690_; 
v___x_1689_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__26));
v___x_1690_ = l_Lean_stringToMessageData(v___x_1689_);
return v___x_1690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_1691_, lean_object* v_declHint_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v_env_1697_; uint8_t v___x_1698_; 
v___x_1695_ = lean_box(0);
v___x_1696_ = lean_st_ref_get(v___y_1693_);
v_env_1697_ = lean_ctor_get(v___x_1696_, 0);
lean_inc_ref(v_env_1697_);
lean_dec(v___x_1696_);
v___x_1698_ = l_Lean_Name_isAnonymous(v_declHint_1692_);
if (v___x_1698_ == 0)
{
uint8_t v_isExporting_1699_; 
v_isExporting_1699_ = lean_ctor_get_uint8(v_env_1697_, sizeof(void*)*13);
if (v_isExporting_1699_ == 0)
{
uint8_t v_tag_1700_; 
lean_dec_ref(v_env_1697_);
lean_dec(v_declHint_1692_);
v_tag_1700_ = 0;
struct lean_results_1 _res = {v_msg_1691_, v_tag_1700_};
return _res;
}
else
{
lean_object* v___x_1701_; uint8_t v___x_1702_; 
lean_inc_ref(v_env_1697_);
v___x_1701_ = l_Lean_Environment_setExporting(v_env_1697_, v___x_1698_);
v___x_1702_ = l_Lean_Environment_contains(v___x_1701_, v_declHint_1692_, v_isExporting_1699_);
if (v___x_1702_ == 0)
{
uint8_t v_tag_1703_; 
lean_dec_ref(v___x_1701_);
lean_dec_ref(v_env_1697_);
lean_dec(v_declHint_1692_);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v_msg_1691_, v_tag_1703_};
return _res;
}
else
{
lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v_c_1709_; lean_object* v___x_1710_; 
v___x_1704_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__2);
v___x_1705_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__5);
v___x_1706_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1701_);
v___x_1707_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1701_);
lean_ctor_set(v___x_1707_, 1, v___x_1704_);
lean_ctor_set(v___x_1707_, 2, v___x_1705_);
lean_ctor_set(v___x_1707_, 3, v___x_1706_);
lean_inc(v_declHint_1692_);
v___x_1708_ = l_Lean_MessageData_ofConstName(v_declHint_1692_, v___x_1698_);
v_c_1709_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1709_, 0, v___x_1707_);
lean_ctor_set(v_c_1709_, 1, v___x_1708_);
v___x_1710_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1701_, v_declHint_1692_);
lean_dec_ref(v___x_1701_);
if (!lean_is_scalar(v___x_1710_))
{
lean_object* v_val_1718_; lean_object* v___x_1719_; lean_object* v_modules_1720_; lean_object* v_moduleNames_1721_; lean_object* v_mod_1722_; uint8_t v___x_1735_; 
v_val_1718_ = lean_ctor_get(v___x_1710_, 0);
lean_inc(v_val_1718_);
lean_dec_ref_known(v___x_1710_, 1);
v___x_1719_ = l_Lean_Environment_header(v_env_1697_);
lean_dec_ref(v_env_1697_);
v_modules_1720_ = lean_ctor_get(v___x_1719_, 3);
lean_inc_ref(v_modules_1720_);
v_moduleNames_1721_ = lean_ctor_get(v___x_1719_, 4);
lean_inc_ref(v_moduleNames_1721_);
lean_dec_ref(v___x_1719_);
v_mod_1722_ = lean_array_get(v___x_1695_, v_moduleNames_1721_, v_val_1718_);
lean_dec_ref(v_moduleNames_1721_);
v___x_1735_ = l_Lean_isPrivateName(v_declHint_1692_);
lean_dec(v_declHint_1692_);
if (v___x_1735_ == 0)
{
lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1736_ = lean_array_get_size(v_modules_1720_);
v___x_1737_ = lean_nat_dec_lt(v_val_1718_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_dec_ref(v_modules_1720_);
lean_dec(v_val_1718_);
goto v___jp_1723_;
}
else
{
lean_object* v___x_1738_; lean_object* v_toImport_1739_; uint8_t v_isExported_1740_; 
v___x_1738_ = lean_array_fget(v_modules_1720_, v_val_1718_);
lean_dec(v_val_1718_);
lean_dec_ref(v_modules_1720_);
v_toImport_1739_ = lean_ctor_get(v___x_1738_, 0);
lean_inc_ref(v_toImport_1739_);
lean_dec(v___x_1738_);
v_isExported_1740_ = lean_ctor_get_uint8(v_toImport_1739_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1739_);
if (v_isExported_1740_ == 0)
{
goto v___jp_1723_;
}
else
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; uint8_t v_tag_1754_; 
v___x_1741_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__17);
v___x_1742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1741_);
lean_ctor_set(v___x_1742_, 1, v_c_1709_);
v___x_1743_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__19);
v___x_1744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1742_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
v___x_1745_ = l_Lean_MessageData_ofName(v_mod_1722_);
lean_inc_ref(v___x_1745_);
v___x_1746_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1744_);
lean_ctor_set(v___x_1746_, 1, v___x_1745_);
v___x_1747_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__21);
v___x_1748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1746_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
v___x_1749_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
lean_ctor_set(v___x_1749_, 1, v___x_1745_);
v___x_1750_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__23);
v___x_1751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1749_);
lean_ctor_set(v___x_1751_, 1, v___x_1750_);
v___x_1752_ = l_Lean_MessageData_note(v___x_1751_);
v___x_1753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1753_, 0, v_msg_1691_);
lean_ctor_set(v___x_1753_, 1, v___x_1752_);
v_tag_1754_ = 0;
struct lean_results_1 _res = {v___x_1753_, v_tag_1754_};
return _res;
}
}
}
else
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; uint8_t v_tag_1765_; 
lean_dec_ref(v_modules_1720_);
lean_dec(v_val_1718_);
v___x_1755_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_1756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1755_);
lean_ctor_set(v___x_1756_, 1, v_c_1709_);
v___x_1757_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__25);
v___x_1758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1756_);
lean_ctor_set(v___x_1758_, 1, v___x_1757_);
v___x_1759_ = l_Lean_MessageData_ofName(v_mod_1722_);
v___x_1760_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1760_, 0, v___x_1758_);
lean_ctor_set(v___x_1760_, 1, v___x_1759_);
v___x_1761_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__27);
v___x_1762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1760_);
lean_ctor_set(v___x_1762_, 1, v___x_1761_);
v___x_1763_ = l_Lean_MessageData_note(v___x_1762_);
v___x_1764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1764_, 0, v_msg_1691_);
lean_ctor_set(v___x_1764_, 1, v___x_1763_);
v_tag_1765_ = 0;
struct lean_results_1 _res = {v___x_1764_, v_tag_1765_};
return _res;
}
v___jp_1723_:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; uint8_t v_tag_1734_; 
v___x_1724_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__11);
v___x_1725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1725_, 0, v___x_1724_);
lean_ctor_set(v___x_1725_, 1, v_c_1709_);
v___x_1726_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__13);
v___x_1727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1725_);
lean_ctor_set(v___x_1727_, 1, v___x_1726_);
v___x_1728_ = l_Lean_MessageData_ofName(v_mod_1722_);
v___x_1729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1727_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
v___x_1730_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__15);
v___x_1731_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1729_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = l_Lean_MessageData_note(v___x_1731_);
v___x_1733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1733_, 0, v_msg_1691_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
v_tag_1734_ = 0;
struct lean_results_1 _res = {v___x_1733_, v_tag_1734_};
return _res;
}
}
else
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; uint8_t v_tag_1717_; 
lean_dec_ref(v_env_1697_);
lean_dec(v_declHint_1692_);
v___x_1711_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_1712_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
lean_ctor_set(v___x_1712_, 1, v_c_1709_);
v___x_1713_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__9);
v___x_1714_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1714_, 0, v___x_1712_);
lean_ctor_set(v___x_1714_, 1, v___x_1713_);
v___x_1715_ = l_Lean_MessageData_note(v___x_1714_);
v___x_1716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1716_, 0, v_msg_1691_);
lean_ctor_set(v___x_1716_, 1, v___x_1715_);
v_tag_1717_ = 0;
struct lean_results_1 _res = {v___x_1716_, v_tag_1717_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1766_; 
lean_dec_ref(v_env_1697_);
lean_dec(v_declHint_1692_);
v_tag_1766_ = 0;
struct lean_results_1 _res = {v_msg_1691_, v_tag_1766_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_1767_, lean_object* v_declHint_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
lean_object* v_res_1771_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_1767_, v_declHint_1768_, v___y_1769_);
v_res_1771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1771_, 0, _res.v0);
}
lean_dec(v___y_1769_);
return v_res_1771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_msg_1772_, lean_object* v_declHint_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v___y_1779_; uint8_t v___y_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v_tag_1783_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_1772_, v_declHint_1773_, v___y_1777_);
v___y_1779_ = _res.v0;
v___y_1780_ = _res.v1;
}
v___x_1781_ = l_Lean_unknownIdentifierMessageTag;
v___x_1782_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
lean_ctor_set(v___x_1782_, 1, v___y_1779_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_msg_1784_, lean_object* v_declHint_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_){
_start:
{
lean_object* v_res_1791_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(v_msg_1784_, v_declHint_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_);
v_res_1791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1791_, 0, _res.v0);
}
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
return v_res_1791_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(lean_object* v_ref_1792_, lean_object* v_msg_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v_toCold_1799_; lean_object* v_currRecDepth_1800_; lean_object* v_ref_1801_; uint16_t v_optionFlags_1802_; uint8_t v_suppressElabErrors_1803_; uint8_t v_checkDeprecated_1804_; uint8_t v_isRecordingDeps_1805_; lean_object* v_ref_1806_; lean_object* v___x_1807_; lean_object* v___y_1808_; uint8_t v___y_1809_; 
v_toCold_1799_ = lean_ctor_get(v___y_1796_, 0);
v_currRecDepth_1800_ = lean_ctor_get(v___y_1796_, 1);
v_ref_1801_ = lean_ctor_get(v___y_1796_, 2);
v_optionFlags_1802_ = lean_ctor_get_uint16(v___y_1796_, sizeof(void*)*3);
v_suppressElabErrors_1803_ = lean_ctor_get_uint8(v___y_1796_, sizeof(void*)*3 + 2);
v_checkDeprecated_1804_ = lean_ctor_get_uint8(v___y_1796_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1805_ = lean_ctor_get_uint8(v___y_1796_, sizeof(void*)*3 + 4);
v_ref_1806_ = l_Lean_replaceRef(v_ref_1792_, v_ref_1801_);
lean_inc(v_currRecDepth_1800_);
lean_inc_ref(v_toCold_1799_);
v___x_1807_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1807_, 0, v_toCold_1799_);
lean_ctor_set(v___x_1807_, 1, v_currRecDepth_1800_);
lean_ctor_set(v___x_1807_, 2, v_ref_1806_);
lean_ctor_set_uint16(v___x_1807_, sizeof(void*)*3, v_optionFlags_1802_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*3 + 2, v_suppressElabErrors_1803_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*3 + 3, v_checkDeprecated_1804_);
lean_ctor_set_uint8(v___x_1807_, sizeof(void*)*3 + 4, v_isRecordingDeps_1805_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0___redArg(v_msg_1793_, v___y_1794_, v___y_1795_, v___x_1807_, v___y_1797_);
v___y_1808_ = _res.v0;
v___y_1809_ = _res.v1;
}
lean_dec_ref_known(v___x_1807_, 3);
struct lean_results_1 _res = {v___y_1808_, v___y_1809_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1810_, lean_object* v_msg_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_1810_, v_msg_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
lean_dec(v_ref_1810_);
return v_res_1817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_ref_1818_, lean_object* v_msg_1819_, lean_object* v_declHint_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_){
_start:
{
lean_object* v___y_1826_; uint8_t v___y_1827_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(v_msg_1819_, v_declHint_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
v___y_1826_ = _res.v0;
v___y_1827_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_1818_, v___y_1826_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1830_, lean_object* v_msg_1831_, lean_object* v_declHint_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v_res_1838_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1830_, v_msg_1831_, v_declHint_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_);
v_res_1838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1838_, 0, _res.v0);
}
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
lean_dec(v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v_ref_1830_);
return v_res_1838_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
v___x_1840_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__0));
v___x_1841_ = l_Lean_stringToMessageData(v___x_1840_);
return v___x_1841_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_1844_ = l_Lean_stringToMessageData(v___x_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg(lean_object* v_ref_1845_, lean_object* v_constName_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
lean_object* v___x_1852_; uint8_t v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1852_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__1);
v___x_1853_ = 0;
lean_inc(v_constName_1846_);
v___x_1854_ = l_Lean_MessageData_ofConstName(v_constName_1846_, v___x_1853_);
v___x_1855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1852_);
lean_ctor_set(v___x_1855_, 1, v___x_1854_);
v___x_1856_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3);
v___x_1857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1855_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1845_, v___x_1857_, v_constName_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_ref_1860_, lean_object* v_constName_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_){
_start:
{
lean_object* v_res_1867_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg(v_ref_1860_, v_constName_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_);
v_res_1867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1867_, 0, _res.v0);
}
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v_ref_1860_);
return v_res_1867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg(lean_object* v_constName_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_){
_start:
{
lean_object* v_ref_1874_; 
v_ref_1874_ = lean_ctor_get(v___y_1871_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg(v_ref_1874_, v_constName_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_){
_start:
{
lean_object* v_res_1883_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg(v_constName_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_);
v_res_1883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1883_, 0, _res.v0);
}
lean_dec(v___y_1881_);
lean_dec_ref(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec_ref(v___y_1878_);
return v_res_1883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(lean_object* v_constName_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_){
_start:
{
lean_object* v___x_1890_; lean_object* v_env_1891_; uint8_t v___x_1892_; lean_object* v___x_1893_; 
v___x_1890_ = lean_st_ref_get(v___y_1888_);
v_env_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc_ref(v_env_1891_);
lean_dec(v___x_1890_);
v___x_1892_ = 0;
v___x_1893_ = l_Lean_Environment_find_x3f(v_env_1891_, v_constName_1884_, v___x_1892_);
lean_dec_ref(v_env_1891_);
if (!lean_is_scalar(v___x_1893_))
{
lean_object* v_val_1896_; uint8_t v_tag_1897_; 
lean_dec(v_constName_1884_);
v_val_1896_ = lean_ctor_get(v___x_1893_, 0);
lean_inc(v_val_1896_);
lean_dec_ref_known(v___x_1893_, 1);
v_tag_1897_ = 0;
struct lean_results_1 _res = {v_val_1896_, v_tag_1897_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg(v_constName_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0___boxed(lean_object* v_constName_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_){
_start:
{
lean_object* v_res_1904_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(v_constName_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_);
v_res_1904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1904_, 0, _res.v0);
}
lean_dec(v___y_1902_);
lean_dec_ref(v___y_1901_);
lean_dec(v___y_1900_);
lean_dec_ref(v___y_1899_);
return v_res_1904_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f(lean_object* v_f_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_){
_start:
{
if (lean_ptr_tag(v_f_1905_) == 4)
{
lean_object* v_declName_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v_declName_1911_ = lean_ctor_get(v_f_1905_, 0);
lean_inc(v_declName_1911_);
lean_dec_ref_known(v_f_1905_, 2);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(v_declName_1911_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
if (v___y_1913_ == 0)
{
if (lean_obj_tag(v___y_1912_) == 6)
{
lean_object* v_val_1914_; lean_object* v___x_1915_; lean_object* v_env_1916_; lean_object* v_toConstantVal_1917_; lean_object* v_induct_1918_; uint8_t v___x_1919_; 
v_val_1914_ = lean_ctor_get(v___y_1912_, 0);
lean_inc_ref(v_val_1914_);
lean_dec_ref_known(v___y_1912_, 1);
v___x_1915_ = lean_st_ref_get(v_a_1909_);
v_env_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc_ref(v_env_1916_);
lean_dec(v___x_1915_);
v_toConstantVal_1917_ = lean_ctor_get(v_val_1914_, 0);
v_induct_1918_ = lean_ctor_get(v_val_1914_, 1);
lean_inc(v_induct_1918_);
v___x_1919_ = l_Lean_isClass(v_env_1916_, v_induct_1918_);
lean_dec_ref(v_env_1916_);
if (v___x_1919_ == 0)
{
lean_object* v___x_1920_; uint8_t v_tag_1921_; 
lean_dec(v_induct_1918_);
lean_dec_ref(v_val_1914_);
v___x_1920_ = lean_box(0);
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1920_, v_tag_1921_};
return _res;
}
else
{
lean_object* v_type_1922_; lean_object* v___x_1923_; lean_object* v___f_1924_; uint8_t v___x_1925_; 
v_type_1922_ = lean_ctor_get(v_toConstantVal_1917_, 2);
lean_inc_ref(v_type_1922_);
v___x_1923_ = lean_box(v___x_1919_);
v___f_1924_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___lam__0___boxed), 10, 3);
lean_closure_set(v___f_1924_, 0, v_val_1914_);
lean_closure_set(v___f_1924_, 1, v_induct_1918_);
lean_closure_set(v___f_1924_, 2, v___x_1923_);
v___x_1925_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__2___redArg(v_type_1922_, v___f_1924_, v___x_1919_, v___x_1925_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_);
}
}
else
{
lean_object* v___x_1928_; uint8_t v_tag_1929_; 
lean_dec(v___y_1912_);
v___x_1928_ = lean_box(0);
v_tag_1929_ = 0;
struct lean_results_1 _res = {v___x_1928_, v_tag_1929_};
return _res;
}
}
else
{
uint8_t v_tag_1930_; 
v_tag_1930_ = 1;
struct lean_results_1 _res = {v___y_1912_, v_tag_1930_};
return _res;
}
}
else
{
lean_object* v___x_1931_; uint8_t v_tag_1932_; 
lean_dec_ref(v_f_1905_);
v___x_1931_ = lean_box(0);
v_tag_1932_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1932_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f___boxed(lean_object* v_f_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_){
_start:
{
lean_object* v_res_1939_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f(v_f_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_);
v_res_1939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1939_, 0, _res.v0);
}
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec_ref(v_a_1934_);
return v_res_1939_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1(lean_object* v_upperBound_1940_, lean_object* v_val_1941_, lean_object* v_xs_1942_, lean_object* v___x_1943_, lean_object* v___x_1944_, uint8_t v___x_1945_, lean_object* v_inst_1946_, lean_object* v_R_1947_, lean_object* v_a_1948_, lean_object* v_b_1949_, lean_object* v_c_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___redArg(v_upperBound_1940_, v_val_1941_, v_xs_1942_, v___x_1943_, v___x_1944_, v___x_1945_, v_a_1948_, v_b_1949_, v___y_1951_, v___y_1953_, v___y_1954_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1___boxed(lean_object* v_upperBound_1958_, lean_object* v_val_1959_, lean_object* v_xs_1960_, lean_object* v___x_1961_, lean_object* v___x_1962_, lean_object* v___x_1963_, lean_object* v_inst_1964_, lean_object* v_R_1965_, lean_object* v_a_1966_, lean_object* v_b_1967_, lean_object* v_c_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
uint8_t v___x_4687__boxed_1974_; lean_object* v_res_1975_; 
v___x_4687__boxed_1974_ = lean_unbox(v___x_1963_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__1(v_upperBound_1958_, v_val_1959_, v_xs_1960_, v___x_1961_, v___x_1962_, v___x_4687__boxed_1974_, v_inst_1964_, v_R_1965_, v_a_1966_, v_b_1967_, v_c_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_);
v_res_1975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1975_, 0, _res.v0);
}
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
lean_dec(v___y_1970_);
lean_dec_ref(v___y_1969_);
lean_dec_ref(v___x_1961_);
lean_dec_ref(v_xs_1960_);
lean_dec_ref(v_val_1959_);
lean_dec(v_upperBound_1958_);
return v_res_1975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0(lean_object* v_00_u03b1_1976_, lean_object* v_constName_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___redArg(v_constName_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1985_, lean_object* v_constName_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
lean_object* v_res_1992_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0(v_00_u03b1_1985_, v_constName_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
return v_res_1992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_1993_, lean_object* v_ref_1994_, lean_object* v_constName_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg(v_ref_1994_, v_constName_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2003_, lean_object* v_ref_2004_, lean_object* v_constName_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_){
_start:
{
lean_object* v_res_2011_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2(v_00_u03b1_2003_, v_ref_2004_, v_constName_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_);
v_res_2011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2011_, 0, _res.v0);
}
lean_dec(v___y_2009_);
lean_dec_ref(v___y_2008_);
lean_dec(v___y_2007_);
lean_dec_ref(v___y_2006_);
lean_dec(v_ref_2004_);
return v_res_2011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b1_2012_, lean_object* v_ref_2013_, lean_object* v_msg_2014_, lean_object* v_declHint_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_2013_, v_msg_2014_, v_declHint_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b1_2023_, lean_object* v_ref_2024_, lean_object* v_msg_2025_, lean_object* v_declHint_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_){
_start:
{
lean_object* v_res_2032_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4(v_00_u03b1_2023_, v_ref_2024_, v_msg_2025_, v_declHint_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v_ref_2024_);
return v_res_2032_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(lean_object* v_msg_2033_, lean_object* v_declHint_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg(v_msg_2033_, v_declHint_2034_, v___y_2038_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_2042_, lean_object* v_declHint_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_){
_start:
{
lean_object* v_res_2049_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(v_msg_2042_, v_declHint_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_);
v_res_2049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2049_, 0, _res.v0);
}
lean_dec(v___y_2047_);
lean_dec_ref(v___y_2046_);
lean_dec(v___y_2045_);
lean_dec_ref(v___y_2044_);
return v_res_2049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_2050_, lean_object* v_ref_2051_, lean_object* v_msg_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___redArg(v_ref_2051_, v_msg_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2060_, lean_object* v_ref_2061_, lean_object* v_msg_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_){
_start:
{
lean_object* v_res_2068_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__6(v_00_u03b1_2060_, v_ref_2061_, v_msg_2062_, v___y_2063_, v___y_2064_, v___y_2065_, v___y_2066_);
v_res_2068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2068_, 0, _res.v0);
}
lean_dec(v___y_2066_);
lean_dec_ref(v___y_2065_);
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v_ref_2061_);
return v_res_2068_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(lean_object* v_info_2069_, lean_object* v_a_2070_, lean_object* v_____r_2071_, lean_object* v_result_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
uint8_t v___x_2078_; 
v___x_2078_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst(v_info_2069_, v_result_2072_, v_a_2070_);
if (v___x_2078_ == 0)
{
uint8_t v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; uint8_t v_tag_2083_; 
v___x_2079_ = 0;
v___x_2080_ = lean_box(v___x_2079_);
v___x_2081_ = lean_array_push(v_result_2072_, v___x_2080_);
v___x_2082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
v_tag_2083_ = 0;
struct lean_results_1 _res = {v___x_2082_, v_tag_2083_};
return _res;
}
else
{
uint8_t v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; uint8_t v_tag_2088_; 
v___x_2084_ = 5;
v___x_2085_ = lean_box(v___x_2084_);
v___x_2086_ = lean_array_push(v_result_2072_, v___x_2085_);
v___x_2087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
v_tag_2088_ = 0;
struct lean_results_1 _res = {v___x_2087_, v_tag_2088_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0___boxed(lean_object* v_info_2089_, lean_object* v_a_2090_, lean_object* v_____r_2091_, lean_object* v_result_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
lean_object* v_res_2098_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(v_info_2089_, v_a_2090_, v_____r_2091_, v_result_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
v_res_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2098_, 0, _res.v0);
}
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v_a_2090_);
lean_dec_ref(v_info_2089_);
return v_res_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg(lean_object* v_info_2099_, lean_object* v_upperBound_2100_, lean_object* v___x_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_, lean_object* v_b_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_, lean_object* v___y_2108_){
_start:
{
lean_object* v_a_2111_; lean_object* v___y_2117_; uint8_t v___x_2124_; 
v___x_2124_ = lean_nat_dec_lt(v_a_2103_, v_upperBound_2100_);
if (v___x_2124_ == 0)
{
uint8_t v_tag_2125_; 
lean_dec(v_a_2103_);
v_tag_2125_ = 0;
struct lean_results_1 _res = {v_b_2104_, v_tag_2125_};
return _res;
}
else
{
lean_object* v_resultDeps_2126_; uint8_t v___x_2127_; 
v_resultDeps_2126_ = lean_ctor_get(v_info_2099_, 1);
v___x_2127_ = l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(v_resultDeps_2126_, v_a_2103_);
if (v___x_2127_ == 0)
{
lean_object* v___x_2128_; uint8_t v_isProp_2129_; 
v___x_2128_ = lean_array_fget_borrowed(v___x_2101_, v_a_2103_);
v_isProp_2129_ = lean_ctor_get_uint8(v___x_2128_, sizeof(void*)*1 + 2);
if (v_isProp_2129_ == 0)
{
uint8_t v_isInstance_2130_; 
v_isInstance_2130_ = lean_ctor_get_uint8(v___x_2128_, sizeof(void*)*1 + 4);
if (v_isInstance_2130_ == 0)
{
uint8_t v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; 
v___x_2131_ = 2;
v___x_2132_ = lean_box(v___x_2131_);
v___x_2133_ = lean_array_push(v_b_2104_, v___x_2132_);
v_a_2111_ = v___x_2133_;
goto v___jp_2110_;
}
else
{
if (lean_obj_tag(v_a_2102_) == 1)
{
lean_object* v_val_2134_; lean_object* v___x_2135_; uint8_t v___x_2136_; 
v_val_2134_ = lean_ctor_get(v_a_2102_, 0);
v___x_2135_ = lean_array_get_size(v_val_2134_);
v___x_2136_ = lean_nat_dec_lt(v_a_2103_, v___x_2135_);
if (v___x_2136_ == 0)
{
lean_object* v___x_2137_; lean_object* v___x_2138_; 
v___x_2137_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(v_info_2099_, v_a_2103_, v___x_2137_, v_b_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_);
v___x_2138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2138_, 0, _res.v0);
}
v___y_2117_ = v___x_2138_;
goto v___jp_2116_;
}
else
{
lean_object* v___x_2139_; uint8_t v___x_2140_; 
v___x_2139_ = lean_array_fget_borrowed(v_val_2134_, v_a_2103_);
v___x_2140_ = lean_unbox(v___x_2139_);
if (v___x_2140_ == 0)
{
lean_object* v___x_2141_; lean_object* v___x_2142_; 
v___x_2141_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(v_info_2099_, v_a_2103_, v___x_2141_, v_b_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_);
v___x_2142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2142_, 0, _res.v0);
}
v___y_2117_ = v___x_2142_;
goto v___jp_2116_;
}
else
{
uint8_t v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2143_ = 2;
v___x_2144_ = lean_box(v___x_2143_);
v___x_2145_ = lean_array_push(v_b_2104_, v___x_2144_);
v_a_2111_ = v___x_2145_;
goto v___jp_2110_;
}
}
}
else
{
lean_object* v___x_2146_; lean_object* v___x_2147_; 
v___x_2146_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___lam__0(v_info_2099_, v_a_2103_, v___x_2146_, v_b_2104_, v___y_2105_, v___y_2106_, v___y_2107_, v___y_2108_);
v___x_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2147_, 0, _res.v0);
}
v___y_2117_ = v___x_2147_;
goto v___jp_2116_;
}
}
}
else
{
uint8_t v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; 
v___x_2148_ = 3;
v___x_2149_ = lean_box(v___x_2148_);
v___x_2150_ = lean_array_push(v_b_2104_, v___x_2149_);
v_a_2111_ = v___x_2150_;
goto v___jp_2110_;
}
}
else
{
uint8_t v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
v___x_2151_ = 0;
v___x_2152_ = lean_box(v___x_2151_);
v___x_2153_ = lean_array_push(v_b_2104_, v___x_2152_);
v_a_2111_ = v___x_2153_;
goto v___jp_2110_;
}
}
v___jp_2110_:
{
lean_object* v___x_2112_; lean_object* v___x_2113_; 
v___x_2112_ = lean_unsigned_to_nat(1u);
v___x_2113_ = lean_nat_add(v_a_2103_, v___x_2112_);
lean_dec(v_a_2103_);
v_a_2103_ = v___x_2113_;
v_b_2104_ = v_a_2111_;
goto _start;
}
v___jp_2116_:
{
if (lean_ptr_tag(v___y_2117_) == 0)
{
lean_object* v_a_2118_; 
v_a_2118_ = lean_ctor_get(v___y_2117_, 0);
lean_inc(v_a_2118_);
lean_dec_ref_known(v___y_2117_, 1);
if (lean_obj_tag(v_a_2118_) == 0)
{
lean_object* v_a_2119_; uint8_t v_tag_2120_; 
lean_dec(v_a_2103_);
v_a_2119_ = lean_ctor_get(v_a_2118_, 0);
lean_inc(v_a_2119_);
lean_dec_ref_known(v_a_2118_, 1);
v_tag_2120_ = 0;
struct lean_results_1 _res = {v_a_2119_, v_tag_2120_};
return _res;
}
else
{
lean_object* v_a_2121_; 
v_a_2121_ = lean_ctor_get(v_a_2118_, 0);
lean_inc(v_a_2121_);
lean_dec_ref_known(v_a_2118_, 1);
v_a_2111_ = v_a_2121_;
goto v___jp_2110_;
}
}
else
{
lean_object* v_a_2122_; uint8_t v_tag_2123_; 
lean_dec(v_a_2103_);
v_a_2122_ = lean_ctor_get(v___y_2117_, 0);
lean_inc(v_a_2122_);
lean_dec_ref_known(v___y_2117_, 1);
v_tag_2123_ = 1;
struct lean_results_1 _res = {v_a_2122_, v_tag_2123_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg___boxed(lean_object* v_info_2154_, lean_object* v_upperBound_2155_, lean_object* v___x_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_b_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
lean_object* v_res_2165_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg(v_info_2154_, v_upperBound_2155_, v___x_2156_, v_a_2157_, v_a_2158_, v_b_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
v_res_2165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2165_, 0, _res.v0);
}
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v_a_2157_);
lean_dec_ref(v___x_2156_);
lean_dec(v_upperBound_2155_);
lean_dec_ref(v_info_2154_);
return v_res_2165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCongrSimpKinds(lean_object* v_f_2168_, lean_object* v_info_2169_, lean_object* v_a_2170_, lean_object* v_a_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_){
_start:
{
lean_object* v___x_2175_; lean_object* v_result_2176_; lean_object* v___y_2177_; uint8_t v___y_2178_; 
v___x_2175_ = lean_unsigned_to_nat(0u);
v_result_2176_ = ((lean_object*)(l_Lean_Meta_getCongrSimpKinds___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f(v_f_2168_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
v___y_2177_ = _res.v0;
v___y_2178_ = _res.v1;
}
if (v___y_2178_ == 0)
{
lean_object* v_paramInfo_2179_; lean_object* v___x_2180_; lean_object* v___y_2181_; uint8_t v___y_2182_; 
v_paramInfo_2179_ = lean_ctor_get(v_info_2169_, 0);
v___x_2180_ = lean_array_get_size(v_paramInfo_2179_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg(v_info_2169_, v___x_2180_, v_paramInfo_2179_, v___y_2177_, v___x_2175_, v_result_2176_, v_a_2170_, v_a_2171_, v_a_2172_, v_a_2173_);
v___y_2181_ = _res.v0;
v___y_2182_ = _res.v1;
}
lean_dec(v___y_2177_);
if (v___y_2182_ == 0)
{
lean_object* v___x_2183_; uint8_t v_tag_2184_; 
v___x_2183_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies(v_info_2169_, v___y_2181_);
v_tag_2184_ = 0;
struct lean_results_1 _res = {v___x_2183_, v_tag_2184_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2181_, v___y_2182_};
return _res;
}
}
else
{
uint8_t v_tag_2185_; 
v_tag_2185_ = 1;
struct lean_results_1 _res = {v___y_2177_, v_tag_2185_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCongrSimpKinds___boxed(lean_object* v_f_2186_, lean_object* v_info_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKinds(v_f_2186_, v_info_2187_, v_a_2188_, v_a_2189_, v_a_2190_, v_a_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v_a_2191_);
lean_dec_ref(v_a_2190_);
lean_dec(v_a_2189_);
lean_dec_ref(v_a_2188_);
lean_dec_ref(v_info_2187_);
return v_res_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0(lean_object* v_info_2194_, lean_object* v_upperBound_2195_, lean_object* v___x_2196_, lean_object* v_a_2197_, lean_object* v_inst_2198_, lean_object* v_R_2199_, lean_object* v_a_2200_, lean_object* v_b_2201_, lean_object* v_c_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___redArg(v_info_2194_, v_upperBound_2195_, v___x_2196_, v_a_2197_, v_a_2200_, v_b_2201_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0___boxed(lean_object* v_info_2210_, lean_object* v_upperBound_2211_, lean_object* v___x_2212_, lean_object* v_a_2213_, lean_object* v_inst_2214_, lean_object* v_R_2215_, lean_object* v_a_2216_, lean_object* v_b_2217_, lean_object* v_c_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_){
_start:
{
lean_object* v_res_2224_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKinds_spec__0(v_info_2210_, v_upperBound_2211_, v___x_2212_, v_a_2213_, v_inst_2214_, v_R_2215_, v_a_2216_, v_b_2217_, v_c_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_);
v_res_2224_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2224_, 0, _res.v0);
}
lean_dec(v___y_2222_);
lean_dec_ref(v___y_2221_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v_a_2213_);
lean_dec_ref(v___x_2212_);
lean_dec(v_upperBound_2211_);
lean_dec_ref(v_info_2210_);
return v_res_2224_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg(lean_object* v_upperBound_2225_, lean_object* v_info_2226_, lean_object* v___x_2227_, lean_object* v_a_2228_, lean_object* v_b_2229_){
_start:
{
lean_object* v_a_2232_; uint8_t v___x_2237_; 
v___x_2237_ = lean_nat_dec_lt(v_a_2228_, v_upperBound_2225_);
if (v___x_2237_ == 0)
{
uint8_t v_tag_2238_; 
lean_dec(v_a_2228_);
v_tag_2238_ = 0;
struct lean_results_1 _res = {v_b_2229_, v_tag_2238_};
return _res;
}
else
{
lean_object* v_resultDeps_2239_; uint8_t v___x_2240_; 
v_resultDeps_2239_ = lean_ctor_get(v_info_2226_, 1);
v___x_2240_ = l_Array_contains___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies_spec__0(v_resultDeps_2239_, v_a_2228_);
if (v___x_2240_ == 0)
{
lean_object* v___x_2241_; uint8_t v___x_2242_; 
v___x_2241_ = lean_unsigned_to_nat(0u);
v___x_2242_ = lean_nat_dec_eq(v_a_2228_, v___x_2241_);
if (v___x_2242_ == 0)
{
lean_object* v___x_2243_; uint8_t v_isProp_2244_; 
v___x_2243_ = lean_array_fget_borrowed(v___x_2227_, v_a_2228_);
v_isProp_2244_ = lean_ctor_get_uint8(v___x_2243_, sizeof(void*)*1 + 2);
if (v_isProp_2244_ == 0)
{
uint8_t v_isInstance_2245_; 
v_isInstance_2245_ = lean_ctor_get_uint8(v___x_2243_, sizeof(void*)*1 + 4);
if (v_isInstance_2245_ == 0)
{
uint8_t v___x_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; 
v___x_2246_ = 0;
v___x_2247_ = lean_box(v___x_2246_);
v___x_2248_ = lean_array_push(v_b_2229_, v___x_2247_);
v_a_2232_ = v___x_2248_;
goto v___jp_2231_;
}
else
{
uint8_t v___x_2249_; 
v___x_2249_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_shouldUseSubsingletonInst(v_info_2226_, v_b_2229_, v_a_2228_);
if (v___x_2249_ == 0)
{
uint8_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
v___x_2250_ = 0;
v___x_2251_ = lean_box(v___x_2250_);
v___x_2252_ = lean_array_push(v_b_2229_, v___x_2251_);
v_a_2232_ = v___x_2252_;
goto v___jp_2231_;
}
else
{
uint8_t v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2253_ = 5;
v___x_2254_ = lean_box(v___x_2253_);
v___x_2255_ = lean_array_push(v_b_2229_, v___x_2254_);
v_a_2232_ = v___x_2255_;
goto v___jp_2231_;
}
}
}
else
{
uint8_t v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = 3;
v___x_2257_ = lean_box(v___x_2256_);
v___x_2258_ = lean_array_push(v_b_2229_, v___x_2257_);
v_a_2232_ = v___x_2258_;
goto v___jp_2231_;
}
}
else
{
uint8_t v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2259_ = 2;
v___x_2260_ = lean_box(v___x_2259_);
v___x_2261_ = lean_array_push(v_b_2229_, v___x_2260_);
v_a_2232_ = v___x_2261_;
goto v___jp_2231_;
}
}
else
{
uint8_t v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; 
v___x_2262_ = 0;
v___x_2263_ = lean_box(v___x_2262_);
v___x_2264_ = lean_array_push(v_b_2229_, v___x_2263_);
v_a_2232_ = v___x_2264_;
goto v___jp_2231_;
}
}
v___jp_2231_:
{
lean_object* v___x_2233_; lean_object* v___x_2234_; 
v___x_2233_ = lean_unsigned_to_nat(1u);
v___x_2234_ = lean_nat_add(v_a_2228_, v___x_2233_);
lean_dec(v_a_2228_);
v_a_2228_ = v___x_2234_;
v_b_2229_ = v_a_2232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg___boxed(lean_object* v_upperBound_2265_, lean_object* v_info_2266_, lean_object* v___x_2267_, lean_object* v_a_2268_, lean_object* v_b_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_res_2271_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg(v_upperBound_2265_, v_info_2266_, v___x_2267_, v_a_2268_, v_b_2269_);
v_res_2271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2271_, 0, _res.v0);
}
lean_dec_ref(v___x_2267_);
lean_dec_ref(v_info_2266_);
lean_dec(v_upperBound_2265_);
return v_res_2271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getCongrSimpKindsForArgZero(lean_object* v_info_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v_paramInfo_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v_result_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; 
v_paramInfo_2278_ = lean_ctor_get(v_info_2272_, 0);
v___x_2279_ = lean_array_get_size(v_paramInfo_2278_);
v___x_2280_ = lean_unsigned_to_nat(0u);
v_result_2281_ = ((lean_object*)(l_Lean_Meta_getCongrSimpKinds___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg(v___x_2279_, v_info_2272_, v_paramInfo_2278_, v___x_2280_, v_result_2281_);
v___y_2282_ = _res.v0;
v___y_2283_ = _res.v1;
}
if (v___y_2283_ == 0)
{
lean_object* v___x_2284_; uint8_t v_tag_2285_; 
v___x_2284_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_fixKindsForDependencies(v_info_2272_, v___y_2282_);
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___x_2284_, v_tag_2285_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2282_, v___y_2283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getCongrSimpKindsForArgZero___boxed(lean_object* v_info_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_){
_start:
{
lean_object* v_res_2292_; 
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKindsForArgZero(v_info_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_);
v_res_2292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2292_, 0, _res.v0);
}
lean_dec(v_a_2290_);
lean_dec_ref(v_a_2289_);
lean_dec(v_a_2288_);
lean_dec_ref(v_a_2287_);
lean_dec_ref(v_info_2286_);
return v_res_2292_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0(lean_object* v_upperBound_2293_, lean_object* v_info_2294_, lean_object* v___x_2295_, lean_object* v_inst_2296_, lean_object* v_R_2297_, lean_object* v_a_2298_, lean_object* v_b_2299_, lean_object* v_c_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___redArg(v_upperBound_2293_, v_info_2294_, v___x_2295_, v_a_2298_, v_b_2299_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0___boxed(lean_object* v_upperBound_2308_, lean_object* v_info_2309_, lean_object* v___x_2310_, lean_object* v_inst_2311_, lean_object* v_R_2312_, lean_object* v_a_2313_, lean_object* v_b_2314_, lean_object* v_c_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_){
_start:
{
lean_object* v_res_2321_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Meta_getCongrSimpKindsForArgZero_spec__0(v_upperBound_2308_, v_info_2309_, v___x_2310_, v_inst_2311_, v_R_2312_, v_a_2313_, v_b_2314_, v_c_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
v_res_2321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2321_, 0, _res.v0);
}
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
lean_dec_ref(v___x_2310_);
lean_dec_ref(v_info_2309_);
lean_dec(v_upperBound_2308_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorIdx___impl(lean_object* v_x_2322_){
_start:
{
lean_object* v___x_2323_; 
v___x_2323_ = lean_obj_tag_nat(v_x_2322_);
return v___x_2323_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorIdx___impl___boxed(lean_object* v_x_2324_){
_start:
{
lean_object* v_res_2325_; 
v_res_2325_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorIdx___impl(v_x_2324_);
lean_dec_ref(v_x_2324_);
return v_res_2325_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(lean_object* v_t_2326_, lean_object* v_k_2327_){
_start:
{
if (lean_ptr_tag(v_t_2326_) == 0)
{
lean_object* v_fvarId_2328_; lean_object* v___x_2329_; 
v_fvarId_2328_ = lean_ctor_get(v_t_2326_, 0);
lean_inc(v_fvarId_2328_);
lean_dec_ref_known(v_t_2326_, 1);
v___x_2329_ = lean_apply_1(v_k_2327_, v_fvarId_2328_);
return v___x_2329_;
}
else
{
lean_object* v_lhs_2330_; lean_object* v_rhs_2331_; lean_object* v___x_2332_; 
v_lhs_2330_ = lean_ctor_get(v_t_2326_, 0);
lean_inc(v_lhs_2330_);
v_rhs_2331_ = lean_ctor_get(v_t_2326_, 1);
lean_inc(v_rhs_2331_);
lean_dec_ref_known(v_t_2326_, 2);
v___x_2332_ = lean_apply_2(v_k_2327_, v_lhs_2330_, v_rhs_2331_);
return v___x_2332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim(lean_object* v_motive_2333_, lean_object* v_ctorIdx_2334_, lean_object* v_t_2335_, lean_object* v_h_2336_, lean_object* v_k_2337_){
_start:
{
lean_object* v___x_2338_; 
v___x_2338_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(v_t_2335_, v_k_2337_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___boxed(lean_object* v_motive_2339_, lean_object* v_ctorIdx_2340_, lean_object* v_t_2341_, lean_object* v_h_2342_, lean_object* v_k_2343_){
_start:
{
lean_object* v_res_2344_; 
v_res_2344_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim(v_motive_2339_, v_ctorIdx_2340_, v_t_2341_, v_h_2342_, v_k_2343_);
lean_dec(v_ctorIdx_2340_);
return v_res_2344_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_hyp_elim___redArg(lean_object* v_t_2345_, lean_object* v_hyp_2346_){
_start:
{
lean_object* v___x_2347_; 
v___x_2347_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(v_t_2345_, v_hyp_2346_);
return v___x_2347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_hyp_elim(lean_object* v_motive_2348_, lean_object* v_t_2349_, lean_object* v_h_2350_, lean_object* v_hyp_2351_){
_start:
{
lean_object* v___x_2352_; 
v___x_2352_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(v_t_2349_, v_hyp_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_decSubsingleton_elim___redArg(lean_object* v_t_2353_, lean_object* v_decSubsingleton_2354_){
_start:
{
lean_object* v___x_2355_; 
v___x_2355_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(v_t_2353_, v_decSubsingleton_2354_);
return v___x_2355_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_decSubsingleton_elim(lean_object* v_motive_2356_, lean_object* v_t_2357_, lean_object* v_h_2358_, lean_object* v_decSubsingleton_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_EqInfo_ctorElim___redArg(v_t_2357_, v_decSubsingleton_2359_);
return v___x_2360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(lean_object* v_s_2361_, lean_object* v_fvarId_2362_){
_start:
{
lean_object* v___x_2363_; 
v___x_2363_ = l_Lean_Meta_FVarSubst_find_x3f(v_s_2361_, v_fvarId_2362_);
if (lean_obj_tag(v___x_2363_) == 1)
{
lean_object* v_val_2364_; lean_object* v___x_2365_; 
v_val_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_val_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = l_Lean_Expr_fvarId_x21(v_val_2364_);
lean_dec(v_val_2364_);
return v___x_2365_;
}
else
{
lean_dec(v___x_2363_);
lean_inc(v_fvarId_2362_);
return v_fvarId_2362_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId___boxed(lean_object* v_s_2366_, lean_object* v_fvarId_2367_){
_start:
{
lean_object* v_res_2368_; 
v_res_2368_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(v_s_2366_, v_fvarId_2367_);
lean_dec(v_fvarId_2367_);
lean_dec(v_s_2366_);
return v_res_2368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(lean_object* v_mvarId_2369_, lean_object* v_x_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_){
_start:
{
lean_object* v___y_2376_; uint8_t v___y_2377_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2369_, v_x_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
uint8_t v_tag_2378_; 
v_tag_2378_ = 0;
struct lean_results_1 _res = {v___y_2376_, v_tag_2378_};
return _res;
}
else
{
uint8_t v_tag_2379_; 
v_tag_2379_ = 1;
struct lean_results_1 _res = {v___y_2376_, v_tag_2379_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg___boxed(lean_object* v_mvarId_2380_, lean_object* v_x_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_){
_start:
{
lean_object* v_res_2387_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(v_mvarId_2380_, v_x_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_);
v_res_2387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2387_, 0, _res.v0);
}
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
return v_res_2387_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1(lean_object* v_00_u03b1_2388_, lean_object* v_mvarId_2389_, lean_object* v_x_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(v_mvarId_2389_, v_x_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___boxed(lean_object* v_00_u03b1_2398_, lean_object* v_mvarId_2399_, lean_object* v_x_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_){
_start:
{
lean_object* v_res_2406_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1(v_00_u03b1_2398_, v_mvarId_2399_, v_x_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_);
v_res_2406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2406_, 0, _res.v0);
}
lean_dec(v___y_2404_);
lean_dec_ref(v___y_2403_);
lean_dec(v___y_2402_);
lean_dec_ref(v___y_2401_);
return v_res_2406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(lean_object* v_e_2407_, lean_object* v___y_2408_){
_start:
{
uint8_t v___x_2410_; 
v___x_2410_ = l_Lean_Expr_hasMVar(v_e_2407_);
if (v___x_2410_ == 0)
{
uint8_t v_tag_2411_; 
v_tag_2411_ = 0;
struct lean_results_1 _res = {v_e_2407_, v_tag_2411_};
return _res;
}
else
{
lean_object* v___x_2412_; lean_object* v_mctx_2413_; lean_object* v___x_2414_; lean_object* v_fst_2415_; lean_object* v_snd_2416_; lean_object* v___x_2417_; lean_object* v_cache_2418_; lean_object* v_zetaDeltaFVarIds_2419_; lean_object* v_postponed_2420_; lean_object* v_diag_2421_; lean_object* v___x_2423_; uint8_t v_isShared_2424_; uint8_t v_isSharedCheck_2430_; 
v___x_2412_ = lean_st_ref_get(v___y_2408_);
v_mctx_2413_ = lean_ctor_get(v___x_2412_, 0);
lean_inc_ref(v_mctx_2413_);
lean_dec(v___x_2412_);
v___x_2414_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2407_, v_mctx_2413_);
v_fst_2415_ = lean_ctor_get(v___x_2414_, 0);
lean_inc(v_fst_2415_);
v_snd_2416_ = lean_ctor_get(v___x_2414_, 1);
lean_inc(v_snd_2416_);
lean_dec_ref(v___x_2414_);
v___x_2417_ = lean_st_ref_take(v___y_2408_);
v_cache_2418_ = lean_ctor_get(v___x_2417_, 1);
v_zetaDeltaFVarIds_2419_ = lean_ctor_get(v___x_2417_, 2);
v_postponed_2420_ = lean_ctor_get(v___x_2417_, 3);
v_diag_2421_ = lean_ctor_get(v___x_2417_, 4);
v_isSharedCheck_2430_ = !lean_is_exclusive(v___x_2417_);
if (v_isSharedCheck_2430_ == 0)
{
lean_object* v_unused_2431_; 
v_unused_2431_ = lean_ctor_get(v___x_2417_, 0);
lean_dec(v_unused_2431_);
v___x_2423_ = v___x_2417_;
v_isShared_2424_ = v_isSharedCheck_2430_;
goto v_resetjp_2422_;
}
else
{
lean_inc(v_diag_2421_);
lean_inc(v_postponed_2420_);
lean_inc(v_zetaDeltaFVarIds_2419_);
lean_inc(v_cache_2418_);
lean_dec(v___x_2417_);
v___x_2423_ = lean_box(0);
v_isShared_2424_ = v_isSharedCheck_2430_;
goto v_resetjp_2422_;
}
v_resetjp_2422_:
{
lean_object* v___x_2426_; 
if (v_isShared_2424_ == 0)
{
lean_ctor_set(v___x_2423_, 0, v_snd_2416_);
v___x_2426_ = v___x_2423_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v_snd_2416_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_cache_2418_);
lean_ctor_set(v_reuseFailAlloc_2429_, 2, v_zetaDeltaFVarIds_2419_);
lean_ctor_set(v_reuseFailAlloc_2429_, 3, v_postponed_2420_);
lean_ctor_set(v_reuseFailAlloc_2429_, 4, v_diag_2421_);
v___x_2426_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
lean_object* v___x_2427_; uint8_t v_tag_2428_; 
v___x_2427_ = lean_st_ref_put(v___y_2408_, v___x_2426_);
v_tag_2428_ = 0;
struct lean_results_1 _res = {v_fst_2415_, v_tag_2428_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg___boxed(lean_object* v_e_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_){
_start:
{
lean_object* v_res_2435_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(v_e_2432_, v___y_2433_);
v_res_2435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2435_, 0, _res.v0);
}
lean_dec(v___y_2433_);
return v_res_2435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4(lean_object* v_e_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(v_e_2436_, v___y_2438_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___boxed(lean_object* v_e_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_){
_start:
{
lean_object* v_res_2450_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4(v_e_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_);
v_res_2450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2450_, 0, _res.v0);
}
lean_dec(v___y_2448_);
lean_dec_ref(v___y_2447_);
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
return v_res_2450_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8___redArg(lean_object* v_x_2451_, lean_object* v_x_2452_, lean_object* v_x_2453_, lean_object* v_x_2454_){
_start:
{
lean_object* v_ks_2455_; lean_object* v_vs_2456_; lean_object* v___x_2458_; uint8_t v_isShared_2459_; uint8_t v_isSharedCheck_2480_; 
v_ks_2455_ = lean_ctor_get(v_x_2451_, 0);
v_vs_2456_ = lean_ctor_get(v_x_2451_, 1);
v_isSharedCheck_2480_ = !lean_is_exclusive(v_x_2451_);
if (v_isSharedCheck_2480_ == 0)
{
v___x_2458_ = v_x_2451_;
v_isShared_2459_ = v_isSharedCheck_2480_;
goto v_resetjp_2457_;
}
else
{
lean_inc(v_vs_2456_);
lean_inc(v_ks_2455_);
lean_dec(v_x_2451_);
v___x_2458_ = lean_box(0);
v_isShared_2459_ = v_isSharedCheck_2480_;
goto v_resetjp_2457_;
}
v_resetjp_2457_:
{
lean_object* v___x_2460_; uint8_t v___x_2461_; 
v___x_2460_ = lean_array_get_size(v_ks_2455_);
v___x_2461_ = lean_nat_dec_lt(v_x_2452_, v___x_2460_);
if (v___x_2461_ == 0)
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2465_; 
lean_dec(v_x_2452_);
v___x_2462_ = lean_array_push(v_ks_2455_, v_x_2453_);
v___x_2463_ = lean_array_push(v_vs_2456_, v_x_2454_);
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 1, v___x_2463_);
lean_ctor_set(v___x_2458_, 0, v___x_2462_);
v___x_2465_ = v___x_2458_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2466_; 
v_reuseFailAlloc_2466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2466_, 0, v___x_2462_);
lean_ctor_set(v_reuseFailAlloc_2466_, 1, v___x_2463_);
v___x_2465_ = v_reuseFailAlloc_2466_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
return v___x_2465_;
}
}
else
{
lean_object* v_k_x27_2467_; uint8_t v___x_2468_; 
v_k_x27_2467_ = lean_array_fget_borrowed(v_ks_2455_, v_x_2452_);
v___x_2468_ = l_Lean_instBEqMVarId_beq(v_x_2453_, v_k_x27_2467_);
if (v___x_2468_ == 0)
{
lean_object* v___x_2470_; 
if (v_isShared_2459_ == 0)
{
v___x_2470_ = v___x_2458_;
goto v_reusejp_2469_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v_ks_2455_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v_vs_2456_);
v___x_2470_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2469_;
}
v_reusejp_2469_:
{
lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2471_ = lean_unsigned_to_nat(1u);
v___x_2472_ = lean_nat_add(v_x_2452_, v___x_2471_);
lean_dec(v_x_2452_);
v_x_2451_ = v___x_2470_;
v_x_2452_ = v___x_2472_;
goto _start;
}
}
else
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2478_; 
v___x_2475_ = lean_array_fset(v_ks_2455_, v_x_2452_, v_x_2453_);
v___x_2476_ = lean_array_fset(v_vs_2456_, v_x_2452_, v_x_2454_);
lean_dec(v_x_2452_);
if (v_isShared_2459_ == 0)
{
lean_ctor_set(v___x_2458_, 1, v___x_2476_);
lean_ctor_set(v___x_2458_, 0, v___x_2475_);
v___x_2478_ = v___x_2458_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2479_; 
v_reuseFailAlloc_2479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2479_, 0, v___x_2475_);
lean_ctor_set(v_reuseFailAlloc_2479_, 1, v___x_2476_);
v___x_2478_ = v_reuseFailAlloc_2479_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
return v___x_2478_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7___redArg(lean_object* v_n_2481_, lean_object* v_k_2482_, lean_object* v_v_2483_){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = lean_unsigned_to_nat(0u);
v___x_2485_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8___redArg(v_n_2481_, v___x_2484_, v_k_2482_, v_v_2483_);
return v___x_2485_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2486_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(lean_object* v_x_2487_, size_t v_x_2488_, size_t v_x_2489_, lean_object* v_x_2490_, lean_object* v_x_2491_){
_start:
{
if (lean_ptr_tag(v_x_2487_) == 0)
{
lean_object* v_es_2492_; size_t v___x_2493_; size_t v___x_2494_; lean_object* v_j_2495_; lean_object* v___x_2496_; uint8_t v___x_2497_; 
v_es_2492_ = lean_ctor_get(v_x_2487_, 0);
v___x_2493_ = ((size_t)31ULL);
v___x_2494_ = lean_usize_land(v_x_2488_, v___x_2493_);
v_j_2495_ = lean_usize_to_nat(v___x_2494_);
v___x_2496_ = lean_array_get_size(v_es_2492_);
v___x_2497_ = lean_nat_dec_lt(v_j_2495_, v___x_2496_);
if (v___x_2497_ == 0)
{
lean_dec(v_j_2495_);
lean_dec(v_x_2491_);
lean_dec(v_x_2490_);
return v_x_2487_;
}
else
{
lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2537_; 
lean_inc_ref(v_es_2492_);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_x_2487_);
if (v_isSharedCheck_2537_ == 0)
{
lean_object* v_unused_2538_; 
v_unused_2538_ = lean_ctor_get(v_x_2487_, 0);
lean_dec(v_unused_2538_);
v___x_2499_ = v_x_2487_;
v_isShared_2500_ = v_isSharedCheck_2537_;
goto v_resetjp_2498_;
}
else
{
lean_dec(v_x_2487_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2537_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
lean_object* v_xs_2501_; lean_object* v_v_2502_; lean_object* v___x_2503_; lean_object* v_xs_x27_2504_; lean_object* v___y_2506_; 
v_xs_2501_ = lean_ensure_exclusive_array(v_es_2492_);
v_v_2502_ = lean_array_fget_borrowed(v_xs_2501_, v_j_2495_);
v___x_2503_ = lean_box(0);
v_xs_x27_2504_ = lean_array_fset_exclusive_no_dec(v_xs_2501_, v_j_2495_, v___x_2503_);
switch(lean_obj_tag(v_v_2502_))
{
case 0:
{
lean_object* v_key_2511_; lean_object* v_val_2512_; lean_object* v___x_2514_; uint8_t v_isShared_2515_; uint8_t v_isSharedCheck_2522_; 
v_key_2511_ = lean_ctor_get(v_v_2502_, 0);
v_val_2512_ = lean_ctor_get(v_v_2502_, 1);
v_isSharedCheck_2522_ = !lean_is_exclusive(v_v_2502_);
if (v_isSharedCheck_2522_ == 0)
{
v___x_2514_ = v_v_2502_;
v_isShared_2515_ = v_isSharedCheck_2522_;
goto v_resetjp_2513_;
}
else
{
lean_inc(v_val_2512_);
lean_inc(v_key_2511_);
lean_dec(v_v_2502_);
v___x_2514_ = lean_box(0);
v_isShared_2515_ = v_isSharedCheck_2522_;
goto v_resetjp_2513_;
}
v_resetjp_2513_:
{
uint8_t v___x_2516_; 
v___x_2516_ = l_Lean_instBEqMVarId_beq(v_x_2490_, v_key_2511_);
if (v___x_2516_ == 0)
{
lean_object* v___x_2517_; lean_object* v___x_2518_; 
lean_del_object(v___x_2514_);
v___x_2517_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2511_, v_val_2512_, v_x_2490_, v_x_2491_);
v___x_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2517_);
v___y_2506_ = v___x_2518_;
goto v___jp_2505_;
}
else
{
lean_object* v___x_2520_; 
lean_dec(v_val_2512_);
lean_dec(v_key_2511_);
if (v_isShared_2515_ == 0)
{
lean_ctor_set(v___x_2514_, 1, v_x_2491_);
lean_ctor_set(v___x_2514_, 0, v_x_2490_);
v___x_2520_ = v___x_2514_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v_x_2490_);
lean_ctor_set(v_reuseFailAlloc_2521_, 1, v_x_2491_);
v___x_2520_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
v___y_2506_ = v___x_2520_;
goto v___jp_2505_;
}
}
}
}
case 1:
{
lean_object* v_node_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2535_; 
v_node_2523_ = lean_ctor_get(v_v_2502_, 0);
v_isSharedCheck_2535_ = !lean_is_exclusive(v_v_2502_);
if (v_isSharedCheck_2535_ == 0)
{
v___x_2525_ = v_v_2502_;
v_isShared_2526_ = v_isSharedCheck_2535_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_node_2523_);
lean_dec(v_v_2502_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2535_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
size_t v___x_2527_; size_t v___x_2528_; size_t v___x_2529_; size_t v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2533_; 
v___x_2527_ = ((size_t)5ULL);
v___x_2528_ = lean_usize_shift_right(v_x_2488_, v___x_2527_);
v___x_2529_ = ((size_t)1ULL);
v___x_2530_ = lean_usize_add(v_x_2489_, v___x_2529_);
v___x_2531_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(v_node_2523_, v___x_2528_, v___x_2530_, v_x_2490_, v_x_2491_);
if (v_isShared_2526_ == 0)
{
lean_ctor_set(v___x_2525_, 0, v___x_2531_);
v___x_2533_ = v___x_2525_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2534_; 
v_reuseFailAlloc_2534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2534_, 0, v___x_2531_);
v___x_2533_ = v_reuseFailAlloc_2534_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
v___y_2506_ = v___x_2533_;
goto v___jp_2505_;
}
}
}
case 2:
{
lean_object* v___x_2536_; 
v___x_2536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2536_, 0, v_x_2490_);
lean_ctor_set(v___x_2536_, 1, v_x_2491_);
v___y_2506_ = v___x_2536_;
goto v___jp_2505_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2505_:
{
lean_object* v___x_2507_; lean_object* v___x_2509_; 
v___x_2507_ = lean_array_fset(v_xs_x27_2504_, v_j_2495_, v___y_2506_);
lean_dec(v_j_2495_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v___x_2507_);
v___x_2509_ = v___x_2499_;
goto v_reusejp_2508_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v___x_2507_);
v___x_2509_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2508_;
}
v_reusejp_2508_:
{
return v___x_2509_;
}
}
}
}
}
else
{
lean_object* v_ks_2539_; lean_object* v_vs_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2558_; 
v_ks_2539_ = lean_ctor_get(v_x_2487_, 0);
v_vs_2540_ = lean_ctor_get(v_x_2487_, 1);
v_isSharedCheck_2558_ = !lean_is_exclusive(v_x_2487_);
if (v_isSharedCheck_2558_ == 0)
{
v___x_2542_ = v_x_2487_;
v_isShared_2543_ = v_isSharedCheck_2558_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_vs_2540_);
lean_inc(v_ks_2539_);
lean_dec(v_x_2487_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2558_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v___x_2545_; 
if (v_isShared_2543_ == 0)
{
v___x_2545_ = v___x_2542_;
goto v_reusejp_2544_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_ks_2539_);
lean_ctor_set(v_reuseFailAlloc_2557_, 1, v_vs_2540_);
v___x_2545_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2544_;
}
v_reusejp_2544_:
{
lean_object* v_newNode_2546_; size_t v___x_2547_; uint8_t v___x_2548_; 
v_newNode_2546_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7___redArg(v___x_2545_, v_x_2490_, v_x_2491_);
v___x_2547_ = ((size_t)7ULL);
v___x_2548_ = lean_usize_dec_le(v___x_2547_, v_x_2489_);
if (v___x_2548_ == 0)
{
lean_object* v___x_2549_; lean_object* v___x_2550_; uint8_t v___x_2551_; 
v___x_2549_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2546_);
v___x_2550_ = lean_unsigned_to_nat(4u);
v___x_2551_ = lean_nat_dec_lt(v___x_2549_, v___x_2550_);
lean_dec(v___x_2549_);
if (v___x_2551_ == 0)
{
lean_object* v_ks_2552_; lean_object* v_vs_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; 
v_ks_2552_ = lean_ctor_get(v_newNode_2546_, 0);
lean_inc_ref(v_ks_2552_);
v_vs_2553_ = lean_ctor_get(v_newNode_2546_, 1);
lean_inc_ref(v_vs_2553_);
lean_dec_ref(v_newNode_2546_);
v___x_2554_ = lean_unsigned_to_nat(0u);
v___x_2555_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___closed__0);
v___x_2556_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg(v_x_2489_, v_ks_2552_, v_vs_2553_, v___x_2554_, v___x_2555_);
lean_dec_ref(v_vs_2553_);
lean_dec_ref(v_ks_2552_);
return v___x_2556_;
}
else
{
return v_newNode_2546_;
}
}
else
{
return v_newNode_2546_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg(size_t v_depth_2559_, lean_object* v_keys_2560_, lean_object* v_vals_2561_, lean_object* v_i_2562_, lean_object* v_entries_2563_){
_start:
{
lean_object* v___x_2564_; uint8_t v___x_2565_; 
v___x_2564_ = lean_array_get_size(v_keys_2560_);
v___x_2565_ = lean_nat_dec_lt(v_i_2562_, v___x_2564_);
if (v___x_2565_ == 0)
{
lean_dec(v_i_2562_);
return v_entries_2563_;
}
else
{
lean_object* v_k_2566_; lean_object* v_v_2567_; uint64_t v___x_2568_; size_t v_h_2569_; size_t v___x_2570_; lean_object* v___x_2571_; size_t v___x_2572_; size_t v___x_2573_; size_t v___x_2574_; size_t v_h_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; 
v_k_2566_ = lean_array_fget_borrowed(v_keys_2560_, v_i_2562_);
v_v_2567_ = lean_array_fget_borrowed(v_vals_2561_, v_i_2562_);
v___x_2568_ = l_Lean_instHashableMVarId_hash(v_k_2566_);
v_h_2569_ = lean_uint64_to_usize(v___x_2568_);
v___x_2570_ = ((size_t)5ULL);
v___x_2571_ = lean_unsigned_to_nat(1u);
v___x_2572_ = ((size_t)1ULL);
v___x_2573_ = lean_usize_sub(v_depth_2559_, v___x_2572_);
v___x_2574_ = lean_usize_mul(v___x_2570_, v___x_2573_);
v_h_2575_ = lean_usize_shift_right(v_h_2569_, v___x_2574_);
v___x_2576_ = lean_nat_add(v_i_2562_, v___x_2571_);
lean_dec(v_i_2562_);
lean_inc(v_v_2567_);
lean_inc(v_k_2566_);
v___x_2577_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(v_entries_2563_, v_h_2575_, v_depth_2559_, v_k_2566_, v_v_2567_);
v_i_2562_ = v___x_2576_;
v_entries_2563_ = v___x_2577_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_depth_2579_, lean_object* v_keys_2580_, lean_object* v_vals_2581_, lean_object* v_i_2582_, lean_object* v_entries_2583_){
_start:
{
size_t v_depth_boxed_2584_; lean_object* v_res_2585_; 
v_depth_boxed_2584_ = lean_unbox_usize(v_depth_2579_);
lean_dec(v_depth_2579_);
v_res_2585_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg(v_depth_boxed_2584_, v_keys_2580_, v_vals_2581_, v_i_2582_, v_entries_2583_);
lean_dec_ref(v_vals_2581_);
lean_dec_ref(v_keys_2580_);
return v_res_2585_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg___boxed(lean_object* v_x_2586_, lean_object* v_x_2587_, lean_object* v_x_2588_, lean_object* v_x_2589_, lean_object* v_x_2590_){
_start:
{
size_t v_x_3128__boxed_2591_; size_t v_x_3129__boxed_2592_; lean_object* v_res_2593_; 
v_x_3128__boxed_2591_ = lean_unbox_usize(v_x_2587_);
lean_dec(v_x_2587_);
v_x_3129__boxed_2592_ = lean_unbox_usize(v_x_2588_);
lean_dec(v_x_2588_);
v_res_2593_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(v_x_2586_, v_x_3128__boxed_2591_, v_x_3129__boxed_2592_, v_x_2589_, v_x_2590_);
return v_res_2593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4___redArg(lean_object* v_x_2594_, lean_object* v_x_2595_, lean_object* v_x_2596_){
_start:
{
uint64_t v___x_2597_; size_t v___x_2598_; size_t v___x_2599_; lean_object* v___x_2600_; 
v___x_2597_ = l_Lean_instHashableMVarId_hash(v_x_2595_);
v___x_2598_ = lean_uint64_to_usize(v___x_2597_);
v___x_2599_ = ((size_t)1ULL);
v___x_2600_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(v_x_2594_, v___x_2598_, v___x_2599_, v_x_2595_, v_x_2596_);
return v___x_2600_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg(lean_object* v_mvarId_2601_, lean_object* v_val_2602_, lean_object* v___y_2603_){
_start:
{
lean_object* v___x_2605_; lean_object* v_mctx_2606_; lean_object* v_cache_2607_; lean_object* v_zetaDeltaFVarIds_2608_; lean_object* v_postponed_2609_; lean_object* v_diag_2610_; lean_object* v___x_2612_; uint8_t v_isShared_2613_; uint8_t v_isSharedCheck_2639_; 
v___x_2605_ = lean_st_ref_take(v___y_2603_);
v_mctx_2606_ = lean_ctor_get(v___x_2605_, 0);
v_cache_2607_ = lean_ctor_get(v___x_2605_, 1);
v_zetaDeltaFVarIds_2608_ = lean_ctor_get(v___x_2605_, 2);
v_postponed_2609_ = lean_ctor_get(v___x_2605_, 3);
v_diag_2610_ = lean_ctor_get(v___x_2605_, 4);
v_isSharedCheck_2639_ = !lean_is_exclusive(v___x_2605_);
if (v_isSharedCheck_2639_ == 0)
{
v___x_2612_ = v___x_2605_;
v_isShared_2613_ = v_isSharedCheck_2639_;
goto v_resetjp_2611_;
}
else
{
lean_inc(v_diag_2610_);
lean_inc(v_postponed_2609_);
lean_inc(v_zetaDeltaFVarIds_2608_);
lean_inc(v_cache_2607_);
lean_inc(v_mctx_2606_);
lean_dec(v___x_2605_);
v___x_2612_ = lean_box(0);
v_isShared_2613_ = v_isSharedCheck_2639_;
goto v_resetjp_2611_;
}
v_resetjp_2611_:
{
lean_object* v_depth_2614_; lean_object* v_levelAssignDepth_2615_; lean_object* v_lmvarCounter_2616_; lean_object* v_mvarCounter_2617_; lean_object* v_lDecls_2618_; lean_object* v_decls_2619_; lean_object* v_userNames_2620_; lean_object* v_lAssignment_2621_; lean_object* v_eAssignment_2622_; lean_object* v_dAssignment_2623_; lean_object* v_instanceTypedMVars_2624_; lean_object* v___x_2626_; uint8_t v_isShared_2627_; uint8_t v_isSharedCheck_2638_; 
v_depth_2614_ = lean_ctor_get(v_mctx_2606_, 0);
v_levelAssignDepth_2615_ = lean_ctor_get(v_mctx_2606_, 1);
v_lmvarCounter_2616_ = lean_ctor_get(v_mctx_2606_, 2);
v_mvarCounter_2617_ = lean_ctor_get(v_mctx_2606_, 3);
v_lDecls_2618_ = lean_ctor_get(v_mctx_2606_, 4);
v_decls_2619_ = lean_ctor_get(v_mctx_2606_, 5);
v_userNames_2620_ = lean_ctor_get(v_mctx_2606_, 6);
v_lAssignment_2621_ = lean_ctor_get(v_mctx_2606_, 7);
v_eAssignment_2622_ = lean_ctor_get(v_mctx_2606_, 8);
v_dAssignment_2623_ = lean_ctor_get(v_mctx_2606_, 9);
v_instanceTypedMVars_2624_ = lean_ctor_get(v_mctx_2606_, 10);
v_isSharedCheck_2638_ = !lean_is_exclusive(v_mctx_2606_);
if (v_isSharedCheck_2638_ == 0)
{
v___x_2626_ = v_mctx_2606_;
v_isShared_2627_ = v_isSharedCheck_2638_;
goto v_resetjp_2625_;
}
else
{
lean_inc(v_instanceTypedMVars_2624_);
lean_inc(v_dAssignment_2623_);
lean_inc(v_eAssignment_2622_);
lean_inc(v_lAssignment_2621_);
lean_inc(v_userNames_2620_);
lean_inc(v_decls_2619_);
lean_inc(v_lDecls_2618_);
lean_inc(v_mvarCounter_2617_);
lean_inc(v_lmvarCounter_2616_);
lean_inc(v_levelAssignDepth_2615_);
lean_inc(v_depth_2614_);
lean_dec(v_mctx_2606_);
v___x_2626_ = lean_box(0);
v_isShared_2627_ = v_isSharedCheck_2638_;
goto v_resetjp_2625_;
}
v_resetjp_2625_:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2631_; 
v___x_2628_ = lean_box(0);
v___x_2629_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4___redArg(v_eAssignment_2622_, v_mvarId_2601_, v_val_2602_);
if (v_isShared_2627_ == 0)
{
lean_ctor_set(v___x_2626_, 8, v___x_2629_);
v___x_2631_ = v___x_2626_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2637_; 
v_reuseFailAlloc_2637_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2637_, 0, v_depth_2614_);
lean_ctor_set(v_reuseFailAlloc_2637_, 1, v_levelAssignDepth_2615_);
lean_ctor_set(v_reuseFailAlloc_2637_, 2, v_lmvarCounter_2616_);
lean_ctor_set(v_reuseFailAlloc_2637_, 3, v_mvarCounter_2617_);
lean_ctor_set(v_reuseFailAlloc_2637_, 4, v_lDecls_2618_);
lean_ctor_set(v_reuseFailAlloc_2637_, 5, v_decls_2619_);
lean_ctor_set(v_reuseFailAlloc_2637_, 6, v_userNames_2620_);
lean_ctor_set(v_reuseFailAlloc_2637_, 7, v_lAssignment_2621_);
lean_ctor_set(v_reuseFailAlloc_2637_, 8, v___x_2629_);
lean_ctor_set(v_reuseFailAlloc_2637_, 9, v_dAssignment_2623_);
lean_ctor_set(v_reuseFailAlloc_2637_, 10, v_instanceTypedMVars_2624_);
v___x_2631_ = v_reuseFailAlloc_2637_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
lean_object* v___x_2633_; 
if (v_isShared_2613_ == 0)
{
lean_ctor_set(v___x_2612_, 0, v___x_2631_);
v___x_2633_ = v___x_2612_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2636_; 
v_reuseFailAlloc_2636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2636_, 0, v___x_2631_);
lean_ctor_set(v_reuseFailAlloc_2636_, 1, v_cache_2607_);
lean_ctor_set(v_reuseFailAlloc_2636_, 2, v_zetaDeltaFVarIds_2608_);
lean_ctor_set(v_reuseFailAlloc_2636_, 3, v_postponed_2609_);
lean_ctor_set(v_reuseFailAlloc_2636_, 4, v_diag_2610_);
v___x_2633_ = v_reuseFailAlloc_2636_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_object* v___x_2634_; uint8_t v_tag_2635_; 
v___x_2634_ = lean_st_ref_put(v___y_2603_, v___x_2633_);
v_tag_2635_ = 0;
struct lean_results_1 _res = {v___x_2628_, v_tag_2635_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg___boxed(lean_object* v_mvarId_2640_, lean_object* v_val_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v_res_2644_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg(v_mvarId_2640_, v_val_2641_, v___y_2642_);
v_res_2644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2644_, 0, _res.v0);
}
lean_dec(v___y_2642_);
return v_res_2644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2(lean_object* v___x_2653_, lean_object* v_as_2654_, size_t v_sz_2655_, size_t v_i_2656_, lean_object* v_b_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_){
_start:
{
lean_object* v_a_2664_; uint8_t v___x_2669_; 
v___x_2669_ = lean_usize_dec_lt(v_i_2656_, v_sz_2655_);
if (v___x_2669_ == 0)
{
uint8_t v_tag_2670_; 
v_tag_2670_ = 0;
struct lean_results_1 _res = {v_b_2657_, v_tag_2670_};
return _res;
}
else
{
lean_object* v_fst_2671_; lean_object* v_snd_2672_; lean_object* v___x_2673_; uint8_t v___x_2674_; lean_object* v_a_2675_; 
v_fst_2671_ = lean_ctor_get(v_b_2657_, 0);
lean_inc(v_fst_2671_);
v_snd_2672_ = lean_ctor_get(v_b_2657_, 1);
lean_inc(v_snd_2672_);
lean_dec_ref(v_b_2657_);
v___x_2673_ = lean_unsigned_to_nat(0u);
v___x_2674_ = lean_nat_dec_eq(v___x_2653_, v___x_2673_);
v_a_2675_ = lean_array_uget_borrowed(v_as_2654_, v_i_2656_);
if (lean_obj_tag(v_a_2675_) == 0)
{
lean_object* v_fvarId_2676_; lean_object* v___x_2677_; lean_object* v___y_2678_; uint8_t v___y_2679_; 
v_fvarId_2676_ = lean_ctor_get(v_a_2675_, 0);
v___x_2677_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(v_snd_2672_, v_fvarId_2676_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_fst_2671_, v___x_2677_, v___x_2669_, v_snd_2672_, v___x_2669_, v___x_2674_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
lean_object* v_fst_2680_; lean_object* v_snd_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2688_; 
v_fst_2680_ = lean_ctor_get(v___y_2678_, 0);
v_snd_2681_ = lean_ctor_get(v___y_2678_, 1);
v_isSharedCheck_2688_ = !lean_is_exclusive(v___y_2678_);
if (v_isSharedCheck_2688_ == 0)
{
v___x_2683_ = v___y_2678_;
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_snd_2681_);
lean_inc(v_fst_2680_);
lean_dec(v___y_2678_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2686_; 
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 1, v_fst_2680_);
lean_ctor_set(v___x_2683_, 0, v_snd_2681_);
v___x_2686_ = v___x_2683_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_snd_2681_);
lean_ctor_set(v_reuseFailAlloc_2687_, 1, v_fst_2680_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
v_a_2664_ = v___x_2686_;
goto v___jp_2663_;
}
}
}
else
{
uint8_t v_tag_2689_; 
v_tag_2689_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2689_};
return _res;
}
}
else
{
lean_object* v_lhs_2690_; lean_object* v_rhs_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___y_2697_; uint8_t v___y_2698_; 
v_lhs_2690_ = lean_ctor_get(v_a_2675_, 0);
v_rhs_2691_ = lean_ctor_get(v_a_2675_, 1);
v___x_2692_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(v_snd_2672_, v_lhs_2690_);
v___x_2693_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(v_snd_2672_, v_rhs_2691_);
v___x_2694_ = l_Lean_mkFVar(v___x_2692_);
v___x_2695_ = l_Lean_mkFVar(v___x_2693_);
lean_inc_ref(v___x_2695_);
lean_inc_ref(v___x_2694_);
v___x_2696_ = lean_alloc_closure((void*)(l_Lean_Meta_mkEq___boxed), 7, 2);
lean_closure_set(v___x_2696_, 0, v___x_2694_);
lean_closure_set(v___x_2696_, 1, v___x_2695_);
lean_inc(v_fst_2671_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(v_fst_2671_, v___x_2696_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2697_ = _res.v0;
v___y_2698_ = _res.v1;
}
if (v___y_2698_ == 0)
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___y_2705_; uint8_t v___y_2706_; 
v___x_2699_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2));
v___x_2700_ = lean_unsigned_to_nat(2u);
v___x_2701_ = lean_mk_empty_array_with_capacity(v___x_2700_);
v___x_2702_ = lean_array_push(v___x_2701_, v___x_2694_);
v___x_2703_ = lean_array_push(v___x_2702_, v___x_2695_);
v___x_2704_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAppM___boxed), 7, 2);
lean_closure_set(v___x_2704_, 0, v___x_2699_);
lean_closure_set(v___x_2704_, 1, v___x_2703_);
lean_inc(v_fst_2671_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__1___redArg(v_fst_2671_, v___x_2704_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2705_ = _res.v0;
v___y_2706_ = _res.v1;
}
if (v___y_2706_ == 0)
{
lean_object* v___x_2707_; lean_object* v___y_2708_; uint8_t v___y_2709_; 
v___x_2707_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__4));
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_fst_2671_, v___x_2707_, v___y_2697_, v___y_2705_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2708_ = _res.v0;
v___y_2709_ = _res.v1;
}
if (v___y_2709_ == 0)
{
lean_object* v___y_2710_; uint8_t v___y_2711_; 
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_2708_, v___x_2674_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2710_ = _res.v0;
v___y_2711_ = _res.v1;
}
if (v___y_2711_ == 0)
{
lean_object* v_fst_2712_; lean_object* v_snd_2713_; lean_object* v___y_2714_; uint8_t v___y_2715_; 
v_fst_2712_ = lean_ctor_get(v___y_2710_, 0);
lean_inc(v_fst_2712_);
v_snd_2713_ = lean_ctor_get(v___y_2710_, 1);
lean_inc(v_snd_2713_);
lean_dec(v___y_2710_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_snd_2713_, v_fst_2712_, v___x_2669_, v_snd_2672_, v___x_2669_, v___x_2674_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_);
v___y_2714_ = _res.v0;
v___y_2715_ = _res.v1;
}
if (v___y_2715_ == 0)
{
lean_object* v_fst_2716_; lean_object* v_snd_2717_; lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2724_; 
v_fst_2716_ = lean_ctor_get(v___y_2714_, 0);
v_snd_2717_ = lean_ctor_get(v___y_2714_, 1);
v_isSharedCheck_2724_ = !lean_is_exclusive(v___y_2714_);
if (v_isSharedCheck_2724_ == 0)
{
v___x_2719_ = v___y_2714_;
v_isShared_2720_ = v_isSharedCheck_2724_;
goto v_resetjp_2718_;
}
else
{
lean_inc(v_snd_2717_);
lean_inc(v_fst_2716_);
lean_dec(v___y_2714_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2724_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
lean_object* v___x_2722_; 
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 1, v_fst_2716_);
lean_ctor_set(v___x_2719_, 0, v_snd_2717_);
v___x_2722_ = v___x_2719_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_snd_2717_);
lean_ctor_set(v_reuseFailAlloc_2723_, 1, v_fst_2716_);
v___x_2722_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
v_a_2664_ = v___x_2722_;
goto v___jp_2663_;
}
}
}
else
{
uint8_t v_tag_2725_; 
v_tag_2725_ = 1;
struct lean_results_1 _res = {v___y_2714_, v_tag_2725_};
return _res;
}
}
else
{
uint8_t v_tag_2726_; 
lean_dec(v_snd_2672_);
v_tag_2726_ = 1;
struct lean_results_1 _res = {v___y_2710_, v_tag_2726_};
return _res;
}
}
else
{
uint8_t v_tag_2727_; 
lean_dec(v_snd_2672_);
v_tag_2727_ = 1;
struct lean_results_1 _res = {v___y_2708_, v_tag_2727_};
return _res;
}
}
else
{
uint8_t v_tag_2728_; 
lean_dec(v___y_2697_);
lean_dec(v_snd_2672_);
lean_dec(v_fst_2671_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2705_, v_tag_2728_};
return _res;
}
}
else
{
uint8_t v_tag_2729_; 
lean_dec_ref(v___x_2695_);
lean_dec_ref(v___x_2694_);
lean_dec(v_snd_2672_);
lean_dec(v_fst_2671_);
v_tag_2729_ = 1;
struct lean_results_1 _res = {v___y_2697_, v_tag_2729_};
return _res;
}
}
}
v___jp_2663_:
{
size_t v___x_2665_; size_t v___x_2666_; 
v___x_2665_ = ((size_t)1ULL);
v___x_2666_ = lean_usize_add(v_i_2656_, v___x_2665_);
v_i_2656_ = v___x_2666_;
v_b_2657_ = v_a_2664_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___boxed(lean_object* v___x_2730_, lean_object* v_as_2731_, lean_object* v_sz_2732_, lean_object* v_i_2733_, lean_object* v_b_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_){
_start:
{
size_t v_sz_boxed_2740_; size_t v_i_boxed_2741_; lean_object* v_res_2742_; 
v_sz_boxed_2740_ = lean_unbox_usize(v_sz_2732_);
lean_dec(v_sz_2732_);
v_i_boxed_2741_ = lean_unbox_usize(v_i_2733_);
lean_dec(v_i_2733_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2(v___x_2730_, v_as_2731_, v_sz_boxed_2740_, v_i_boxed_2741_, v_b_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_);
v_res_2742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2742_, 0, _res.v0);
}
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
lean_dec_ref(v_as_2731_);
lean_dec(v___x_2730_);
return v_res_2742_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0(lean_object* v_eqs_2743_, lean_object* v_as_2744_, size_t v_i_2745_, size_t v_stop_2746_, lean_object* v_b_2747_){
_start:
{
lean_object* v___y_2749_; uint8_t v___x_2753_; 
v___x_2753_ = lean_usize_dec_eq(v_i_2745_, v_stop_2746_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2754_ = lean_box(0);
v___x_2755_ = lean_array_uget_borrowed(v_as_2744_, v_i_2745_);
v___x_2756_ = lean_array_get_borrowed(v___x_2754_, v_eqs_2743_, v___x_2755_);
if (!lean_is_scalar(v___x_2756_))
{
lean_object* v_val_2757_; lean_object* v___x_2758_; 
v_val_2757_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_val_2757_);
v___x_2758_ = lean_array_push(v_b_2747_, v_val_2757_);
v___y_2749_ = v___x_2758_;
goto v___jp_2748_;
}
else
{
v___y_2749_ = v_b_2747_;
goto v___jp_2748_;
}
}
else
{
return v_b_2747_;
}
v___jp_2748_:
{
size_t v___x_2750_; size_t v___x_2751_; 
v___x_2750_ = ((size_t)1ULL);
v___x_2751_ = lean_usize_add(v_i_2745_, v___x_2750_);
v_i_2745_ = v___x_2751_;
v_b_2747_ = v___y_2749_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0___boxed(lean_object* v_eqs_2759_, lean_object* v_as_2760_, lean_object* v_i_2761_, lean_object* v_stop_2762_, lean_object* v_b_2763_){
_start:
{
size_t v_i_boxed_2764_; size_t v_stop_boxed_2765_; lean_object* v_res_2766_; 
v_i_boxed_2764_ = lean_unbox_usize(v_i_2761_);
lean_dec(v_i_2761_);
v_stop_boxed_2765_ = lean_unbox_usize(v_stop_2762_);
lean_dec(v_stop_2762_);
v_res_2766_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0(v_eqs_2759_, v_as_2760_, v_i_boxed_2764_, v_stop_boxed_2765_, v_b_2763_);
lean_dec_ref(v_as_2760_);
lean_dec_ref(v_eqs_2759_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0(lean_object* v_eqs_2769_, lean_object* v_as_2770_, lean_object* v_start_2771_, lean_object* v_stop_2772_){
_start:
{
lean_object* v___x_2773_; uint8_t v___x_2774_; 
v___x_2773_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___closed__0));
v___x_2774_ = lean_nat_dec_lt(v_start_2771_, v_stop_2772_);
if (v___x_2774_ == 0)
{
return v___x_2773_;
}
else
{
lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = lean_array_get_size(v_as_2770_);
v___x_2776_ = lean_nat_dec_le(v_stop_2772_, v___x_2775_);
if (v___x_2776_ == 0)
{
uint8_t v___x_2777_; 
v___x_2777_ = lean_nat_dec_lt(v_start_2771_, v___x_2775_);
if (v___x_2777_ == 0)
{
return v___x_2773_;
}
else
{
size_t v___x_2778_; size_t v___x_2779_; lean_object* v___x_2780_; 
v___x_2778_ = lean_usize_of_nat(v_start_2771_);
v___x_2779_ = lean_usize_of_nat(v___x_2775_);
v___x_2780_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0(v_eqs_2769_, v_as_2770_, v___x_2778_, v___x_2779_, v___x_2773_);
return v___x_2780_;
}
}
else
{
size_t v___x_2781_; size_t v___x_2782_; lean_object* v___x_2783_; 
v___x_2781_ = lean_usize_of_nat(v_start_2771_);
v___x_2782_ = lean_usize_of_nat(v_stop_2772_);
v___x_2783_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0_spec__0(v_eqs_2769_, v_as_2770_, v___x_2781_, v___x_2782_, v___x_2773_);
return v___x_2783_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0___boxed(lean_object* v_eqs_2784_, lean_object* v_as_2785_, lean_object* v_start_2786_, lean_object* v_stop_2787_){
_start:
{
lean_object* v_res_2788_; 
v_res_2788_ = l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0(v_eqs_2784_, v_as_2785_, v_start_2786_, v_stop_2787_);
lean_dec(v_stop_2787_);
lean_dec(v_start_2786_);
lean_dec_ref(v_as_2785_);
lean_dec_ref(v_eqs_2784_);
return v_res_2788_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast(lean_object* v_fvarId_2789_, lean_object* v_type_2790_, lean_object* v_deps_2791_, lean_object* v_eqs_2792_, lean_object* v_a_2793_, lean_object* v_a_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_){
_start:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v_eqs_2800_; lean_object* v___x_2801_; uint8_t v___x_2802_; 
v___x_2798_ = lean_unsigned_to_nat(0u);
v___x_2799_ = lean_array_get_size(v_deps_2791_);
v_eqs_2800_ = l_Array_filterMapM___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__0(v_eqs_2792_, v_deps_2791_, v___x_2798_, v___x_2799_);
v___x_2801_ = lean_array_get_size(v_eqs_2800_);
v___x_2802_ = lean_nat_dec_eq(v___x_2801_, v___x_2798_);
if (v___x_2802_ == 0)
{
lean_object* v___x_2803_; uint8_t v___x_2804_; lean_object* v___x_2805_; lean_object* v___y_2806_; uint8_t v___y_2807_; 
v___x_2803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2803_, 0, v_type_2790_);
v___x_2804_ = 0;
v___x_2805_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2803_, v___x_2804_, v___x_2805_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
v___y_2806_ = _res.v0;
v___y_2807_ = _res.v1;
}
if (v___y_2807_ == 0)
{
lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; size_t v_sz_2811_; size_t v___x_2812_; lean_object* v___y_2813_; uint8_t v___y_2814_; 
v___x_2808_ = l_Lean_Expr_mvarId_x21(v___y_2806_);
v___x_2809_ = lean_box(0);
v___x_2810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2810_, 0, v___x_2808_);
lean_ctor_set(v___x_2810_, 1, v___x_2809_);
v_sz_2811_ = lean_array_size(v_eqs_2800_);
v___x_2812_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2(v___x_2801_, v_eqs_2800_, v_sz_2811_, v___x_2812_, v___x_2810_, v_a_2793_, v_a_2794_, v_a_2795_, v_a_2796_);
v___y_2813_ = _res.v0;
v___y_2814_ = _res.v1;
}
lean_dec_ref(v_eqs_2800_);
if (v___y_2814_ == 0)
{
lean_object* v_fst_2815_; lean_object* v_snd_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; lean_object* v___y_2819_; uint8_t v___y_2820_; 
v_fst_2815_ = lean_ctor_get(v___y_2813_, 0);
lean_inc(v_fst_2815_);
v_snd_2816_ = lean_ctor_get(v___y_2813_, 1);
lean_inc(v_snd_2816_);
lean_dec(v___y_2813_);
v___x_2817_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_getFVarId(v_snd_2816_, v_fvarId_2789_);
lean_dec(v_fvarId_2789_);
lean_dec(v_snd_2816_);
v___x_2818_ = l_Lean_mkFVar(v___x_2817_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg(v_fst_2815_, v___x_2818_, v_a_2794_);
v___y_2819_ = _res.v0;
v___y_2820_ = _res.v1;
}
lean_dec(v___y_2819_);
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(v___y_2806_, v_a_2794_);
}
else
{
uint8_t v_tag_2823_; 
lean_dec(v___y_2806_);
lean_dec(v_fvarId_2789_);
v_tag_2823_ = 1;
struct lean_results_1 _res = {v___y_2813_, v_tag_2823_};
return _res;
}
}
else
{
lean_dec_ref(v_eqs_2800_);
lean_dec(v_fvarId_2789_);
struct lean_results_1 _res = {v___y_2806_, v___y_2807_};
return _res;
}
}
else
{
lean_object* v___x_2824_; uint8_t v_tag_2825_; 
lean_dec_ref(v_eqs_2800_);
lean_dec_ref(v_type_2790_);
v___x_2824_ = l_Lean_mkFVar(v_fvarId_2789_);
v_tag_2825_ = 0;
struct lean_results_1 _res = {v___x_2824_, v_tag_2825_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast___boxed(lean_object* v_fvarId_2826_, lean_object* v_type_2827_, lean_object* v_deps_2828_, lean_object* v_eqs_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_){
_start:
{
lean_object* v_res_2835_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast(v_fvarId_2826_, v_type_2827_, v_deps_2828_, v_eqs_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_);
v_res_2835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2835_, 0, _res.v0);
}
lean_dec(v_a_2833_);
lean_dec_ref(v_a_2832_);
lean_dec(v_a_2831_);
lean_dec_ref(v_a_2830_);
lean_dec_ref(v_eqs_2829_);
lean_dec_ref(v_deps_2828_);
return v_res_2835_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3(lean_object* v_mvarId_2836_, lean_object* v_val_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___redArg(v_mvarId_2836_, v_val_2837_, v___y_2839_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3___boxed(lean_object* v_mvarId_2845_, lean_object* v_val_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_){
_start:
{
lean_object* v_res_2852_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3(v_mvarId_2845_, v_val_2846_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_);
v_res_2852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2852_, 0, _res.v0);
}
lean_dec(v___y_2850_);
lean_dec_ref(v___y_2849_);
lean_dec(v___y_2848_);
lean_dec_ref(v___y_2847_);
return v_res_2852_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4(lean_object* v_00_u03b2_2853_, lean_object* v_x_2854_, lean_object* v_x_2855_, lean_object* v_x_2856_){
_start:
{
lean_object* v___x_2857_; 
v___x_2857_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4___redArg(v_x_2854_, v_x_2855_, v_x_2856_);
return v___x_2857_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6(lean_object* v_00_u03b2_2858_, lean_object* v_x_2859_, size_t v_x_2860_, size_t v_x_2861_, lean_object* v_x_2862_, lean_object* v_x_2863_){
_start:
{
lean_object* v___x_2864_; 
v___x_2864_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___redArg(v_x_2859_, v_x_2860_, v_x_2861_, v_x_2862_, v_x_2863_);
return v___x_2864_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6___boxed(lean_object* v_00_u03b2_2865_, lean_object* v_x_2866_, lean_object* v_x_2867_, lean_object* v_x_2868_, lean_object* v_x_2869_, lean_object* v_x_2870_){
_start:
{
size_t v_x_3672__boxed_2871_; size_t v_x_3673__boxed_2872_; lean_object* v_res_2873_; 
v_x_3672__boxed_2871_ = lean_unbox_usize(v_x_2867_);
lean_dec(v_x_2867_);
v_x_3673__boxed_2872_ = lean_unbox_usize(v_x_2868_);
lean_dec(v_x_2868_);
v_res_2873_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6(v_00_u03b2_2865_, v_x_2866_, v_x_3672__boxed_2871_, v_x_3673__boxed_2872_, v_x_2869_, v_x_2870_);
return v_res_2873_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7(lean_object* v_00_u03b2_2874_, lean_object* v_n_2875_, lean_object* v_k_2876_, lean_object* v_v_2877_){
_start:
{
lean_object* v___x_2878_; 
v___x_2878_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7___redArg(v_n_2875_, v_k_2876_, v_v_2877_);
return v___x_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8(lean_object* v_00_u03b2_2879_, size_t v_depth_2880_, lean_object* v_keys_2881_, lean_object* v_vals_2882_, lean_object* v_heq_2883_, lean_object* v_i_2884_, lean_object* v_entries_2885_){
_start:
{
lean_object* v___x_2886_; 
v___x_2886_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___redArg(v_depth_2880_, v_keys_2881_, v_vals_2882_, v_i_2884_, v_entries_2885_);
return v___x_2886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b2_2887_, lean_object* v_depth_2888_, lean_object* v_keys_2889_, lean_object* v_vals_2890_, lean_object* v_heq_2891_, lean_object* v_i_2892_, lean_object* v_entries_2893_){
_start:
{
size_t v_depth_boxed_2894_; lean_object* v_res_2895_; 
v_depth_boxed_2894_ = lean_unbox_usize(v_depth_2888_);
lean_dec(v_depth_2888_);
v_res_2895_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__8(v_00_u03b2_2887_, v_depth_boxed_2894_, v_keys_2889_, v_vals_2890_, v_heq_2891_, v_i_2892_, v_entries_2893_);
lean_dec_ref(v_vals_2890_);
lean_dec_ref(v_keys_2889_);
return v_res_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8(lean_object* v_00_u03b2_2896_, lean_object* v_x_2897_, lean_object* v_x_2898_, lean_object* v_x_2899_, lean_object* v_x_2900_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__3_spec__4_spec__6_spec__7_spec__8___redArg(v_x_2897_, v_x_2898_, v_x_2899_, v_x_2900_);
return v___x_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0(lean_object* v_msg_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_){
_start:
{
lean_object* v___f_2909_; lean_object* v___x_1304__overap_2910_; lean_object* v___x_2911_; 
v___f_2909_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0));
v___x_1304__overap_2910_ = lean_panic_fn_borrowed(v___f_2909_, v_msg_2903_);
lean_inc(v___y_2907_);
lean_inc_ref(v___y_2906_);
lean_inc(v___y_2905_);
lean_inc_ref(v___y_2904_);
v___x_2911_ = lean_apply_5(v___x_1304__overap_2910_, v___y_2904_, v___y_2905_, v___y_2906_, v___y_2907_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2911_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2911_);
lean_dec_ref(v___x_2911_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___boxed(lean_object* v_msg_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_, lean_object* v___y_2916_, lean_object* v___y_2917_){
_start:
{
lean_object* v_res_2918_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0(v_msg_2912_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_);
v_res_2918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2918_, 0, _res.v0);
}
lean_dec(v___y_2916_);
lean_dec_ref(v___y_2915_);
lean_dec(v___y_2914_);
lean_dec_ref(v___y_2913_);
return v_res_2918_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0(void){
_start:
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; 
v___x_2922_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2));
v___x_2923_ = lean_unsigned_to_nat(34u);
v___x_2924_ = lean_unsigned_to_nat(360u);
v___x_2925_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__1));
v___x_2926_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0));
v___x_2927_ = l_mkPanicMessageWithDecl(v___x_2926_, v___x_2925_, v___x_2924_, v___x_2923_, v___x_2922_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1___boxed(lean_object* v___x_2928_, lean_object* v___x_2929_, lean_object* v___x_2930_, lean_object* v_i_2931_, lean_object* v_kinds_2932_, lean_object* v___x_2933_, lean_object* v_lhs_2934_, lean_object* v_rhs_2935_, lean_object* v_type_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_){
_start:
{
uint8_t v___x_1536__boxed_2942_; uint8_t v___x_1537__boxed_2943_; lean_object* v_res_2944_; 
v___x_1536__boxed_2942_ = lean_unbox(v___x_2929_);
v___x_1537__boxed_2943_ = lean_unbox(v___x_2930_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1(v___x_2928_, v___x_1536__boxed_2942_, v___x_1537__boxed_2943_, v_i_2931_, v_kinds_2932_, v___x_2933_, v_lhs_2934_, v_rhs_2935_, v_type_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_);
v_res_2944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2944_, 0, _res.v0);
}
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
return v_res_2944_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2(lean_object* v___x_2945_, uint8_t v___x_2946_, uint8_t v___x_2947_, lean_object* v_i_2948_, lean_object* v___x_2949_, lean_object* v_kinds_2950_, lean_object* v_typeSub_2951_, lean_object* v_lhs_2952_, lean_object* v_rhs_2953_, lean_object* v_type_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_){
_start:
{
lean_object* v___x_2960_; uint8_t v___x_2961_; lean_object* v___y_2962_; uint8_t v___y_2963_; 
lean_inc_ref(v_rhs_2953_);
v___x_2960_ = lean_array_push(v___x_2945_, v_rhs_2953_);
v___x_2961_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2960_, v_type_2954_, v___x_2946_, v___x_2947_, v___x_2946_, v___x_2947_, v___x_2961_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v___y_2962_ = _res.v0;
v___y_2963_ = _res.v1;
}
lean_dec_ref(v___x_2960_);
if (v___y_2963_ == 0)
{
lean_object* v___x_2964_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
v___x_2964_ = lean_nat_add(v_i_2948_, v___x_2949_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(v_kinds_2950_, v___x_2964_, v_typeSub_2951_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
lean_object* v___x_2967_; lean_object* v___x_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; lean_object* v___y_2972_; uint8_t v___y_2973_; 
v___x_2967_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__2___closed__2));
v___x_2968_ = lean_unsigned_to_nat(2u);
v___x_2969_ = lean_mk_empty_array_with_capacity(v___x_2968_);
v___x_2970_ = lean_array_push(v___x_2969_, v_lhs_2952_);
v___x_2971_ = lean_array_push(v___x_2970_, v_rhs_2953_);
lean_inc_ref(v___x_2971_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2967_, v___x_2971_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v___y_2972_ = _res.v0;
v___y_2973_ = _res.v1;
}
if (v___y_2973_ == 0)
{
lean_object* v___y_2974_; uint8_t v___y_2975_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___y_2962_, v___y_2965_, v___y_2972_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2971_, v___y_2974_, v___x_2946_, v___x_2947_, v___x_2946_, v___x_2947_, v___x_2961_, v___y_2955_, v___y_2956_, v___y_2957_, v___y_2958_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
lean_dec_ref(v___x_2971_);
struct lean_results_1 _res = {v___y_2976_, v___y_2977_};
return _res;
}
else
{
lean_dec_ref(v___x_2971_);
struct lean_results_1 _res = {v___y_2974_, v___y_2975_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2971_);
lean_dec(v___y_2965_);
lean_dec(v___y_2962_);
struct lean_results_1 _res = {v___y_2972_, v___y_2973_};
return _res;
}
}
else
{
lean_dec(v___y_2962_);
lean_dec_ref(v_rhs_2953_);
lean_dec_ref(v_lhs_2952_);
struct lean_results_1 _res = {v___y_2965_, v___y_2966_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_2953_);
lean_dec_ref(v_lhs_2952_);
lean_dec_ref(v_typeSub_2951_);
lean_dec_ref(v_kinds_2950_);
struct lean_results_1 _res = {v___y_2962_, v___y_2963_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2___boxed(lean_object* v___x_2978_, lean_object* v___x_2979_, lean_object* v___x_2980_, lean_object* v_i_2981_, lean_object* v___x_2982_, lean_object* v_kinds_2983_, lean_object* v_typeSub_2984_, lean_object* v_lhs_2985_, lean_object* v_rhs_2986_, lean_object* v_type_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_){
_start:
{
uint8_t v___x_1602__boxed_2993_; uint8_t v___x_1603__boxed_2994_; lean_object* v_res_2995_; 
v___x_1602__boxed_2993_ = lean_unbox(v___x_2979_);
v___x_1603__boxed_2994_ = lean_unbox(v___x_2980_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2(v___x_2978_, v___x_1602__boxed_2993_, v___x_1603__boxed_2994_, v_i_2981_, v___x_2982_, v_kinds_2983_, v_typeSub_2984_, v_lhs_2985_, v_rhs_2986_, v_type_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v_res_2995_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2995_, 0, _res.v0);
}
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec(v___x_2982_);
lean_dec(v_i_2981_);
return v_res_2995_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3(uint8_t v___x_2996_, lean_object* v_kinds_2997_, lean_object* v_i_2998_, uint8_t v___x_2999_, uint8_t v___x_3000_, lean_object* v_lhs_3001_, lean_object* v_type_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_){
_start:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3012_ = lean_box(v___x_2996_);
v___x_3013_ = lean_array_get(v___x_3012_, v_kinds_2997_, v_i_2998_);
lean_dec(v___x_3012_);
v___x_3014_ = lean_unbox(v___x_3013_);
lean_dec(v___x_3013_);
switch(v___x_3014_)
{
case 1:
{
lean_dec_ref(v_type_3002_);
lean_dec_ref(v_lhs_3001_);
lean_dec(v_i_2998_);
lean_dec_ref(v_kinds_2997_);
goto v___jp_3008_;
}
case 2:
{
lean_object* v___y_3015_; uint8_t v___y_3016_; 
lean_inc_ref(v_lhs_3001_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_lhs_3001_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
v___y_3015_ = _res.v0;
v___y_3016_ = _res.v1;
}
if (v___y_3016_ == 0)
{
lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; lean_object* v___x_3024_; lean_object* v___x_3025_; lean_object* v___f_3026_; 
v___x_3017_ = l_Lean_Expr_bindingBody_x21(v_type_3002_);
v___x_3018_ = l_Lean_Expr_bindingBody_x21(v___x_3017_);
lean_dec_ref(v___x_3017_);
v___x_3019_ = lean_unsigned_to_nat(2u);
v___x_3020_ = lean_mk_empty_array_with_capacity(v___x_3019_);
lean_inc_ref(v___x_3020_);
v___x_3021_ = lean_array_push(v___x_3020_, v___y_3015_);
lean_inc_ref(v_lhs_3001_);
v___x_3022_ = lean_array_push(v___x_3021_, v_lhs_3001_);
v___x_3023_ = lean_expr_instantiate(v___x_3018_, v___x_3022_);
lean_dec_ref(v___x_3022_);
lean_dec_ref(v___x_3018_);
v___x_3024_ = lean_box(v___x_2999_);
v___x_3025_ = lean_box(v___x_3000_);
v___f_3026_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1___boxed), 14, 7);
lean_closure_set(v___f_3026_, 0, v___x_3020_);
lean_closure_set(v___f_3026_, 1, v___x_3024_);
lean_closure_set(v___f_3026_, 2, v___x_3025_);
lean_closure_set(v___f_3026_, 3, v_i_2998_);
lean_closure_set(v___f_3026_, 4, v_kinds_2997_);
lean_closure_set(v___f_3026_, 5, v___x_3023_);
lean_closure_set(v___f_3026_, 6, v_lhs_3001_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_3002_, v___f_3026_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
}
else
{
lean_dec_ref(v_type_3002_);
lean_dec_ref(v_lhs_3001_);
lean_dec(v_i_2998_);
lean_dec_ref(v_kinds_2997_);
struct lean_results_1 _res = {v___y_3015_, v___y_3016_};
return _res;
}
}
case 4:
{
lean_dec_ref(v_type_3002_);
lean_dec_ref(v_lhs_3001_);
lean_dec(v_i_2998_);
lean_dec_ref(v_kinds_2997_);
goto v___jp_3008_;
}
case 5:
{
lean_object* v___x_3029_; lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; lean_object* v_typeSub_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___f_3036_; 
v___x_3029_ = l_Lean_Expr_bindingBody_x21(v_type_3002_);
v___x_3030_ = lean_unsigned_to_nat(1u);
v___x_3031_ = lean_mk_empty_array_with_capacity(v___x_3030_);
lean_inc_ref(v_lhs_3001_);
lean_inc_ref(v___x_3031_);
v___x_3032_ = lean_array_push(v___x_3031_, v_lhs_3001_);
v_typeSub_3033_ = lean_expr_instantiate(v___x_3029_, v___x_3032_);
lean_dec_ref(v___x_3032_);
lean_dec_ref(v___x_3029_);
v___x_3034_ = lean_box(v___x_2999_);
v___x_3035_ = lean_box(v___x_3000_);
v___f_3036_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__2___boxed), 15, 8);
lean_closure_set(v___f_3036_, 0, v___x_3031_);
lean_closure_set(v___f_3036_, 1, v___x_3034_);
lean_closure_set(v___f_3036_, 2, v___x_3035_);
lean_closure_set(v___f_3036_, 3, v_i_2998_);
lean_closure_set(v___f_3036_, 4, v___x_3030_);
lean_closure_set(v___f_3036_, 5, v_kinds_2997_);
lean_closure_set(v___f_3036_, 6, v_typeSub_3033_);
lean_closure_set(v___f_3036_, 7, v_lhs_3001_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_3002_, v___f_3036_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
}
default: 
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___y_3041_; uint8_t v___y_3042_; 
v___x_3039_ = lean_unsigned_to_nat(1u);
v___x_3040_ = lean_nat_add(v_i_2998_, v___x_3039_);
lean_dec(v_i_2998_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(v_kinds_2997_, v___x_3040_, v_type_3002_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
v___y_3041_ = _res.v0;
v___y_3042_ = _res.v1;
}
if (v___y_3042_ == 0)
{
lean_object* v___x_3043_; lean_object* v___x_3044_; uint8_t v___x_3045_; lean_object* v___y_3046_; uint8_t v___y_3047_; 
v___x_3043_ = lean_mk_empty_array_with_capacity(v___x_3039_);
v___x_3044_ = lean_array_push(v___x_3043_, v_lhs_3001_);
v___x_3045_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3044_, v___y_3041_, v___x_2999_, v___x_3000_, v___x_2999_, v___x_3000_, v___x_3045_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
v___y_3046_ = _res.v0;
v___y_3047_ = _res.v1;
}
lean_dec_ref(v___x_3044_);
struct lean_results_1 _res = {v___y_3046_, v___y_3047_};
return _res;
}
else
{
lean_dec_ref(v_lhs_3001_);
struct lean_results_1 _res = {v___y_3041_, v___y_3042_};
return _res;
}
}
}
v___jp_3008_:
{
lean_object* v___x_3009_; 
v___x_3009_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0_once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___closed__0);
return l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0(v___x_3009_, v___y_3003_, v___y_3004_, v___y_3005_, v___y_3006_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___boxed(lean_object* v___x_3048_, lean_object* v_kinds_3049_, lean_object* v_i_3050_, lean_object* v___x_3051_, lean_object* v___x_3052_, lean_object* v_lhs_3053_, lean_object* v_type_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_){
_start:
{
uint8_t v___x_1636__boxed_3060_; uint8_t v___x_1637__boxed_3061_; uint8_t v___x_1638__boxed_3062_; lean_object* v_res_3063_; 
v___x_1636__boxed_3060_ = lean_unbox(v___x_3048_);
v___x_1637__boxed_3061_ = lean_unbox(v___x_3051_);
v___x_1638__boxed_3062_ = lean_unbox(v___x_3052_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3(v___x_1636__boxed_3060_, v_kinds_3049_, v_i_3050_, v___x_1637__boxed_3061_, v___x_1638__boxed_3062_, v_lhs_3053_, v_type_3054_, v___y_3055_, v___y_3056_, v___y_3057_, v___y_3058_);
v_res_3063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3063_, 0, _res.v0);
}
lean_dec(v___y_3058_);
lean_dec_ref(v___y_3057_);
lean_dec(v___y_3056_);
lean_dec_ref(v___y_3055_);
return v_res_3063_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3(void){
_start:
{
lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
v___x_3064_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2));
v___x_3065_ = lean_unsigned_to_nat(43u);
v___x_3066_ = lean_unsigned_to_nat(355u);
v___x_3067_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__1));
v___x_3068_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0));
v___x_3069_ = l_mkPanicMessageWithDecl(v___x_3068_, v___x_3067_, v___x_3066_, v___x_3065_, v___x_3064_);
return v___x_3069_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(lean_object* v_kinds_3070_, lean_object* v_i_3071_, lean_object* v_type_3072_, lean_object* v_a_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_){
_start:
{
lean_object* v___x_3078_; uint8_t v___x_3079_; 
v___x_3078_ = lean_array_get_size(v_kinds_3070_);
v___x_3079_ = lean_nat_dec_eq(v_i_3071_, v___x_3078_);
if (v___x_3079_ == 0)
{
uint8_t v___x_3080_; uint8_t v___x_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v___f_3085_; 
v___x_3080_ = 0;
v___x_3081_ = 1;
v___x_3082_ = lean_box(v___x_3080_);
v___x_3083_ = lean_box(v___x_3079_);
v___x_3084_ = lean_box(v___x_3081_);
v___f_3085_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__3___boxed), 12, 5);
lean_closure_set(v___f_3085_, 0, v___x_3082_);
lean_closure_set(v___f_3085_, 1, v_kinds_3070_);
lean_closure_set(v___f_3085_, 2, v_i_3071_);
lean_closure_set(v___f_3085_, 3, v___x_3083_);
lean_closure_set(v___f_3085_, 4, v___x_3084_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_3072_, v___f_3085_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_);
}
else
{
lean_object* v___x_3088_; lean_object* v___x_3089_; uint8_t v___x_3090_; 
lean_dec(v_i_3071_);
lean_dec_ref(v_kinds_3070_);
v___x_3088_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof___closed__1));
v___x_3089_ = lean_unsigned_to_nat(3u);
v___x_3090_ = l_Lean_Expr_isAppOfArity(v_type_3072_, v___x_3088_, v___x_3089_);
if (v___x_3090_ == 0)
{
lean_object* v___x_3091_; 
lean_dec_ref(v_type_3072_);
v___x_3091_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3_once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__3);
return l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0(v___x_3091_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_);
}
else
{
lean_object* v___x_3094_; lean_object* v___x_3095_; 
v___x_3094_ = l_Lean_Expr_appFn_x21(v_type_3072_);
lean_dec_ref(v_type_3072_);
v___x_3095_ = l_Lean_Expr_appArg_x21(v___x_3094_);
lean_dec_ref(v___x_3094_);
return l_Lean_Meta_mkEqRefl(v___x_3095_, v_a_3073_, v_a_3074_, v_a_3075_, v_a_3076_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0(lean_object* v___x_3098_, lean_object* v_rhs_3099_, uint8_t v___x_3100_, uint8_t v___x_3101_, lean_object* v_i_3102_, lean_object* v_kinds_3103_, lean_object* v___x_3104_, lean_object* v_lhs_3105_, lean_object* v_heq_3106_, lean_object* v_type_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_){
_start:
{
lean_object* v___x_3113_; lean_object* v___x_3114_; uint8_t v___x_3115_; lean_object* v___y_3116_; uint8_t v___y_3117_; 
lean_inc_ref(v_rhs_3099_);
v___x_3113_ = lean_array_push(v___x_3098_, v_rhs_3099_);
lean_inc_ref(v_heq_3106_);
v___x_3114_ = lean_array_push(v___x_3113_, v_heq_3106_);
v___x_3115_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3114_, v_type_3107_, v___x_3100_, v___x_3101_, v___x_3100_, v___x_3101_, v___x_3115_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_);
v___y_3116_ = _res.v0;
v___y_3117_ = _res.v1;
}
lean_dec_ref(v___x_3114_);
if (v___y_3117_ == 0)
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___y_3120_; uint8_t v___y_3121_; 
v___x_3118_ = lean_unsigned_to_nat(1u);
v___x_3119_ = lean_nat_add(v_i_3102_, v___x_3118_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(v_kinds_3103_, v___x_3119_, v___x_3104_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_);
v___y_3120_ = _res.v0;
v___y_3121_ = _res.v1;
}
if (v___y_3121_ == 0)
{
lean_object* v___y_3122_; uint8_t v___y_3123_; 
lean_inc_ref(v_heq_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRec(v___y_3116_, v___y_3120_, v_heq_3106_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_);
v___y_3122_ = _res.v0;
v___y_3123_ = _res.v1;
}
if (v___y_3123_ == 0)
{
lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___y_3129_; uint8_t v___y_3130_; 
v___x_3124_ = lean_unsigned_to_nat(3u);
v___x_3125_ = lean_mk_empty_array_with_capacity(v___x_3124_);
v___x_3126_ = lean_array_push(v___x_3125_, v_lhs_3105_);
v___x_3127_ = lean_array_push(v___x_3126_, v_rhs_3099_);
v___x_3128_ = lean_array_push(v___x_3127_, v_heq_3106_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_3128_, v___y_3122_, v___x_3100_, v___x_3101_, v___x_3100_, v___x_3101_, v___x_3115_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_);
v___y_3129_ = _res.v0;
v___y_3130_ = _res.v1;
}
lean_dec_ref(v___x_3128_);
struct lean_results_1 _res = {v___y_3129_, v___y_3130_};
return _res;
}
else
{
lean_dec_ref(v_heq_3106_);
lean_dec_ref(v_lhs_3105_);
lean_dec_ref(v_rhs_3099_);
struct lean_results_1 _res = {v___y_3122_, v___y_3123_};
return _res;
}
}
else
{
lean_dec(v___y_3116_);
lean_dec_ref(v_heq_3106_);
lean_dec_ref(v_lhs_3105_);
lean_dec_ref(v_rhs_3099_);
struct lean_results_1 _res = {v___y_3120_, v___y_3121_};
return _res;
}
}
else
{
lean_dec_ref(v_heq_3106_);
lean_dec_ref(v_lhs_3105_);
lean_dec_ref(v___x_3104_);
lean_dec_ref(v_kinds_3103_);
lean_dec_ref(v_rhs_3099_);
struct lean_results_1 _res = {v___y_3116_, v___y_3117_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0___boxed(lean_object* v___x_3131_, lean_object* v_rhs_3132_, lean_object* v___x_3133_, lean_object* v___x_3134_, lean_object* v_i_3135_, lean_object* v_kinds_3136_, lean_object* v___x_3137_, lean_object* v_lhs_3138_, lean_object* v_heq_3139_, lean_object* v_type_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_){
_start:
{
uint8_t v___x_1548__boxed_3146_; uint8_t v___x_1549__boxed_3147_; lean_object* v_res_3148_; 
v___x_1548__boxed_3146_ = lean_unbox(v___x_3133_);
v___x_1549__boxed_3147_ = lean_unbox(v___x_3134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0(v___x_3131_, v_rhs_3132_, v___x_1548__boxed_3146_, v___x_1549__boxed_3147_, v_i_3135_, v_kinds_3136_, v___x_3137_, v_lhs_3138_, v_heq_3139_, v_type_3140_, v___y_3141_, v___y_3142_, v___y_3143_, v___y_3144_);
v_res_3148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3148_, 0, _res.v0);
}
lean_dec(v___y_3144_);
lean_dec_ref(v___y_3143_);
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v_i_3135_);
return v_res_3148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__1(lean_object* v___x_3149_, uint8_t v___x_3150_, uint8_t v___x_3151_, lean_object* v_i_3152_, lean_object* v_kinds_3153_, lean_object* v___x_3154_, lean_object* v_lhs_3155_, lean_object* v_rhs_3156_, lean_object* v_type_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_, lean_object* v___y_3160_, lean_object* v___y_3161_){
_start:
{
lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___f_3165_; 
v___x_3163_ = lean_box(v___x_3150_);
v___x_3164_ = lean_box(v___x_3151_);
v___f_3165_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___lam__0___boxed), 15, 8);
lean_closure_set(v___f_3165_, 0, v___x_3149_);
lean_closure_set(v___f_3165_, 1, v_rhs_3156_);
lean_closure_set(v___f_3165_, 2, v___x_3163_);
lean_closure_set(v___f_3165_, 3, v___x_3164_);
lean_closure_set(v___f_3165_, 4, v_i_3152_);
lean_closure_set(v___f_3165_, 5, v_kinds_3153_);
lean_closure_set(v___f_3165_, 6, v___x_3154_);
lean_closure_set(v___f_3165_, 7, v_lhs_3155_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_withNext___redArg(v_type_3157_, v___f_3165_, v___y_3158_, v___y_3159_, v___y_3160_, v___y_3161_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___boxed(lean_object* v_kinds_3168_, lean_object* v_i_3169_, lean_object* v_type_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_){
_start:
{
lean_object* v_res_3176_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(v_kinds_3168_, v_i_3169_, v_type_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_);
v_res_3176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3176_, 0, _res.v0);
}
lean_dec(v_a_3174_);
lean_dec_ref(v_a_3173_);
lean_dec(v_a_3172_);
lean_dec_ref(v_a_3171_);
return v_res_3176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof(lean_object* v_type_3177_, lean_object* v_kinds_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_){
_start:
{
lean_object* v___x_3184_; 
v___x_3184_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go(v_kinds_3178_, v___x_3184_, v_type_3177_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof___boxed(lean_object* v_type_3187_, lean_object* v_kinds_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v_res_3194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof(v_type_3187_, v_kinds_3188_, v_a_3189_, v_a_3190_, v_a_3191_, v_a_3192_);
v_res_3194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3194_, 0, _res.v0);
}
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_a_3190_);
lean_dec_ref(v_a_3189_);
return v_res_3194_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0(lean_object* v_msg_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_){
_start:
{
lean_object* v___f_3201_; lean_object* v___x_1364__overap_3202_; lean_object* v___x_3203_; 
v___f_3201_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0));
v___x_1364__overap_3202_ = lean_panic_fn_borrowed(v___f_3201_, v_msg_3195_);
lean_inc(v___y_3199_);
lean_inc_ref(v___y_3198_);
lean_inc(v___y_3197_);
lean_inc_ref(v___y_3196_);
v___x_3203_ = lean_apply_5(v___x_1364__overap_3202_, v___y_3196_, v___y_3197_, v___y_3198_, v___y_3199_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3203_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3203_);
lean_dec_ref(v___x_3203_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0___boxed(lean_object* v_msg_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_){
_start:
{
lean_object* v_res_3210_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0(v_msg_3204_, v___y_3205_, v___y_3206_, v___y_3207_, v___y_3208_);
v_res_3210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3210_, 0, _res.v0);
}
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
return v_res_3210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg(lean_object* v_bs_3211_, lean_object* v_k_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_){
_start:
{
lean_object* v___y_3218_; uint8_t v___y_3219_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewBinderInfosImp(lean_box(0), v_bs_3211_, v_k_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
uint8_t v_tag_3220_; 
v_tag_3220_ = 0;
struct lean_results_1 _res = {v___y_3218_, v_tag_3220_};
return _res;
}
else
{
uint8_t v_tag_3221_; 
v_tag_3221_ = 1;
struct lean_results_1 _res = {v___y_3218_, v_tag_3221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg___boxed(lean_object* v_bs_3222_, lean_object* v_k_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_, lean_object* v___y_3228_){
_start:
{
lean_object* v_res_3229_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg(v_bs_3222_, v_k_3223_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_);
v_res_3229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3229_, 0, _res.v0);
}
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3226_);
lean_dec(v___y_3225_);
lean_dec_ref(v___y_3224_);
lean_dec_ref(v_bs_3222_);
return v_res_3229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2(lean_object* v_00_u03b1_3230_, lean_object* v_bs_3231_, lean_object* v_k_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_){
_start:
{
return l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg(v_bs_3231_, v_k_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___boxed(lean_object* v_00_u03b1_3240_, lean_object* v_bs_3241_, lean_object* v_k_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
lean_object* v_res_3248_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2(v_00_u03b1_3240_, v_bs_3241_, v_k_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
v_res_3248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3248_, 0, _res.v0);
}
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
lean_dec_ref(v_bs_3241_);
return v_res_3248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1(size_t v_sz_3249_, size_t v_i_3250_, lean_object* v_bs_3251_){
_start:
{
uint8_t v___x_3252_; 
v___x_3252_ = lean_usize_dec_lt(v_i_3250_, v_sz_3249_);
if (v___x_3252_ == 0)
{
return v_bs_3251_;
}
else
{
lean_object* v_v_3253_; lean_object* v___x_3254_; lean_object* v_bs_x27_3255_; lean_object* v___x_3256_; uint8_t v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; size_t v___x_3260_; size_t v___x_3261_; lean_object* v___x_3262_; 
v_v_3253_ = lean_array_uget(v_bs_3251_, v_i_3250_);
v___x_3254_ = lean_unsigned_to_nat(0u);
v_bs_x27_3255_ = lean_array_uset(v_bs_3251_, v_i_3250_, v___x_3254_);
v___x_3256_ = l_Lean_Expr_fvarId_x21(v_v_3253_);
lean_dec(v_v_3253_);
v___x_3257_ = 1;
v___x_3258_ = lean_box(v___x_3257_);
v___x_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3259_, 0, v___x_3256_);
lean_ctor_set(v___x_3259_, 1, v___x_3258_);
v___x_3260_ = ((size_t)1ULL);
v___x_3261_ = lean_usize_add(v_i_3250_, v___x_3260_);
v___x_3262_ = lean_array_uset(v_bs_x27_3255_, v_i_3250_, v___x_3259_);
v_i_3250_ = v___x_3261_;
v_bs_3251_ = v___x_3262_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1___boxed(lean_object* v_sz_3264_, lean_object* v_i_3265_, lean_object* v_bs_3266_){
_start:
{
size_t v_sz_boxed_3267_; size_t v_i_boxed_3268_; lean_object* v_res_3269_; 
v_sz_boxed_3267_ = lean_unbox_usize(v_sz_3264_);
lean_dec(v_sz_3264_);
v_i_boxed_3268_ = lean_unbox_usize(v_i_3265_);
lean_dec(v_i_3265_);
v_res_3269_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1(v_sz_boxed_3267_, v_i_boxed_3268_, v_bs_3266_);
return v_res_3269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg(lean_object* v_bs_3270_, lean_object* v_k_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
size_t v_sz_3277_; size_t v___x_3278_; lean_object* v___x_3279_; lean_object* v___y_3280_; uint8_t v___y_3281_; 
v_sz_3277_ = lean_array_size(v_bs_3270_);
v___x_3278_ = ((size_t)0ULL);
v___x_3279_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__1(v_sz_3277_, v___x_3278_, v_bs_3270_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewBinderInfos___at___00Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1_spec__2___redArg(v___x_3279_, v_k_3271_, v___y_3272_, v___y_3273_, v___y_3274_, v___y_3275_);
v___y_3280_ = _res.v0;
v___y_3281_ = _res.v1;
}
lean_dec_ref(v___x_3279_);
struct lean_results_1 _res = {v___y_3280_, v___y_3281_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg___boxed(lean_object* v_bs_3282_, lean_object* v_k_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
lean_object* v_res_3289_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg(v_bs_3282_, v_k_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_);
v_res_3289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3289_, 0, _res.v0);
}
lean_dec(v___y_3287_);
lean_dec_ref(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec_ref(v___y_3284_);
return v_res_3289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1(lean_object* v_00_u03b1_3290_, lean_object* v_bs_3291_, lean_object* v_k_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg(v_bs_3291_, v_k_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___boxed(lean_object* v_00_u03b1_3300_, lean_object* v_bs_3301_, lean_object* v_k_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v_res_3308_; 
{
struct lean_results_1 _res = l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1(v_00_u03b1_3300_, v_bs_3301_, v_k_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_);
v_res_3308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3308_, 0, _res.v0);
}
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
return v_res_3308_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_3310_; lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; lean_object* v___x_3315_; 
v___x_3310_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2));
v___x_3311_ = lean_unsigned_to_nat(38u);
v___x_3312_ = lean_unsigned_to_nat(328u);
v___x_3313_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__0));
v___x_3314_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0));
v___x_3315_ = l_mkPanicMessageWithDecl(v___x_3314_, v___x_3313_, v___x_3312_, v___x_3311_, v___x_3310_);
return v___x_3315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0(lean_object* v_i_3316_, lean_object* v_rhss_3317_, lean_object* v_b_3318_, lean_object* v_eqs_3319_, lean_object* v_hyps_3320_, uint8_t v_subsingletonInstImplicitRhs_3321_, lean_object* v_f_3322_, lean_object* v_info_3323_, lean_object* v_kinds_3324_, lean_object* v_lhss_3325_, lean_object* v_eq_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3332_ = lean_unsigned_to_nat(1u);
v___x_3333_ = lean_nat_add(v_i_3316_, v___x_3332_);
lean_inc_ref(v_b_3318_);
v___x_3334_ = lean_array_push(v_rhss_3317_, v_b_3318_);
v___x_3335_ = l_Lean_Expr_fvarId_x21(v_eq_3326_);
v___x_3336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3336_, 0, v___x_3335_);
v___x_3337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3337_, 0, v___x_3336_);
v___x_3338_ = lean_array_push(v_eqs_3319_, v___x_3337_);
v___x_3339_ = lean_array_push(v_hyps_3320_, v_b_3318_);
v___x_3340_ = lean_array_push(v___x_3339_, v_eq_3326_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(v_subsingletonInstImplicitRhs_3321_, v_f_3322_, v_info_3323_, v_kinds_3324_, v_lhss_3325_, v___x_3333_, v___x_3334_, v___x_3338_, v___x_3340_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0___boxed(lean_object* v_i_3343_, lean_object* v_rhss_3344_, lean_object* v_b_3345_, lean_object* v_eqs_3346_, lean_object* v_hyps_3347_, lean_object* v_subsingletonInstImplicitRhs_3348_, lean_object* v_f_3349_, lean_object* v_info_3350_, lean_object* v_kinds_3351_, lean_object* v_lhss_3352_, lean_object* v_eq_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3359_; lean_object* v_res_3360_; 
v_subsingletonInstImplicitRhs_boxed_3359_ = lean_unbox(v_subsingletonInstImplicitRhs_3348_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0(v_i_3343_, v_rhss_3344_, v_b_3345_, v_eqs_3346_, v_hyps_3347_, v_subsingletonInstImplicitRhs_boxed_3359_, v_f_3349_, v_info_3350_, v_kinds_3351_, v_lhss_3352_, v_eq_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v_res_3360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3360_, 0, _res.v0);
}
lean_dec(v___y_3357_);
lean_dec_ref(v___y_3356_);
lean_dec(v___y_3355_);
lean_dec_ref(v___y_3354_);
lean_dec(v_i_3343_);
return v_res_3360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1(lean_object* v_i_3362_, lean_object* v_rhss_3363_, lean_object* v_eqs_3364_, lean_object* v_hyps_3365_, uint8_t v_subsingletonInstImplicitRhs_3366_, lean_object* v_f_3367_, lean_object* v_info_3368_, lean_object* v_kinds_3369_, lean_object* v_lhss_3370_, lean_object* v_lhs_3371_, lean_object* v___x_3372_, lean_object* v_b_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_){
_start:
{
lean_object* v___x_3379_; lean_object* v___f_3380_; lean_object* v___y_3381_; uint8_t v___y_3382_; 
v___x_3379_ = lean_box(v_subsingletonInstImplicitRhs_3366_);
lean_inc_ref(v_b_3373_);
v___f_3380_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__0___boxed), 16, 10);
lean_closure_set(v___f_3380_, 0, v_i_3362_);
lean_closure_set(v___f_3380_, 1, v_rhss_3363_);
lean_closure_set(v___f_3380_, 2, v_b_3373_);
lean_closure_set(v___f_3380_, 3, v_eqs_3364_);
lean_closure_set(v___f_3380_, 4, v_hyps_3365_);
lean_closure_set(v___f_3380_, 5, v___x_3379_);
lean_closure_set(v___f_3380_, 6, v_f_3367_);
lean_closure_set(v___f_3380_, 7, v_info_3368_);
lean_closure_set(v___f_3380_, 8, v_kinds_3369_);
lean_closure_set(v___f_3380_, 9, v_lhss_3370_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_3371_, v_b_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
v___y_3381_ = _res.v0;
v___y_3382_ = _res.v1;
}
if (v___y_3382_ == 0)
{
lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3383_ = ((lean_object*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___closed__0));
v___x_3384_ = l_Lean_Name_appendBefore(v___x_3372_, v___x_3383_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0___redArg(v___x_3384_, v___y_3381_, v___f_3380_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
}
else
{
uint8_t v_tag_3387_; 
lean_dec_ref(v___f_3380_);
lean_dec(v___x_3372_);
v_tag_3387_ = 1;
struct lean_results_1 _res = {v___y_3381_, v_tag_3387_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___boxed(lean_object** _args){
lean_object* v_i_3388_ = _args[0];
lean_object* v_rhss_3389_ = _args[1];
lean_object* v_eqs_3390_ = _args[2];
lean_object* v_hyps_3391_ = _args[3];
lean_object* v_subsingletonInstImplicitRhs_3392_ = _args[4];
lean_object* v_f_3393_ = _args[5];
lean_object* v_info_3394_ = _args[6];
lean_object* v_kinds_3395_ = _args[7];
lean_object* v_lhss_3396_ = _args[8];
lean_object* v_lhs_3397_ = _args[9];
lean_object* v___x_3398_ = _args[10];
lean_object* v_b_3399_ = _args[11];
lean_object* v___y_3400_ = _args[12];
lean_object* v___y_3401_ = _args[13];
lean_object* v___y_3402_ = _args[14];
lean_object* v___y_3403_ = _args[15];
lean_object* v___y_3404_ = _args[16];
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3405_; lean_object* v_res_3406_; 
v_subsingletonInstImplicitRhs_boxed_3405_ = lean_unbox(v_subsingletonInstImplicitRhs_3392_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1(v_i_3388_, v_rhss_3389_, v_eqs_3390_, v_hyps_3391_, v_subsingletonInstImplicitRhs_boxed_3405_, v_f_3393_, v_info_3394_, v_kinds_3395_, v_lhss_3396_, v_lhs_3397_, v___x_3398_, v_b_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_);
v_res_3406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3406_, 0, _res.v0);
}
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
return v_res_3406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5(lean_object* v_i_3407_, lean_object* v_rhss_3408_, lean_object* v_eqs_3409_, lean_object* v_hyps_3410_, uint8_t v_subsingletonInstImplicitRhs_3411_, lean_object* v_f_3412_, lean_object* v_info_3413_, lean_object* v_kinds_3414_, lean_object* v_lhss_3415_, lean_object* v_lhs_3416_, lean_object* v___x_3417_, lean_object* v_name_3418_, uint8_t v_bi_3419_, lean_object* v_type_3420_, uint8_t v_kind_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_){
_start:
{
lean_object* v___x_3427_; lean_object* v___f_3428_; lean_object* v___y_3429_; uint8_t v___y_3430_; 
v___x_3427_ = lean_box(v_subsingletonInstImplicitRhs_3411_);
v___f_3428_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___lam__1___boxed), 17, 11);
lean_closure_set(v___f_3428_, 0, v_i_3407_);
lean_closure_set(v___f_3428_, 1, v_rhss_3408_);
lean_closure_set(v___f_3428_, 2, v_eqs_3409_);
lean_closure_set(v___f_3428_, 3, v_hyps_3410_);
lean_closure_set(v___f_3428_, 4, v___x_3427_);
lean_closure_set(v___f_3428_, 5, v_f_3412_);
lean_closure_set(v___f_3428_, 6, v_info_3413_);
lean_closure_set(v___f_3428_, 7, v_kinds_3414_);
lean_closure_set(v___f_3428_, 8, v_lhss_3415_);
lean_closure_set(v___f_3428_, 9, v_lhs_3416_);
lean_closure_set(v___f_3428_, 10, v___x_3417_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3418_, v_bi_3419_, v_type_3420_, v___f_3428_, v_kind_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_);
v___y_3429_ = _res.v0;
v___y_3430_ = _res.v1;
}
if (v___y_3430_ == 0)
{
uint8_t v_tag_3431_; 
v_tag_3431_ = 0;
struct lean_results_1 _res = {v___y_3429_, v_tag_3431_};
return _res;
}
else
{
uint8_t v_tag_3432_; 
v_tag_3432_ = 1;
struct lean_results_1 _res = {v___y_3429_, v_tag_3432_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0(lean_object* v_lhs_3433_, lean_object* v_rhss_3434_, lean_object* v_lhss_3435_, lean_object* v_i_3436_, lean_object* v_eqs_3437_, lean_object* v_hyps_3438_, uint8_t v_subsingletonInstImplicitRhs_3439_, lean_object* v_f_3440_, lean_object* v_info_3441_, lean_object* v_kinds_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_){
_start:
{
lean_object* v___x_3448_; 
lean_inc_ref(v_lhs_3433_);
v___x_3448_ = lean_infer_type(v_lhs_3433_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
if (lean_ptr_tag(v___x_3448_) == 0)
{
lean_object* v_a_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; uint8_t v___y_3456_; 
v_a_3449_ = lean_ctor_get(v___x_3448_, 0);
lean_inc(v_a_3449_);
lean_dec_ref_known(v___x_3448_, 1);
v___x_3450_ = lean_array_get_size(v_rhss_3434_);
v___x_3451_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_lhss_3435_);
v___x_3452_ = l_Array_toSubarray___redArg(v_lhss_3435_, v___x_3451_, v___x_3450_);
v___x_3453_ = l_Subarray_copy___redArg(v___x_3452_);
v___x_3454_ = l_Lean_Expr_replaceFVars(v_a_3449_, v___x_3453_, v_rhss_3434_);
lean_dec_ref(v___x_3453_);
lean_dec(v_a_3449_);
if (v_subsingletonInstImplicitRhs_3439_ == 0)
{
uint8_t v___x_3465_; 
v___x_3465_ = 1;
v___y_3456_ = v___x_3465_;
goto v___jp_3455_;
}
else
{
uint8_t v___x_3466_; 
v___x_3466_ = 3;
v___y_3456_ = v___x_3466_;
goto v___jp_3455_;
}
v___jp_3455_:
{
lean_object* v___x_3457_; lean_object* v___y_3458_; uint8_t v___y_3459_; 
v___x_3457_ = l_Lean_Expr_fvarId_x21(v_lhs_3433_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_3457_, v___y_3443_, v___y_3445_, v___y_3446_);
v___y_3458_ = _res.v0;
v___y_3459_ = _res.v1;
}
if (v___y_3459_ == 0)
{
lean_object* v___x_3460_; uint8_t v___x_3461_; 
v___x_3460_ = l_Lean_LocalDecl_userName(v___y_3458_);
lean_dec(v___y_3458_);
v___x_3461_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4(v_i_3436_, v_rhss_3434_, v_lhs_3433_, v_eqs_3437_, v_hyps_3438_, v_subsingletonInstImplicitRhs_3439_, v_f_3440_, v_info_3441_, v_kinds_3442_, v_lhss_3435_, v___x_3460_, v___y_3456_, v___x_3454_, v___x_3461_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
}
else
{
uint8_t v_tag_3464_; 
lean_dec_ref(v___x_3454_);
lean_dec_ref(v_kinds_3442_);
lean_dec_ref(v_info_3441_);
lean_dec_ref(v_f_3440_);
lean_dec_ref(v_hyps_3438_);
lean_dec_ref(v_eqs_3437_);
lean_dec(v_i_3436_);
lean_dec_ref(v_lhss_3435_);
lean_dec_ref(v_rhss_3434_);
lean_dec_ref(v_lhs_3433_);
v_tag_3464_ = 1;
struct lean_results_1 _res = {v___y_3458_, v_tag_3464_};
return _res;
}
}
}
else
{
lean_object* v_a_3467_; uint8_t v_tag_3468_; 
lean_dec_ref(v_kinds_3442_);
lean_dec_ref(v_info_3441_);
lean_dec_ref(v_f_3440_);
lean_dec_ref(v_hyps_3438_);
lean_dec_ref(v_eqs_3437_);
lean_dec(v_i_3436_);
lean_dec_ref(v_lhss_3435_);
lean_dec_ref(v_rhss_3434_);
lean_dec_ref(v_lhs_3433_);
v_a_3467_ = lean_ctor_get(v___x_3448_, 0);
lean_inc(v_a_3467_);
lean_dec_ref_known(v___x_3448_, 1);
v_tag_3468_ = 1;
struct lean_results_1 _res = {v_a_3467_, v_tag_3468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0___boxed(lean_object* v_lhs_3469_, lean_object* v_rhss_3470_, lean_object* v_lhss_3471_, lean_object* v_i_3472_, lean_object* v_eqs_3473_, lean_object* v_hyps_3474_, lean_object* v_subsingletonInstImplicitRhs_3475_, lean_object* v_f_3476_, lean_object* v_info_3477_, lean_object* v_kinds_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3484_; lean_object* v_res_3485_; 
v_subsingletonInstImplicitRhs_boxed_3484_ = lean_unbox(v_subsingletonInstImplicitRhs_3475_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0(v_lhs_3469_, v_rhss_3470_, v_lhss_3471_, v_i_3472_, v_eqs_3473_, v_hyps_3474_, v_subsingletonInstImplicitRhs_boxed_3484_, v_f_3476_, v_info_3477_, v_kinds_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v_res_3485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3485_, 0, _res.v0);
}
lean_dec(v___y_3482_);
lean_dec_ref(v___y_3481_);
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
return v_res_3485_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(uint8_t v_subsingletonInstImplicitRhs_3486_, lean_object* v_f_3487_, lean_object* v_info_3488_, lean_object* v_kinds_3489_, lean_object* v_lhss_3490_, lean_object* v_i_3491_, lean_object* v_rhss_3492_, lean_object* v_eqs_3493_, lean_object* v_hyps_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_){
_start:
{
lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___x_3508_; uint8_t v___x_3509_; 
v___x_3508_ = lean_array_get_size(v_kinds_3489_);
v___x_3509_ = lean_nat_dec_eq(v_i_3491_, v___x_3508_);
if (v___x_3509_ == 0)
{
lean_object* v___x_3510_; uint8_t v___x_3511_; lean_object* v_lhs_3512_; lean_object* v_hyps_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; uint8_t v___x_3516_; 
v___x_3510_ = l_Lean_instInhabitedExpr;
v___x_3511_ = 0;
v_lhs_3512_ = lean_array_get_borrowed(v___x_3510_, v_lhss_3490_, v_i_3491_);
lean_inc(v_lhs_3512_);
v_hyps_3513_ = lean_array_push(v_hyps_3494_, v_lhs_3512_);
v___x_3514_ = lean_box(v___x_3511_);
v___x_3515_ = lean_array_get(v___x_3514_, v_kinds_3489_, v_i_3491_);
lean_dec(v___x_3514_);
v___x_3516_ = lean_unbox(v___x_3515_);
lean_dec(v___x_3515_);
switch(v___x_3516_)
{
case 0:
{
lean_object* v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3517_ = lean_unsigned_to_nat(1u);
v___x_3518_ = lean_nat_add(v_i_3491_, v___x_3517_);
lean_dec(v_i_3491_);
lean_inc(v_lhs_3512_);
v___x_3519_ = lean_array_push(v_rhss_3492_, v_lhs_3512_);
v___x_3520_ = lean_box(0);
v___x_3521_ = lean_array_push(v_eqs_3493_, v___x_3520_);
v_i_3491_ = v___x_3518_;
v_rhss_3492_ = v___x_3519_;
v_eqs_3493_ = v___x_3521_;
v_hyps_3494_ = v_hyps_3513_;
goto _start;
}
case 2:
{
lean_object* v___x_3524_; lean_object* v___y_3525_; uint8_t v___y_3526_; 
lean_inc(v_lhs_3512_);
v___x_3524_ = l_Lean_Expr_fvarId_x21(v_lhs_3512_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_3524_, v_a_3495_, v_a_3497_, v_a_3498_);
v___y_3525_ = _res.v0;
v___y_3526_ = _res.v1;
}
if (v___y_3526_ == 0)
{
lean_object* v___x_3527_; uint8_t v___x_3528_; lean_object* v___x_3529_; uint8_t v___x_3530_; 
v___x_3527_ = l_Lean_LocalDecl_userName(v___y_3525_);
v___x_3528_ = l_Lean_LocalDecl_binderInfo(v___y_3525_);
v___x_3529_ = l_Lean_LocalDecl_type(v___y_3525_);
lean_dec(v___y_3525_);
v___x_3530_ = 0;
lean_inc(v___x_3527_);
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5(v_i_3491_, v_rhss_3492_, v_eqs_3493_, v_hyps_3513_, v_subsingletonInstImplicitRhs_3486_, v_f_3487_, v_info_3488_, v_kinds_3489_, v_lhss_3490_, v_lhs_3512_, v___x_3527_, v___x_3527_, v___x_3528_, v___x_3529_, v___x_3530_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
}
else
{
uint8_t v_tag_3533_; 
lean_dec_ref(v_hyps_3513_);
lean_dec(v_lhs_3512_);
lean_dec_ref(v_eqs_3493_);
lean_dec_ref(v_rhss_3492_);
lean_dec(v_i_3491_);
lean_dec_ref(v_lhss_3490_);
lean_dec_ref(v_kinds_3489_);
lean_dec_ref(v_info_3488_);
lean_dec_ref(v_f_3487_);
v_tag_3533_ = 1;
struct lean_results_1 _res = {v___y_3525_, v_tag_3533_};
return _res;
}
}
case 3:
{
lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3534_ = l_Lean_Meta_instInhabitedParamInfo_default;
lean_inc(v_lhs_3512_);
v___x_3535_ = lean_infer_type(v_lhs_3512_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
if (lean_ptr_tag(v___x_3535_) == 0)
{
lean_object* v_a_3536_; lean_object* v_paramInfo_3537_; lean_object* v___x_3538_; lean_object* v_backDeps_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___y_3546_; uint8_t v___y_3547_; 
v_a_3536_ = lean_ctor_get(v___x_3535_, 0);
lean_inc(v_a_3536_);
lean_dec_ref_known(v___x_3535_, 1);
v_paramInfo_3537_ = lean_ctor_get(v_info_3488_, 0);
v___x_3538_ = lean_array_get_borrowed(v___x_3534_, v_paramInfo_3537_, v_i_3491_);
v_backDeps_3539_ = lean_ctor_get(v___x_3538_, 0);
v___x_3540_ = lean_array_get_size(v_rhss_3492_);
v___x_3541_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_lhss_3490_);
v___x_3542_ = l_Array_toSubarray___redArg(v_lhss_3490_, v___x_3541_, v___x_3540_);
v___x_3543_ = l_Subarray_copy___redArg(v___x_3542_);
v___x_3544_ = l_Lean_Expr_replaceFVars(v_a_3536_, v___x_3543_, v_rhss_3492_);
lean_dec_ref(v___x_3543_);
lean_dec(v_a_3536_);
v___x_3545_ = l_Lean_Expr_fvarId_x21(v_lhs_3512_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast(v___x_3545_, v___x_3544_, v_backDeps_3539_, v_eqs_3493_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
v___y_3546_ = _res.v0;
v___y_3547_ = _res.v1;
}
if (v___y_3547_ == 0)
{
lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; 
v___x_3548_ = lean_unsigned_to_nat(1u);
v___x_3549_ = lean_nat_add(v_i_3491_, v___x_3548_);
lean_dec(v_i_3491_);
v___x_3550_ = lean_array_push(v_rhss_3492_, v___y_3546_);
v___x_3551_ = lean_box(0);
v___x_3552_ = lean_array_push(v_eqs_3493_, v___x_3551_);
v_i_3491_ = v___x_3549_;
v_rhss_3492_ = v___x_3550_;
v_eqs_3493_ = v___x_3552_;
v_hyps_3494_ = v_hyps_3513_;
goto _start;
}
else
{
uint8_t v_tag_3555_; 
lean_dec_ref(v_hyps_3513_);
lean_dec_ref(v_eqs_3493_);
lean_dec_ref(v_rhss_3492_);
lean_dec(v_i_3491_);
lean_dec_ref(v_lhss_3490_);
lean_dec_ref(v_kinds_3489_);
lean_dec_ref(v_info_3488_);
lean_dec_ref(v_f_3487_);
v_tag_3555_ = 1;
struct lean_results_1 _res = {v___y_3546_, v_tag_3555_};
return _res;
}
}
else
{
lean_object* v_a_3556_; uint8_t v_tag_3557_; 
lean_dec_ref(v_hyps_3513_);
lean_dec_ref(v_eqs_3493_);
lean_dec_ref(v_rhss_3492_);
lean_dec(v_i_3491_);
lean_dec_ref(v_lhss_3490_);
lean_dec_ref(v_kinds_3489_);
lean_dec_ref(v_info_3488_);
lean_dec_ref(v_f_3487_);
v_a_3556_ = lean_ctor_get(v___x_3535_, 0);
lean_inc(v_a_3556_);
lean_dec_ref_known(v___x_3535_, 1);
v_tag_3557_ = 1;
struct lean_results_1 _res = {v_a_3556_, v_tag_3557_};
return _res;
}
}
case 5:
{
lean_object* v___x_3558_; lean_object* v___f_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; 
lean_inc_n(v_lhs_3512_, 2);
v___x_3558_ = lean_box(v_subsingletonInstImplicitRhs_3486_);
v___f_3559_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___lam__0___boxed), 15, 10);
lean_closure_set(v___f_3559_, 0, v_lhs_3512_);
lean_closure_set(v___f_3559_, 1, v_rhss_3492_);
lean_closure_set(v___f_3559_, 2, v_lhss_3490_);
lean_closure_set(v___f_3559_, 3, v_i_3491_);
lean_closure_set(v___f_3559_, 4, v_eqs_3493_);
lean_closure_set(v___f_3559_, 5, v_hyps_3513_);
lean_closure_set(v___f_3559_, 6, v___x_3558_);
lean_closure_set(v___f_3559_, 7, v_f_3487_);
lean_closure_set(v___f_3559_, 8, v_info_3488_);
lean_closure_set(v___f_3559_, 9, v_kinds_3489_);
v___x_3560_ = lean_unsigned_to_nat(1u);
v___x_3561_ = lean_mk_empty_array_with_capacity(v___x_3560_);
v___x_3562_ = lean_array_push(v___x_3561_, v_lhs_3512_);
return l_Lean_Meta_withImplicitBinderInfos___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__1___redArg(v___x_3562_, v___f_3559_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
}
default: 
{
lean_dec_ref(v_hyps_3513_);
lean_dec_ref(v_eqs_3493_);
lean_dec_ref(v_rhss_3492_);
lean_dec(v_i_3491_);
lean_dec_ref(v_lhss_3490_);
lean_dec_ref(v_kinds_3489_);
lean_dec_ref(v_info_3488_);
lean_dec_ref(v_f_3487_);
v___y_3501_ = v_a_3495_;
v___y_3502_ = v_a_3496_;
v___y_3503_ = v_a_3497_;
v___y_3504_ = v_a_3498_;
goto v___jp_3500_;
}
}
}
else
{
lean_object* v_lhs_3565_; lean_object* v_rhs_3566_; lean_object* v___y_3567_; uint8_t v___y_3568_; 
lean_dec_ref(v_eqs_3493_);
lean_dec(v_i_3491_);
lean_dec_ref(v_info_3488_);
lean_inc_ref(v_f_3487_);
v_lhs_3565_ = l_Lean_mkAppN(v_f_3487_, v_lhss_3490_);
lean_dec_ref(v_lhss_3490_);
v_rhs_3566_ = l_Lean_mkAppN(v_f_3487_, v_rhss_3492_);
lean_dec_ref(v_rhss_3492_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_3565_, v_rhs_3566_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
v___y_3567_ = _res.v0;
v___y_3568_ = _res.v1;
}
if (v___y_3568_ == 0)
{
uint8_t v___x_3569_; uint8_t v___x_3570_; lean_object* v___y_3571_; uint8_t v___y_3572_; 
v___x_3569_ = 0;
v___x_3570_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_hyps_3494_, v___y_3567_, v___x_3569_, v___x_3509_, v___x_3509_, v___x_3570_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
v___y_3571_ = _res.v0;
v___y_3572_ = _res.v1;
}
lean_dec_ref(v_hyps_3494_);
if (v___y_3572_ == 0)
{
lean_object* v___y_3573_; uint8_t v___y_3574_; 
lean_inc_ref(v_kinds_3489_);
lean_inc(v___y_3571_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof(v___y_3571_, v_kinds_3489_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_);
v___y_3573_ = _res.v0;
v___y_3574_ = _res.v1;
}
if (v___y_3574_ == 0)
{
lean_object* v___x_3575_; uint8_t v_tag_3576_; 
v___x_3575_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3575_, 0, v___y_3571_);
lean_ctor_set(v___x_3575_, 1, v___y_3573_);
lean_ctor_set(v___x_3575_, 2, v_kinds_3489_);
v_tag_3576_ = 0;
struct lean_results_1 _res = {v___x_3575_, v_tag_3576_};
return _res;
}
else
{
uint8_t v_tag_3577_; 
lean_dec(v___y_3571_);
lean_dec_ref(v_kinds_3489_);
v_tag_3577_ = 1;
struct lean_results_1 _res = {v___y_3573_, v_tag_3577_};
return _res;
}
}
else
{
uint8_t v_tag_3578_; 
lean_dec_ref(v_kinds_3489_);
v_tag_3578_ = 1;
struct lean_results_1 _res = {v___y_3571_, v_tag_3578_};
return _res;
}
}
else
{
uint8_t v_tag_3579_; 
lean_dec_ref(v_hyps_3494_);
lean_dec_ref(v_kinds_3489_);
v_tag_3579_ = 1;
struct lean_results_1 _res = {v___y_3567_, v_tag_3579_};
return _res;
}
}
v___jp_3500_:
{
lean_object* v___x_3505_; 
v___x_3505_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1_once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___closed__1);
return l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__0(v___x_3505_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0(lean_object* v_i_3580_, lean_object* v_rhss_3581_, lean_object* v_lhs_3582_, lean_object* v_eqs_3583_, lean_object* v_hyps_3584_, uint8_t v_subsingletonInstImplicitRhs_3585_, lean_object* v_f_3586_, lean_object* v_info_3587_, lean_object* v_kinds_3588_, lean_object* v_lhss_3589_, lean_object* v_b_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
v___x_3596_ = lean_unsigned_to_nat(1u);
v___x_3597_ = lean_nat_add(v_i_3580_, v___x_3596_);
lean_inc_ref(v_b_3590_);
v___x_3598_ = lean_array_push(v_rhss_3581_, v_b_3590_);
v___x_3599_ = l_Lean_Expr_fvarId_x21(v_lhs_3582_);
v___x_3600_ = l_Lean_Expr_fvarId_x21(v_b_3590_);
v___x_3601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3601_, 0, v___x_3599_);
lean_ctor_set(v___x_3601_, 1, v___x_3600_);
v___x_3602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3602_, 0, v___x_3601_);
v___x_3603_ = lean_array_push(v_eqs_3583_, v___x_3602_);
v___x_3604_ = lean_array_push(v_hyps_3584_, v_b_3590_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(v_subsingletonInstImplicitRhs_3585_, v_f_3586_, v_info_3587_, v_kinds_3588_, v_lhss_3589_, v___x_3597_, v___x_3598_, v___x_3603_, v___x_3604_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0___boxed(lean_object* v_i_3607_, lean_object* v_rhss_3608_, lean_object* v_lhs_3609_, lean_object* v_eqs_3610_, lean_object* v_hyps_3611_, lean_object* v_subsingletonInstImplicitRhs_3612_, lean_object* v_f_3613_, lean_object* v_info_3614_, lean_object* v_kinds_3615_, lean_object* v_lhss_3616_, lean_object* v_b_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3623_; lean_object* v_res_3624_; 
v_subsingletonInstImplicitRhs_boxed_3623_ = lean_unbox(v_subsingletonInstImplicitRhs_3612_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0(v_i_3607_, v_rhss_3608_, v_lhs_3609_, v_eqs_3610_, v_hyps_3611_, v_subsingletonInstImplicitRhs_boxed_3623_, v_f_3613_, v_info_3614_, v_kinds_3615_, v_lhss_3616_, v_b_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_);
v_res_3624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3624_, 0, _res.v0);
}
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec(v___y_3619_);
lean_dec_ref(v___y_3618_);
lean_dec_ref(v_lhs_3609_);
lean_dec(v_i_3607_);
return v_res_3624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4(lean_object* v_i_3625_, lean_object* v_rhss_3626_, lean_object* v_lhs_3627_, lean_object* v_eqs_3628_, lean_object* v_hyps_3629_, uint8_t v_subsingletonInstImplicitRhs_3630_, lean_object* v_f_3631_, lean_object* v_info_3632_, lean_object* v_kinds_3633_, lean_object* v_lhss_3634_, lean_object* v_name_3635_, uint8_t v_bi_3636_, lean_object* v_type_3637_, uint8_t v_kind_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_){
_start:
{
lean_object* v___x_3644_; lean_object* v___f_3645_; lean_object* v___y_3646_; uint8_t v___y_3647_; 
v___x_3644_ = lean_box(v_subsingletonInstImplicitRhs_3630_);
v___f_3645_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___lam__0___boxed), 16, 10);
lean_closure_set(v___f_3645_, 0, v_i_3625_);
lean_closure_set(v___f_3645_, 1, v_rhss_3626_);
lean_closure_set(v___f_3645_, 2, v_lhs_3627_);
lean_closure_set(v___f_3645_, 3, v_eqs_3628_);
lean_closure_set(v___f_3645_, 4, v_hyps_3629_);
lean_closure_set(v___f_3645_, 5, v___x_3644_);
lean_closure_set(v___f_3645_, 6, v_f_3631_);
lean_closure_set(v___f_3645_, 7, v_info_3632_);
lean_closure_set(v___f_3645_, 8, v_kinds_3633_);
lean_closure_set(v___f_3645_, 9, v_lhss_3634_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3635_, v_bi_3636_, v_type_3637_, v___f_3645_, v_kind_3638_, v___y_3639_, v___y_3640_, v___y_3641_, v___y_3642_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
if (v___y_3647_ == 0)
{
uint8_t v_tag_3648_; 
v_tag_3648_ = 0;
struct lean_results_1 _res = {v___y_3646_, v_tag_3648_};
return _res;
}
else
{
uint8_t v_tag_3649_; 
v_tag_3649_ = 1;
struct lean_results_1 _res = {v___y_3646_, v_tag_3649_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4___boxed(lean_object** _args){
lean_object* v_i_3650_ = _args[0];
lean_object* v_rhss_3651_ = _args[1];
lean_object* v_lhs_3652_ = _args[2];
lean_object* v_eqs_3653_ = _args[3];
lean_object* v_hyps_3654_ = _args[4];
lean_object* v_subsingletonInstImplicitRhs_3655_ = _args[5];
lean_object* v_f_3656_ = _args[6];
lean_object* v_info_3657_ = _args[7];
lean_object* v_kinds_3658_ = _args[8];
lean_object* v_lhss_3659_ = _args[9];
lean_object* v_name_3660_ = _args[10];
lean_object* v_bi_3661_ = _args[11];
lean_object* v_type_3662_ = _args[12];
lean_object* v_kind_3663_ = _args[13];
lean_object* v___y_3664_ = _args[14];
lean_object* v___y_3665_ = _args[15];
lean_object* v___y_3666_ = _args[16];
lean_object* v___y_3667_ = _args[17];
lean_object* v___y_3668_ = _args[18];
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3669_; uint8_t v_bi_boxed_3670_; uint8_t v_kind_boxed_3671_; lean_object* v_res_3672_; 
v_subsingletonInstImplicitRhs_boxed_3669_ = lean_unbox(v_subsingletonInstImplicitRhs_3655_);
v_bi_boxed_3670_ = lean_unbox(v_bi_3661_);
v_kind_boxed_3671_ = lean_unbox(v_kind_3663_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__4(v_i_3650_, v_rhss_3651_, v_lhs_3652_, v_eqs_3653_, v_hyps_3654_, v_subsingletonInstImplicitRhs_boxed_3669_, v_f_3656_, v_info_3657_, v_kinds_3658_, v_lhss_3659_, v_name_3660_, v_bi_boxed_3670_, v_type_3662_, v_kind_boxed_3671_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_);
v_res_3672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3672_, 0, _res.v0);
}
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3666_);
lean_dec(v___y_3665_);
lean_dec_ref(v___y_3664_);
return v_res_3672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5___boxed(lean_object** _args){
lean_object* v_i_3673_ = _args[0];
lean_object* v_rhss_3674_ = _args[1];
lean_object* v_eqs_3675_ = _args[2];
lean_object* v_hyps_3676_ = _args[3];
lean_object* v_subsingletonInstImplicitRhs_3677_ = _args[4];
lean_object* v_f_3678_ = _args[5];
lean_object* v_info_3679_ = _args[6];
lean_object* v_kinds_3680_ = _args[7];
lean_object* v_lhss_3681_ = _args[8];
lean_object* v_lhs_3682_ = _args[9];
lean_object* v___x_3683_ = _args[10];
lean_object* v_name_3684_ = _args[11];
lean_object* v_bi_3685_ = _args[12];
lean_object* v_type_3686_ = _args[13];
lean_object* v_kind_3687_ = _args[14];
lean_object* v___y_3688_ = _args[15];
lean_object* v___y_3689_ = _args[16];
lean_object* v___y_3690_ = _args[17];
lean_object* v___y_3691_ = _args[18];
lean_object* v___y_3692_ = _args[19];
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3693_; uint8_t v_bi_boxed_3694_; uint8_t v_kind_boxed_3695_; lean_object* v_res_3696_; 
v_subsingletonInstImplicitRhs_boxed_3693_ = lean_unbox(v_subsingletonInstImplicitRhs_3677_);
v_bi_boxed_3694_ = lean_unbox(v_bi_3685_);
v_kind_boxed_3695_ = lean_unbox(v_kind_3687_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs_loop_spec__0_spec__0___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go_spec__5(v_i_3673_, v_rhss_3674_, v_eqs_3675_, v_hyps_3676_, v_subsingletonInstImplicitRhs_boxed_3693_, v_f_3678_, v_info_3679_, v_kinds_3680_, v_lhss_3681_, v_lhs_3682_, v___x_3683_, v_name_3684_, v_bi_boxed_3694_, v_type_3686_, v_kind_boxed_3695_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_);
v_res_3696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3696_, 0, _res.v0);
}
lean_dec(v___y_3691_);
lean_dec_ref(v___y_3690_);
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
return v_res_3696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go___boxed(lean_object* v_subsingletonInstImplicitRhs_3697_, lean_object* v_f_3698_, lean_object* v_info_3699_, lean_object* v_kinds_3700_, lean_object* v_lhss_3701_, lean_object* v_i_3702_, lean_object* v_rhss_3703_, lean_object* v_eqs_3704_, lean_object* v_hyps_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3711_; lean_object* v_res_3712_; 
v_subsingletonInstImplicitRhs_boxed_3711_ = lean_unbox(v_subsingletonInstImplicitRhs_3697_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(v_subsingletonInstImplicitRhs_boxed_3711_, v_f_3698_, v_info_3699_, v_kinds_3700_, v_lhss_3701_, v_i_3702_, v_rhss_3703_, v_eqs_3704_, v_hyps_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_);
v_res_3712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3712_, 0, _res.v0);
}
lean_dec(v_a_3709_);
lean_dec_ref(v_a_3708_);
lean_dec(v_a_3707_);
lean_dec_ref(v_a_3706_);
return v_res_3712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0(lean_object* v___x_3713_, uint8_t v_subsingletonInstImplicitRhs_3714_, lean_object* v_f_3715_, lean_object* v_info_3716_, lean_object* v_kinds_3717_, lean_object* v_lhss_3718_, lean_object* v_x_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_){
_start:
{
lean_object* v___x_3725_; uint8_t v___x_3726_; 
v___x_3725_ = lean_array_get_size(v_lhss_3718_);
v___x_3726_ = lean_nat_dec_eq(v___x_3725_, v___x_3713_);
if (v___x_3726_ == 0)
{
lean_object* v___x_3727_; uint8_t v_tag_3728_; 
lean_dec_ref(v_lhss_3718_);
lean_dec_ref(v_kinds_3717_);
lean_dec_ref(v_info_3716_);
lean_dec_ref(v_f_3715_);
v___x_3727_ = lean_box(0);
v_tag_3728_ = 0;
struct lean_results_1 _res = {v___x_3727_, v_tag_3728_};
return _res;
}
else
{
lean_object* v___x_3729_; lean_object* v___x_3730_; lean_object* v___y_3731_; uint8_t v___y_3732_; 
v___x_3729_ = lean_unsigned_to_nat(0u);
v___x_3730_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_withNewEqs___redArg___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f_go(v_subsingletonInstImplicitRhs_3714_, v_f_3715_, v_info_3716_, v_kinds_3717_, v_lhss_3718_, v___x_3729_, v___x_3730_, v___x_3730_, v___x_3730_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_);
v___y_3731_ = _res.v0;
v___y_3732_ = _res.v1;
}
if (v___y_3732_ == 0)
{
lean_object* v___x_3733_; uint8_t v_tag_3734_; 
v___x_3733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3733_, 0, v___y_3731_);
v_tag_3734_ = 0;
struct lean_results_1 _res = {v___x_3733_, v_tag_3734_};
return _res;
}
else
{
uint8_t v_tag_3735_; 
v_tag_3735_ = 1;
struct lean_results_1 _res = {v___y_3731_, v_tag_3735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0___boxed(lean_object* v___x_3736_, lean_object* v_subsingletonInstImplicitRhs_3737_, lean_object* v_f_3738_, lean_object* v_info_3739_, lean_object* v_kinds_3740_, lean_object* v_lhss_3741_, lean_object* v_x_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3748_; lean_object* v_res_3749_; 
v_subsingletonInstImplicitRhs_boxed_3748_ = lean_unbox(v_subsingletonInstImplicitRhs_3737_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0(v___x_3736_, v_subsingletonInstImplicitRhs_boxed_3748_, v_f_3738_, v_info_3739_, v_kinds_3740_, v_lhss_3741_, v_x_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_);
v_res_3749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3749_, 0, _res.v0);
}
lean_dec(v___y_3746_);
lean_dec_ref(v___y_3745_);
lean_dec(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v_x_3742_);
lean_dec(v___x_3736_);
return v_res_3749_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f(uint8_t v_subsingletonInstImplicitRhs_3750_, lean_object* v_f_3751_, lean_object* v_info_3752_, lean_object* v_kinds_3753_, lean_object* v_a_3754_, lean_object* v_a_3755_, lean_object* v_a_3756_, lean_object* v_a_3757_){
_start:
{
lean_object* v_a_3760_; lean_object* v___x_3767_; 
lean_inc_ref(v_f_3751_);
v___x_3767_ = lean_infer_type(v_f_3751_, v_a_3754_, v_a_3755_, v_a_3756_, v_a_3757_);
if (lean_ptr_tag(v___x_3767_) == 0)
{
lean_object* v_a_3768_; lean_object* v___x_3770_; uint8_t v_isShared_3771_; uint8_t v_isSharedCheck_3782_; 
v_a_3768_ = lean_ctor_get(v___x_3767_, 0);
v_isSharedCheck_3782_ = !lean_is_exclusive(v___x_3767_);
if (v_isSharedCheck_3782_ == 0)
{
v___x_3770_ = v___x_3767_;
v_isShared_3771_ = v_isSharedCheck_3782_;
goto v_resetjp_3769_;
}
else
{
lean_inc(v_a_3768_);
lean_dec(v___x_3767_);
v___x_3770_ = lean_box(0);
v_isShared_3771_ = v_isSharedCheck_3782_;
goto v_resetjp_3769_;
}
v_resetjp_3769_:
{
lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___f_3774_; lean_object* v___x_3776_; 
v___x_3772_ = lean_array_get_size(v_kinds_3753_);
v___x_3773_ = lean_box(v_subsingletonInstImplicitRhs_3750_);
v___f_3774_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___lam__0___boxed), 12, 5);
lean_closure_set(v___f_3774_, 0, v___x_3772_);
lean_closure_set(v___f_3774_, 1, v___x_3773_);
lean_closure_set(v___f_3774_, 2, v_f_3751_);
lean_closure_set(v___f_3774_, 3, v_info_3752_);
lean_closure_set(v___f_3774_, 4, v_kinds_3753_);
if (v_isShared_3771_ == 0)
{
lean_ctor_set_tag(v___x_3770_, 1);
lean_ctor_set(v___x_3770_, 0, v___x_3772_);
v___x_3776_ = v___x_3770_;
goto v_reusejp_3775_;
}
else
{
lean_object* v_reuseFailAlloc_3781_; 
v_reuseFailAlloc_3781_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3781_, 0, v___x_3772_);
v___x_3776_ = v_reuseFailAlloc_3781_;
goto v_reusejp_3775_;
}
v_reusejp_3775_:
{
uint8_t v___x_3777_; uint8_t v___x_3778_; lean_object* v___y_3779_; uint8_t v___y_3780_; 
v___x_3777_ = 1;
v___x_3778_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkHCongrWithArity_mkProof_spec__0___redArg(v_a_3768_, v___x_3776_, v___f_3774_, v___x_3777_, v___x_3778_, v_a_3754_, v_a_3755_, v_a_3756_, v_a_3757_);
v___y_3779_ = _res.v0;
v___y_3780_ = _res.v1;
}
if (v___y_3780_ == 0)
{
struct lean_results_1 _res = {v___y_3779_, v___y_3780_};
return _res;
}
else
{
v_a_3760_ = v___y_3779_;
goto v___jp_3759_;
}
}
}
}
else
{
lean_object* v_a_3783_; 
lean_dec_ref(v_kinds_3753_);
lean_dec_ref(v_info_3752_);
lean_dec_ref(v_f_3751_);
v_a_3783_ = lean_ctor_get(v___x_3767_, 0);
lean_inc(v_a_3783_);
lean_dec_ref_known(v___x_3767_, 1);
v_a_3760_ = v_a_3783_;
goto v___jp_3759_;
}
v___jp_3759_:
{
uint8_t v___x_3761_; 
v___x_3761_ = l_Lean_Exception_isInterrupt(v_a_3760_);
if (v___x_3761_ == 0)
{
uint8_t v___x_3762_; 
lean_inc_ref(v_a_3760_);
v___x_3762_ = l_Lean_Exception_isRuntime(v_a_3760_);
if (v___x_3762_ == 0)
{
lean_object* v___x_3763_; uint8_t v_tag_3764_; 
lean_dec_ref(v_a_3760_);
v___x_3763_ = lean_box(0);
v_tag_3764_ = 0;
struct lean_results_1 _res = {v___x_3763_, v_tag_3764_};
return _res;
}
else
{
uint8_t v_tag_3765_; 
v_tag_3765_ = 1;
struct lean_results_1 _res = {v_a_3760_, v_tag_3765_};
return _res;
}
}
else
{
uint8_t v_tag_3766_; 
v_tag_3766_ = 1;
struct lean_results_1 _res = {v_a_3760_, v_tag_3766_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f___boxed(lean_object* v_subsingletonInstImplicitRhs_3784_, lean_object* v_f_3785_, lean_object* v_info_3786_, lean_object* v_kinds_3787_, lean_object* v_a_3788_, lean_object* v_a_3789_, lean_object* v_a_3790_, lean_object* v_a_3791_, lean_object* v_a_3792_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3793_; lean_object* v_res_3794_; 
v_subsingletonInstImplicitRhs_boxed_3793_ = lean_unbox(v_subsingletonInstImplicitRhs_3784_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f(v_subsingletonInstImplicitRhs_boxed_3793_, v_f_3785_, v_info_3786_, v_kinds_3787_, v_a_3788_, v_a_3789_, v_a_3790_, v_a_3791_);
v_res_3794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3794_, 0, _res.v0);
}
lean_dec(v_a_3791_);
lean_dec_ref(v_a_3790_);
lean_dec(v_a_3789_);
lean_dec_ref(v_a_3788_);
return v_res_3794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0(size_t v_sz_3795_, size_t v_i_3796_, lean_object* v_bs_3797_){
_start:
{
uint8_t v___x_3798_; 
v___x_3798_ = lean_usize_dec_lt(v_i_3796_, v_sz_3795_);
if (v___x_3798_ == 0)
{
return v_bs_3797_;
}
else
{
lean_object* v_v_3799_; lean_object* v___x_3800_; lean_object* v_bs_x27_3801_; uint8_t v___y_3803_; uint8_t v___x_3809_; 
v_v_3799_ = lean_array_uget(v_bs_3797_, v_i_3796_);
v___x_3800_ = lean_unsigned_to_nat(0u);
v_bs_x27_3801_ = lean_array_uset(v_bs_3797_, v_i_3796_, v___x_3800_);
v___x_3809_ = lean_unbox(v_v_3799_);
switch(v___x_3809_)
{
case 3:
{
uint8_t v___x_3810_; 
lean_dec(v_v_3799_);
v___x_3810_ = 0;
v___y_3803_ = v___x_3810_;
goto v___jp_3802_;
}
case 5:
{
uint8_t v___x_3811_; 
lean_dec(v_v_3799_);
v___x_3811_ = 0;
v___y_3803_ = v___x_3811_;
goto v___jp_3802_;
}
default: 
{
uint8_t v___x_3812_; 
v___x_3812_ = lean_unbox(v_v_3799_);
lean_dec(v_v_3799_);
v___y_3803_ = v___x_3812_;
goto v___jp_3802_;
}
}
v___jp_3802_:
{
size_t v___x_3804_; size_t v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; 
v___x_3804_ = ((size_t)1ULL);
v___x_3805_ = lean_usize_add(v_i_3796_, v___x_3804_);
v___x_3806_ = lean_box(v___y_3803_);
v___x_3807_ = lean_array_uset(v_bs_x27_3801_, v_i_3796_, v___x_3806_);
v_i_3796_ = v___x_3805_;
v_bs_3797_ = v___x_3807_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0___boxed(lean_object* v_sz_3813_, lean_object* v_i_3814_, lean_object* v_bs_3815_){
_start:
{
size_t v_sz_boxed_3816_; size_t v_i_boxed_3817_; lean_object* v_res_3818_; 
v_sz_boxed_3816_ = lean_unbox_usize(v_sz_3813_);
lean_dec(v_sz_3813_);
v_i_boxed_3817_ = lean_unbox_usize(v_i_3814_);
lean_dec(v_i_3814_);
v_res_3818_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0(v_sz_boxed_3816_, v_i_boxed_3817_, v_bs_3815_);
return v_res_3818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpCore_x3f(lean_object* v_f_3819_, lean_object* v_info_3820_, lean_object* v_kinds_3821_, uint8_t v_subsingletonInstImplicitRhs_3822_, lean_object* v_a_3823_, lean_object* v_a_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_){
_start:
{
lean_object* v___y_3828_; uint8_t v___y_3829_; 
lean_inc_ref(v_kinds_3821_);
lean_inc_ref(v_info_3820_);
lean_inc_ref(v_f_3819_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f(v_subsingletonInstImplicitRhs_3822_, v_f_3819_, v_info_3820_, v_kinds_3821_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_);
v___y_3828_ = _res.v0;
v___y_3829_ = _res.v1;
}
if (v___y_3829_ == 0)
{
if (lean_obj_tag(v___y_3828_) == 1)
{
lean_dec_ref(v_kinds_3821_);
lean_dec_ref(v_info_3820_);
lean_dec_ref(v_f_3819_);
struct lean_results_1 _res = {v___y_3828_, v___y_3829_};
return _res;
}
else
{
uint8_t v___x_3830_; 
lean_dec(v___y_3828_);
v___x_3830_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_hasCastLike(v_kinds_3821_);
if (v___x_3830_ == 0)
{
lean_object* v___x_3831_; uint8_t v_tag_3832_; 
lean_dec_ref(v_kinds_3821_);
lean_dec_ref(v_info_3820_);
lean_dec_ref(v_f_3819_);
v___x_3831_ = lean_box(0);
v_tag_3832_ = 0;
struct lean_results_1 _res = {v___x_3831_, v_tag_3832_};
return _res;
}
else
{
size_t v_sz_3833_; size_t v___x_3834_; lean_object* v___x_3835_; 
v_sz_3833_ = lean_array_size(v_kinds_3821_);
v___x_3834_ = ((size_t)0ULL);
v___x_3835_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_mkCongrSimpCore_x3f_spec__0(v_sz_3833_, v___x_3834_, v_kinds_3821_);
return l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mk_x3f(v_subsingletonInstImplicitRhs_3822_, v_f_3819_, v_info_3820_, v___x_3835_, v_a_3823_, v_a_3824_, v_a_3825_, v_a_3826_);
}
}
}
else
{
lean_dec_ref(v_kinds_3821_);
lean_dec_ref(v_info_3820_);
lean_dec_ref(v_f_3819_);
struct lean_results_1 _res = {v___y_3828_, v___y_3829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpCore_x3f___boxed(lean_object* v_f_3838_, lean_object* v_info_3839_, lean_object* v_kinds_3840_, lean_object* v_subsingletonInstImplicitRhs_3841_, lean_object* v_a_3842_, lean_object* v_a_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3847_; lean_object* v_res_3848_; 
v_subsingletonInstImplicitRhs_boxed_3847_ = lean_unbox(v_subsingletonInstImplicitRhs_3841_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpCore_x3f(v_f_3838_, v_info_3839_, v_kinds_3840_, v_subsingletonInstImplicitRhs_boxed_3847_, v_a_3842_, v_a_3843_, v_a_3844_, v_a_3845_);
v_res_3848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3848_, 0, _res.v0);
}
lean_dec(v_a_3845_);
lean_dec_ref(v_a_3844_);
lean_dec(v_a_3843_);
lean_dec_ref(v_a_3842_);
return v_res_3848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimp_x3f(lean_object* v_f_3849_, uint8_t v_subsingletonInstImplicitRhs_3850_, lean_object* v_maxArgs_x3f_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_){
_start:
{
lean_object* v___y_3857_; uint8_t v___y_3858_; lean_object* v___x_3859_; lean_object* v___y_3860_; uint8_t v___y_3861_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCast_spec__4___redArg(v_f_3849_, v_a_3853_);
v___y_3857_ = _res.v0;
v___y_3858_ = _res.v1;
}
v___x_3859_ = l_Lean_Expr_cleanupAnnotations(v___y_3857_);
lean_dec(v___y_3857_);
lean_inc_ref(v___x_3859_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v___x_3859_, v_maxArgs_x3f_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_);
v___y_3860_ = _res.v0;
v___y_3861_ = _res.v1;
}
if (v___y_3861_ == 0)
{
lean_object* v___y_3862_; uint8_t v___y_3863_; 
lean_inc_ref(v___x_3859_);
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKinds(v___x_3859_, v___y_3860_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_);
v___y_3862_ = _res.v0;
v___y_3863_ = _res.v1;
}
if (v___y_3863_ == 0)
{
return l_Lean_Meta_mkCongrSimpCore_x3f(v___x_3859_, v___y_3860_, v___y_3862_, v_subsingletonInstImplicitRhs_3850_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_);
}
else
{
uint8_t v_tag_3866_; 
lean_dec(v___y_3860_);
lean_dec_ref(v___x_3859_);
v_tag_3866_ = 1;
struct lean_results_1 _res = {v___y_3862_, v_tag_3866_};
return _res;
}
}
else
{
uint8_t v_tag_3867_; 
lean_dec_ref(v___x_3859_);
v_tag_3867_ = 1;
struct lean_results_1 _res = {v___y_3860_, v_tag_3867_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimp_x3f___boxed(lean_object* v_f_3868_, lean_object* v_subsingletonInstImplicitRhs_3869_, lean_object* v_maxArgs_x3f_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_, lean_object* v_a_3873_, lean_object* v_a_3874_, lean_object* v_a_3875_){
_start:
{
uint8_t v_subsingletonInstImplicitRhs_boxed_3876_; lean_object* v_res_3877_; 
v_subsingletonInstImplicitRhs_boxed_3876_ = lean_unbox(v_subsingletonInstImplicitRhs_3869_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimp_x3f(v_f_3868_, v_subsingletonInstImplicitRhs_boxed_3876_, v_maxArgs_x3f_3870_, v_a_3871_, v_a_3872_, v_a_3873_, v_a_3874_);
v_res_3877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3877_, 0, _res.v0);
}
lean_dec(v_a_3874_);
lean_dec_ref(v_a_3873_);
lean_dec(v_a_3872_);
lean_dec_ref(v_a_3871_);
return v_res_3877_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_isHCongrReservedNameSuffix(lean_object* v_s_3882_){
_start:
{
lean_object* v___x_3883_; lean_object* v___x_3884_; uint8_t v___x_3885_; 
v___x_3883_ = lean_string_utf8_byte_size(v_s_3882_);
v___x_3884_ = lean_unsigned_to_nat(7u);
v___x_3885_ = lean_nat_dec_le(v___x_3884_, v___x_3883_);
if (v___x_3885_ == 0)
{
lean_dec_ref(v_s_3882_);
return v___x_3885_;
}
else
{
lean_object* v___x_3886_; lean_object* v___x_3887_; uint8_t v___x_3888_; 
v___x_3886_ = ((lean_object*)(l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0));
v___x_3887_ = lean_unsigned_to_nat(0u);
v___x_3888_ = lean_string_memcmp(v_s_3882_, v___x_3886_, v___x_3887_, v___x_3887_, v___x_3884_);
if (v___x_3888_ == 0)
{
lean_dec_ref(v_s_3882_);
return v___x_3888_;
}
else
{
lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; uint8_t v___x_3892_; 
lean_inc_ref(v_s_3882_);
v___x_3889_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3889_, 0, v_s_3882_);
lean_ctor_set(v___x_3889_, 1, v___x_3887_);
lean_ctor_set(v___x_3889_, 2, v___x_3883_);
v___x_3890_ = l_String_Slice_Pos_nextn(v___x_3889_, v___x_3887_, v___x_3884_);
lean_dec_ref_known(v___x_3889_, 3);
v___x_3891_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3891_, 0, v_s_3882_);
lean_ctor_set(v___x_3891_, 1, v___x_3890_);
lean_ctor_set(v___x_3891_, 2, v___x_3883_);
v___x_3892_ = l_String_Slice_isNat(v___x_3891_);
lean_dec_ref_known(v___x_3891_, 3);
return v___x_3892_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isHCongrReservedNameSuffix___boxed(lean_object* v_s_3893_){
_start:
{
uint8_t v_res_3894_; lean_object* v_r_3895_; 
v_res_3894_ = l_Lean_Meta_isHCongrReservedNameSuffix(v_s_3893_);
v_r_3895_ = lean_box(v_res_3894_);
return v_r_3895_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; 
v___x_3945_ = lean_unsigned_to_nat(3482611248u);
v___x_3946_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_3947_ = l_Lean_Name_num___override(v___x_3946_, v___x_3945_);
return v___x_3947_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v___x_3949_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_3950_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_);
v___x_3951_ = l_Lean_Name_str___override(v___x_3950_, v___x_3949_);
return v___x_3951_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; 
v___x_3953_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_3954_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_);
v___x_3955_ = l_Lean_Name_str___override(v___x_3954_, v___x_3953_);
return v___x_3955_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v___x_3956_ = lean_unsigned_to_nat(2u);
v___x_3957_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_);
v___x_3958_ = l_Lean_Name_num___override(v___x_3957_, v___x_3956_);
return v___x_3958_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3960_; uint8_t v___x_3961_; lean_object* v___x_3962_; 
v___x_3960_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_3961_ = 0;
v___x_3962_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_3960_, v___x_3961_, v___x_3962_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2____boxed(lean_object* v_a_3965_){
_start:
{
lean_object* v_res_3966_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_();
v_res_3966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3966_, 0, _res.v0);
}
return v_res_3966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2(lean_object* v_env_3967_, lean_object* v_as_3968_, size_t v_i_3969_, size_t v_stop_3970_, lean_object* v_b_3971_){
_start:
{
lean_object* v___y_3973_; uint8_t v___x_3977_; 
v___x_3977_ = lean_usize_dec_eq(v_i_3969_, v_stop_3970_);
if (v___x_3977_ == 0)
{
lean_object* v___x_3978_; lean_object* v_fst_3979_; uint8_t v___x_3980_; 
v___x_3978_ = lean_array_uget_borrowed(v_as_3968_, v_i_3969_);
v_fst_3979_ = lean_ctor_get(v___x_3978_, 0);
v___x_3980_ = l_Lean_Environment_contains(v_env_3967_, v_fst_3979_, v___x_3977_);
if (v___x_3980_ == 0)
{
v___y_3973_ = v_b_3971_;
goto v___jp_3972_;
}
else
{
lean_object* v___x_3981_; 
lean_inc(v___x_3978_);
v___x_3981_ = lean_array_push(v_b_3971_, v___x_3978_);
v___y_3973_ = v___x_3981_;
goto v___jp_3972_;
}
}
else
{
return v_b_3971_;
}
v___jp_3972_:
{
size_t v___x_3974_; size_t v___x_3975_; 
v___x_3974_ = ((size_t)1ULL);
v___x_3975_ = lean_usize_add(v_i_3969_, v___x_3974_);
v_i_3969_ = v___x_3975_;
v_b_3971_ = v___y_3973_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2___boxed(lean_object* v_env_3982_, lean_object* v_as_3983_, lean_object* v_i_3984_, lean_object* v_stop_3985_, lean_object* v_b_3986_){
_start:
{
size_t v_i_boxed_3987_; size_t v_stop_boxed_3988_; lean_object* v_res_3989_; 
v_i_boxed_3987_ = lean_unbox_usize(v_i_3984_);
lean_dec(v_i_3984_);
v_stop_boxed_3988_ = lean_unbox_usize(v_stop_3985_);
lean_dec(v_stop_3985_);
v_res_3989_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2(v_env_3982_, v_as_3983_, v_i_boxed_3987_, v_stop_boxed_3988_, v_b_3986_);
lean_dec_ref(v_as_3983_);
lean_dec_ref(v_env_3982_);
return v_res_3989_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1(lean_object* v_env_3990_, lean_object* v_as_3991_, size_t v_i_3992_, size_t v_stop_3993_, lean_object* v_b_3994_){
_start:
{
lean_object* v___y_3996_; uint8_t v___x_4000_; 
v___x_4000_ = lean_usize_dec_eq(v_i_3992_, v_stop_3993_);
if (v___x_4000_ == 0)
{
lean_object* v___x_4001_; lean_object* v_fst_4002_; uint8_t v___x_4003_; lean_object* v___x_4004_; uint8_t v___x_4005_; 
v___x_4001_ = lean_array_uget_borrowed(v_as_3991_, v_i_3992_);
v_fst_4002_ = lean_ctor_get(v___x_4001_, 0);
v___x_4003_ = 1;
lean_inc_ref(v_env_3990_);
v___x_4004_ = l_Lean_Environment_setExporting(v_env_3990_, v___x_4003_);
v___x_4005_ = l_Lean_Environment_contains(v___x_4004_, v_fst_4002_, v___x_4003_);
lean_dec_ref(v___x_4004_);
if (v___x_4005_ == 0)
{
v___y_3996_ = v_b_3994_;
goto v___jp_3995_;
}
else
{
lean_object* v___x_4006_; 
lean_inc(v___x_4001_);
v___x_4006_ = lean_array_push(v_b_3994_, v___x_4001_);
v___y_3996_ = v___x_4006_;
goto v___jp_3995_;
}
}
else
{
lean_dec_ref(v_env_3990_);
return v_b_3994_;
}
v___jp_3995_:
{
size_t v___x_3997_; size_t v___x_3998_; 
v___x_3997_ = ((size_t)1ULL);
v___x_3998_ = lean_usize_add(v_i_3992_, v___x_3997_);
v_i_3992_ = v___x_3998_;
v_b_3994_ = v___y_3996_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_4007_, lean_object* v_as_4008_, lean_object* v_i_4009_, lean_object* v_stop_4010_, lean_object* v_b_4011_){
_start:
{
size_t v_i_boxed_4012_; size_t v_stop_boxed_4013_; lean_object* v_res_4014_; 
v_i_boxed_4012_ = lean_unbox_usize(v_i_4009_);
lean_dec(v_i_4009_);
v_stop_boxed_4013_ = lean_unbox_usize(v_stop_4010_);
lean_dec(v_stop_4010_);
v_res_4014_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1(v_env_4007_, v_as_4008_, v_i_boxed_4012_, v_stop_boxed_4013_, v_b_4011_);
lean_dec_ref(v_as_4008_);
return v_res_4014_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_init_4015_, lean_object* v_x_4016_){
_start:
{
if (!lean_is_scalar(v_x_4016_))
{
lean_object* v_k_4017_; lean_object* v_v_4018_; lean_object* v_l_4019_; lean_object* v_r_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; 
v_k_4017_ = lean_ctor_get(v_x_4016_, 1);
v_v_4018_ = lean_ctor_get(v_x_4016_, 2);
v_l_4019_ = lean_ctor_get(v_x_4016_, 3);
v_r_4020_ = lean_ctor_get(v_x_4016_, 4);
v___x_4021_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(v_init_4015_, v_l_4019_);
lean_inc(v_v_4018_);
lean_inc(v_k_4017_);
v___x_4022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4022_, 0, v_k_4017_);
lean_ctor_set(v___x_4022_, 1, v_v_4018_);
v___x_4023_ = lean_array_push(v___x_4021_, v___x_4022_);
v_init_4015_ = v___x_4023_;
v_x_4016_ = v_r_4020_;
goto _start;
}
else
{
return v_init_4015_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_init_4025_, lean_object* v_x_4026_){
_start:
{
lean_object* v_res_4027_; 
v_res_4027_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(v_init_4025_, v_x_4026_);
lean_dec(v_x_4026_);
return v_res_4027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_(lean_object* v_env_4032_, lean_object* v_s_4033_){
_start:
{
lean_object* v___x_4034_; lean_object* v___y_4036_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; uint8_t v___x_4049_; 
v___x_4034_ = lean_unsigned_to_nat(0u);
v___x_4045_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4046_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(v___x_4045_, v_s_4033_);
v___x_4047_ = lean_array_get_size(v___x_4046_);
v___x_4048_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4049_ = lean_nat_dec_lt(v___x_4034_, v___x_4047_);
if (v___x_4049_ == 0)
{
lean_dec_ref(v___x_4046_);
v___y_4036_ = v___x_4048_;
goto v___jp_4035_;
}
else
{
size_t v___x_4050_; size_t v___x_4051_; lean_object* v___x_4052_; 
v___x_4050_ = ((size_t)0ULL);
v___x_4051_ = lean_usize_of_nat(v___x_4047_);
v___x_4052_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__2(v_env_4032_, v___x_4046_, v___x_4050_, v___x_4051_, v___x_4048_);
lean_dec_ref(v___x_4046_);
v___y_4036_ = v___x_4052_;
goto v___jp_4035_;
}
v___jp_4035_:
{
lean_object* v___x_4037_; lean_object* v___x_4038_; uint8_t v___x_4039_; 
v___x_4037_ = lean_array_get_size(v___y_4036_);
v___x_4038_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4039_ = lean_nat_dec_lt(v___x_4034_, v___x_4037_);
if (v___x_4039_ == 0)
{
lean_object* v___x_4040_; 
lean_dec_ref(v_env_4032_);
v___x_4040_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4040_, 0, v___x_4038_);
lean_ctor_set(v___x_4040_, 1, v___x_4038_);
lean_ctor_set(v___x_4040_, 2, v___y_4036_);
return v___x_4040_;
}
else
{
size_t v___x_4041_; size_t v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
v___x_4041_ = ((size_t)0ULL);
v___x_4042_ = lean_usize_of_nat(v___x_4037_);
v___x_4043_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__1(v_env_4032_, v___y_4036_, v___x_4041_, v___x_4042_, v___x_4038_);
lean_inc_ref(v___x_4043_);
v___x_4044_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4044_, 0, v___x_4043_);
lean_ctor_set(v___x_4044_, 1, v___x_4043_);
lean_ctor_set(v___x_4044_, 2, v___y_4036_);
return v___x_4044_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed(lean_object* v_env_4053_, lean_object* v_s_4054_){
_start:
{
lean_object* v_res_4055_; 
v_res_4055_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_(v_env_4053_, v_s_4054_);
lean_dec(v_s_4054_);
return v_res_4055_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4065_; lean_object* v___x_4066_; lean_object* v___x_4067_; uint8_t v___x_4068_; 
v___f_4065_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4066_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4067_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_));
v___x_4068_ = 0;
return l_Lean_mkMapDeclarationExtension___redArg(v___x_4066_, v___x_4067_, v___x_4068_, v___f_4065_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed(lean_object* v_a_4071_){
_start:
{
lean_object* v_res_4072_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2_();
v_res_4072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4072_, 0, _res.v0);
}
return v_res_4072_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0(lean_object* v_init_4073_, lean_object* v_t_4074_){
_start:
{
lean_object* v___x_4075_; 
v___x_4075_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0_spec__0(v_init_4073_, v_t_4074_);
return v___x_4075_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0___boxed(lean_object* v_init_4076_, lean_object* v_t_4077_){
_start:
{
lean_object* v_res_4078_; 
v_res_4078_ = l_Std_DTreeMap_Internal_Impl_foldl___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2__spec__0(v_init_4076_, v_t_4077_);
lean_dec(v_t_4077_);
return v_res_4078_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_isCongrReservedNameSuffix(lean_object* v_s_4079_){
_start:
{
uint8_t v___x_4080_; 
lean_inc_ref(v_s_4079_);
v___x_4080_ = l_Lean_Meta_isHCongrReservedNameSuffix(v_s_4079_);
if (v___x_4080_ == 0)
{
lean_object* v___x_4081_; uint8_t v___x_4082_; 
v___x_4081_ = ((lean_object*)(l_Lean_Meta_congrSimpSuffix___closed__0));
v___x_4082_ = lean_string_dec_eq(v_s_4079_, v___x_4081_);
lean_dec_ref(v_s_4079_);
return v___x_4082_;
}
else
{
lean_dec_ref(v_s_4079_);
return v___x_4080_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isCongrReservedNameSuffix___boxed(lean_object* v_s_4083_){
_start:
{
uint8_t v_res_4084_; lean_object* v_r_4085_; 
v_res_4084_ = l_Lean_Meta_isCongrReservedNameSuffix(v_s_4083_);
v_r_4085_ = lean_box(v_res_4084_);
return v_r_4085_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_(lean_object* v_env_4086_, lean_object* v_n_4087_){
_start:
{
if (lean_obj_tag(v_n_4087_) == 1)
{
lean_object* v_pre_4088_; lean_object* v_str_4089_; uint8_t v___x_4090_; 
v_pre_4088_ = lean_ctor_get(v_n_4087_, 0);
lean_inc(v_pre_4088_);
v_str_4089_ = lean_ctor_get(v_n_4087_, 1);
lean_inc_ref(v_str_4089_);
lean_dec_ref_known(v_n_4087_, 2);
v___x_4090_ = l_Lean_Meta_isCongrReservedNameSuffix(v_str_4089_);
if (v___x_4090_ == 0)
{
lean_dec(v_pre_4088_);
return v___x_4090_;
}
else
{
uint8_t v___x_4091_; 
v___x_4091_ = l_Lean_Environment_contains(v_env_4086_, v_pre_4088_, v___x_4090_);
lean_dec(v_pre_4088_);
return v___x_4091_;
}
}
else
{
uint8_t v___x_4092_; 
lean_dec(v_n_4087_);
v___x_4092_ = 0;
return v___x_4092_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed(lean_object* v_env_4093_, lean_object* v_n_4094_){
_start:
{
uint8_t v_res_4095_; lean_object* v_r_4096_; 
v_res_4095_ = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_(v_env_4093_, v_n_4094_);
lean_dec_ref(v_env_4093_);
v_r_4096_ = lean_box(v_res_4095_);
return v_r_4096_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4100_; lean_object* v___x_4101_; 
v___f_4100_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_));
v___x_4101_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_));
return l_Lean_registerReservedNamePredicate(v___x_4101_, v___f_4100_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed(lean_object* v_a_4104_){
_start:
{
lean_object* v_res_4105_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2_();
v_res_4105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4105_, 0, _res.v0);
}
return v_res_4105_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_4106_; lean_object* v___x_4107_; 
v___x_4106_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_4107_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4107_, 0, v___x_4106_);
return v___x_4107_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg(){
_start:
{
lean_object* v___x_4109_; 
v___x_4109_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___closed__0);
return v___x_4109_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v___dummy_4110_){
_start:
{
lean_object* v_res_4111_; 
v_res_4111_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg();
return v_res_4111_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0(void){
_start:
{
lean_object* v___x_4112_; 
v___x_4112_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___redArg();
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_4113_){
_start:
{
lean_object* v___x_4114_; 
v___x_4114_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0);
return v___x_4114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg(lean_object* v_thm_4115_, lean_object* v___y_4116_){
_start:
{
lean_object* v___x_4118_; lean_object* v_env_4119_; lean_object* v_toConstantVal_4120_; lean_object* v_value_4121_; lean_object* v_all_4122_; lean_object* v_type_4129_; uint8_t v___x_4130_; 
v___x_4118_ = lean_st_ref_get(v___y_4116_);
v_env_4119_ = lean_ctor_get(v___x_4118_, 0);
lean_inc_ref_n(v_env_4119_, 2);
lean_dec(v___x_4118_);
v_toConstantVal_4120_ = lean_ctor_get(v_thm_4115_, 0);
v_value_4121_ = lean_ctor_get(v_thm_4115_, 1);
v_all_4122_ = lean_ctor_get(v_thm_4115_, 2);
v_type_4129_ = lean_ctor_get(v_toConstantVal_4120_, 2);
v___x_4130_ = l_Lean_Environment_hasUnsafe(v_env_4119_, v_type_4129_);
if (v___x_4130_ == 0)
{
uint8_t v___x_4131_; 
v___x_4131_ = l_Lean_Environment_hasUnsafe(v_env_4119_, v_value_4121_);
if (v___x_4131_ == 0)
{
lean_object* v___x_4132_; uint8_t v_tag_4133_; 
v___x_4132_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_4132_, 0, v_thm_4115_);
v_tag_4133_ = 0;
struct lean_results_1 _res = {v___x_4132_, v_tag_4133_};
return _res;
}
else
{
lean_inc(v_all_4122_);
lean_inc_ref(v_value_4121_);
lean_inc_ref(v_toConstantVal_4120_);
lean_dec_ref(v_thm_4115_);
goto v___jp_4123_;
}
}
else
{
lean_inc(v_all_4122_);
lean_inc_ref(v_value_4121_);
lean_inc_ref(v_toConstantVal_4120_);
lean_dec_ref(v_env_4119_);
lean_dec_ref(v_thm_4115_);
goto v___jp_4123_;
}
v___jp_4123_:
{
lean_object* v___x_4124_; uint8_t v___x_4125_; lean_object* v___x_4126_; lean_object* v___x_4127_; uint8_t v_tag_4128_; 
v___x_4124_ = lean_box(0);
v___x_4125_ = 0;
v___x_4126_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_4126_, 0, v_toConstantVal_4120_);
lean_ctor_set(v___x_4126_, 1, v_value_4121_);
lean_ctor_set(v___x_4126_, 2, v___x_4124_);
lean_ctor_set(v___x_4126_, 3, v_all_4122_);
lean_ctor_set_uint8(v___x_4126_, sizeof(void*)*4, v___x_4125_);
v___x_4127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4127_, 0, v___x_4126_);
v_tag_4128_ = 0;
struct lean_results_1 _res = {v___x_4127_, v_tag_4128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg___boxed(lean_object* v_thm_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_){
_start:
{
lean_object* v_res_4137_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg(v_thm_4134_, v___y_4135_);
v_res_4137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4137_, 0, _res.v0);
}
lean_dec(v___y_4135_);
return v_res_4137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3(lean_object* v_thm_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_){
_start:
{
return l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg(v_thm_4138_, v___y_4142_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___boxed(lean_object* v_thm_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_, lean_object* v___y_4150_, lean_object* v___y_4151_){
_start:
{
lean_object* v_res_4152_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3(v_thm_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_);
v_res_4152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4152_, 0, _res.v0);
}
lean_dec(v___y_4150_);
lean_dec_ref(v___y_4149_);
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
return v_res_4152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4(lean_object* v_cls_4156_, lean_object* v_msg_4157_, lean_object* v___y_4158_, lean_object* v___y_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_){
_start:
{
lean_object* v_ref_4163_; lean_object* v___y_4164_; uint8_t v___y_4165_; lean_object* v___x_4166_; lean_object* v_traceState_4167_; lean_object* v_env_4168_; lean_object* v_nextMacroScope_4169_; lean_object* v_ngen_4170_; lean_object* v_auxDeclNGen_4171_; lean_object* v_cache_4172_; lean_object* v_recordedDeps_4173_; lean_object* v_messages_4174_; lean_object* v_infoState_4175_; lean_object* v_snapshotTasks_4176_; lean_object* v___x_4178_; uint8_t v_isShared_4179_; uint8_t v_isSharedCheck_4204_; 
v_ref_4163_ = lean_ctor_get(v___y_4160_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_mkHCongrWithArity_spec__0_spec__0(v_msg_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_);
v___y_4164_ = _res.v0;
v___y_4165_ = _res.v1;
}
v___x_4166_ = lean_st_ref_take(v___y_4161_);
v_traceState_4167_ = lean_ctor_get(v___x_4166_, 4);
v_env_4168_ = lean_ctor_get(v___x_4166_, 0);
v_nextMacroScope_4169_ = lean_ctor_get(v___x_4166_, 1);
v_ngen_4170_ = lean_ctor_get(v___x_4166_, 2);
v_auxDeclNGen_4171_ = lean_ctor_get(v___x_4166_, 3);
v_cache_4172_ = lean_ctor_get(v___x_4166_, 5);
v_recordedDeps_4173_ = lean_ctor_get(v___x_4166_, 6);
v_messages_4174_ = lean_ctor_get(v___x_4166_, 7);
v_infoState_4175_ = lean_ctor_get(v___x_4166_, 8);
v_snapshotTasks_4176_ = lean_ctor_get(v___x_4166_, 9);
v_isSharedCheck_4204_ = !lean_is_exclusive(v___x_4166_);
if (v_isSharedCheck_4204_ == 0)
{
v___x_4178_ = v___x_4166_;
v_isShared_4179_ = v_isSharedCheck_4204_;
goto v_resetjp_4177_;
}
else
{
lean_inc(v_snapshotTasks_4176_);
lean_inc(v_infoState_4175_);
lean_inc(v_messages_4174_);
lean_inc(v_recordedDeps_4173_);
lean_inc(v_cache_4172_);
lean_inc(v_traceState_4167_);
lean_inc(v_auxDeclNGen_4171_);
lean_inc(v_ngen_4170_);
lean_inc(v_nextMacroScope_4169_);
lean_inc(v_env_4168_);
lean_dec(v___x_4166_);
v___x_4178_ = lean_box(0);
v_isShared_4179_ = v_isSharedCheck_4204_;
goto v_resetjp_4177_;
}
v_resetjp_4177_:
{
uint64_t v_tid_4180_; lean_object* v_traces_4181_; lean_object* v___x_4183_; uint8_t v_isShared_4184_; uint8_t v_isSharedCheck_4203_; 
v_tid_4180_ = lean_ctor_get_uint64(v_traceState_4167_, sizeof(void*)*1);
v_traces_4181_ = lean_ctor_get(v_traceState_4167_, 0);
v_isSharedCheck_4203_ = !lean_is_exclusive(v_traceState_4167_);
if (v_isSharedCheck_4203_ == 0)
{
v___x_4183_ = v_traceState_4167_;
v_isShared_4184_ = v_isSharedCheck_4203_;
goto v_resetjp_4182_;
}
else
{
lean_inc(v_traces_4181_);
lean_dec(v_traceState_4167_);
v___x_4183_ = lean_box(0);
v_isShared_4184_ = v_isSharedCheck_4203_;
goto v_resetjp_4182_;
}
v_resetjp_4182_:
{
lean_object* v___x_4185_; lean_object* v___x_4186_; double v___x_4187_; uint8_t v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4196_; 
v___x_4185_ = lean_box(0);
v___x_4186_ = lean_box(0);
v___x_4187_ = lean_float_of_bits(0ULL);
v___x_4188_ = 0;
v___x_4189_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__0));
v___x_4190_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4190_, 0, v_cls_4156_);
lean_ctor_set(v___x_4190_, 1, v___x_4186_);
lean_ctor_set(v___x_4190_, 2, v___x_4189_);
lean_ctor_set_float(v___x_4190_, sizeof(void*)*3, v___x_4187_);
lean_ctor_set_float(v___x_4190_, sizeof(void*)*3 + 8, v___x_4187_);
lean_ctor_set_uint8(v___x_4190_, sizeof(void*)*3 + 16, v___x_4188_);
v___x_4191_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___closed__1));
v___x_4192_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4192_, 0, v___x_4190_);
lean_ctor_set(v___x_4192_, 1, v___y_4164_);
lean_ctor_set(v___x_4192_, 2, v___x_4191_);
lean_inc(v_ref_4163_);
v___x_4193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4193_, 0, v_ref_4163_);
lean_ctor_set(v___x_4193_, 1, v___x_4192_);
v___x_4194_ = l_Lean_PersistentArray_push___redArg(v_traces_4181_, v___x_4193_);
if (v_isShared_4184_ == 0)
{
lean_ctor_set(v___x_4183_, 0, v___x_4194_);
v___x_4196_ = v___x_4183_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4202_; 
v_reuseFailAlloc_4202_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4202_, 0, v___x_4194_);
lean_ctor_set_uint64(v_reuseFailAlloc_4202_, sizeof(void*)*1, v_tid_4180_);
v___x_4196_ = v_reuseFailAlloc_4202_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
lean_object* v___x_4198_; 
if (v_isShared_4179_ == 0)
{
lean_ctor_set(v___x_4178_, 4, v___x_4196_);
v___x_4198_ = v___x_4178_;
goto v_reusejp_4197_;
}
else
{
lean_object* v_reuseFailAlloc_4201_; 
v_reuseFailAlloc_4201_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4201_, 0, v_env_4168_);
lean_ctor_set(v_reuseFailAlloc_4201_, 1, v_nextMacroScope_4169_);
lean_ctor_set(v_reuseFailAlloc_4201_, 2, v_ngen_4170_);
lean_ctor_set(v_reuseFailAlloc_4201_, 3, v_auxDeclNGen_4171_);
lean_ctor_set(v_reuseFailAlloc_4201_, 4, v___x_4196_);
lean_ctor_set(v_reuseFailAlloc_4201_, 5, v_cache_4172_);
lean_ctor_set(v_reuseFailAlloc_4201_, 6, v_recordedDeps_4173_);
lean_ctor_set(v_reuseFailAlloc_4201_, 7, v_messages_4174_);
lean_ctor_set(v_reuseFailAlloc_4201_, 8, v_infoState_4175_);
lean_ctor_set(v_reuseFailAlloc_4201_, 9, v_snapshotTasks_4176_);
v___x_4198_ = v_reuseFailAlloc_4201_;
goto v_reusejp_4197_;
}
v_reusejp_4197_:
{
lean_object* v___x_4199_; uint8_t v_tag_4200_; 
v___x_4199_ = lean_st_ref_put(v___y_4161_, v___x_4198_);
v_tag_4200_ = 0;
struct lean_results_1 _res = {v___x_4185_, v_tag_4200_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4___boxed(lean_object* v_cls_4205_, lean_object* v_msg_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_){
_start:
{
lean_object* v_res_4212_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4(v_cls_4205_, v_msg_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_);
v_res_4212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4212_, 0, _res.v0);
}
lean_dec(v___y_4210_);
lean_dec_ref(v___y_4209_);
lean_dec(v___y_4208_);
lean_dec_ref(v___y_4207_);
return v_res_4212_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4213_; lean_object* v___x_4214_; 
v___x_4213_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_4214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4214_, 0, v___x_4213_);
return v___x_4214_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4215_; lean_object* v___x_4216_; 
v___x_4215_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4216_, 0, v___x_4215_);
lean_ctor_set(v___x_4216_, 1, v___x_4215_);
return v___x_4216_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; 
v___x_4220_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_4221_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_));
v___x_4222_ = l_Lean_Name_append(v___x_4221_, v___x_4220_);
return v___x_4222_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4224_; lean_object* v___x_4225_; 
v___x_4224_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_));
v___x_4225_ = l_Lean_stringToMessageData(v___x_4224_);
return v___x_4225_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(lean_object* v_name_4226_, lean_object* v_argKinds_4227_, uint8_t v___x_4228_, lean_object* v___x_4229_, lean_object* v___x_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_){
_start:
{
lean_object* v___y_4275_; uint8_t v___y_4276_; lean_object* v___y_4277_; uint8_t v___y_4278_; 
{
struct lean_results_1 _res = l_Lean_mkThmOrUnsafeDef___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__3___redArg(v___x_4230_, v___y_4234_);
v___y_4275_ = _res.v0;
v___y_4276_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_addDecl(v___y_4275_, v___x_4228_, v___y_4233_, v___y_4234_);
v___y_4277_ = _res.v0;
v___y_4278_ = _res.v1;
}
if (v___y_4278_ == 0)
{
lean_object* v_toCold_4279_; lean_object* v_options_4280_; uint8_t v_hasTrace_4281_; 
lean_dec(v___y_4277_);
v_toCold_4279_ = lean_ctor_get(v___y_4233_, 0);
v_options_4280_ = lean_ctor_get(v_toCold_4279_, 2);
v_hasTrace_4281_ = lean_ctor_get_uint8(v_options_4280_, sizeof(void*)*1);
if (v_hasTrace_4281_ == 0)
{
goto v___jp_4236_;
}
else
{
lean_object* v_inheritedTraceOptions_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; uint8_t v___x_4285_; 
v_inheritedTraceOptions_4282_ = lean_ctor_get(v_toCold_4279_, 11);
v___x_4283_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_4284_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4285_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4282_, v_options_4280_, v___x_4284_);
if (v___x_4285_ == 0)
{
goto v___jp_4236_;
}
else
{
lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___y_4291_; uint8_t v___y_4292_; 
v___x_4286_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
lean_inc(v_name_4226_);
v___x_4287_ = l_Lean_MessageData_ofName(v_name_4226_);
v___x_4288_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4288_, 0, v___x_4286_);
lean_ctor_set(v___x_4288_, 1, v___x_4287_);
v___x_4289_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2___redArg___closed__3);
v___x_4290_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4290_, 0, v___x_4288_);
lean_ctor_set(v___x_4290_, 1, v___x_4289_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4(v___x_4283_, v___x_4290_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_);
v___y_4291_ = _res.v0;
v___y_4292_ = _res.v1;
}
if (v___y_4292_ == 0)
{
lean_dec(v___y_4291_);
goto v___jp_4236_;
}
else
{
lean_dec_ref(v___x_4229_);
lean_dec_ref(v_argKinds_4227_);
lean_dec(v_name_4226_);
struct lean_results_1 _res = {v___y_4291_, v___y_4292_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_4229_);
lean_dec_ref(v_argKinds_4227_);
lean_dec(v_name_4226_);
struct lean_results_1 _res = {v___y_4277_, v___y_4278_};
return _res;
}
v___jp_4236_:
{
lean_object* v___x_4237_; lean_object* v_env_4238_; lean_object* v_nextMacroScope_4239_; lean_object* v_ngen_4240_; lean_object* v_auxDeclNGen_4241_; lean_object* v_traceState_4242_; lean_object* v_recordedDeps_4243_; lean_object* v_messages_4244_; lean_object* v_infoState_4245_; lean_object* v_snapshotTasks_4246_; lean_object* v___x_4248_; uint8_t v_isShared_4249_; uint8_t v_isSharedCheck_4273_; 
v___x_4237_ = lean_st_ref_take(v___y_4234_);
v_env_4238_ = lean_ctor_get(v___x_4237_, 0);
v_nextMacroScope_4239_ = lean_ctor_get(v___x_4237_, 1);
v_ngen_4240_ = lean_ctor_get(v___x_4237_, 2);
v_auxDeclNGen_4241_ = lean_ctor_get(v___x_4237_, 3);
v_traceState_4242_ = lean_ctor_get(v___x_4237_, 4);
v_recordedDeps_4243_ = lean_ctor_get(v___x_4237_, 6);
v_messages_4244_ = lean_ctor_get(v___x_4237_, 7);
v_infoState_4245_ = lean_ctor_get(v___x_4237_, 8);
v_snapshotTasks_4246_ = lean_ctor_get(v___x_4237_, 9);
v_isSharedCheck_4273_ = !lean_is_exclusive(v___x_4237_);
if (v_isSharedCheck_4273_ == 0)
{
lean_object* v_unused_4274_; 
v_unused_4274_ = lean_ctor_get(v___x_4237_, 5);
lean_dec(v_unused_4274_);
v___x_4248_ = v___x_4237_;
v_isShared_4249_ = v_isSharedCheck_4273_;
goto v_resetjp_4247_;
}
else
{
lean_inc(v_snapshotTasks_4246_);
lean_inc(v_infoState_4245_);
lean_inc(v_messages_4244_);
lean_inc(v_recordedDeps_4243_);
lean_inc(v_traceState_4242_);
lean_inc(v_auxDeclNGen_4241_);
lean_inc(v_ngen_4240_);
lean_inc(v_nextMacroScope_4239_);
lean_inc(v_env_4238_);
lean_dec(v___x_4237_);
v___x_4248_ = lean_box(0);
v_isShared_4249_ = v_isSharedCheck_4273_;
goto v_resetjp_4247_;
}
v_resetjp_4247_:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4254_; 
v___x_4250_ = l_Lean_Meta_congrKindsExt;
v___x_4251_ = l_Lean_MapDeclarationExtension_insert___redArg(v___x_4250_, v_env_4238_, v_name_4226_, v_argKinds_4227_, v___x_4228_);
v___x_4252_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
if (v_isShared_4249_ == 0)
{
lean_ctor_set(v___x_4248_, 5, v___x_4252_);
lean_ctor_set(v___x_4248_, 0, v___x_4251_);
v___x_4254_ = v___x_4248_;
goto v_reusejp_4253_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v___x_4251_);
lean_ctor_set(v_reuseFailAlloc_4272_, 1, v_nextMacroScope_4239_);
lean_ctor_set(v_reuseFailAlloc_4272_, 2, v_ngen_4240_);
lean_ctor_set(v_reuseFailAlloc_4272_, 3, v_auxDeclNGen_4241_);
lean_ctor_set(v_reuseFailAlloc_4272_, 4, v_traceState_4242_);
lean_ctor_set(v_reuseFailAlloc_4272_, 5, v___x_4252_);
lean_ctor_set(v_reuseFailAlloc_4272_, 6, v_recordedDeps_4243_);
lean_ctor_set(v_reuseFailAlloc_4272_, 7, v_messages_4244_);
lean_ctor_set(v_reuseFailAlloc_4272_, 8, v_infoState_4245_);
lean_ctor_set(v_reuseFailAlloc_4272_, 9, v_snapshotTasks_4246_);
v___x_4254_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4253_;
}
v_reusejp_4253_:
{
lean_object* v___x_4255_; lean_object* v___x_4256_; lean_object* v_mctx_4257_; lean_object* v_zetaDeltaFVarIds_4258_; lean_object* v_postponed_4259_; lean_object* v_diag_4260_; lean_object* v___x_4262_; uint8_t v_isShared_4263_; uint8_t v_isSharedCheck_4270_; 
v___x_4255_ = lean_st_ref_put(v___y_4234_, v___x_4254_);
v___x_4256_ = lean_st_ref_take(v___y_4232_);
v_mctx_4257_ = lean_ctor_get(v___x_4256_, 0);
v_zetaDeltaFVarIds_4258_ = lean_ctor_get(v___x_4256_, 2);
v_postponed_4259_ = lean_ctor_get(v___x_4256_, 3);
v_diag_4260_ = lean_ctor_get(v___x_4256_, 4);
v_isSharedCheck_4270_ = !lean_is_exclusive(v___x_4256_);
if (v_isSharedCheck_4270_ == 0)
{
lean_object* v_unused_4271_; 
v_unused_4271_ = lean_ctor_get(v___x_4256_, 1);
lean_dec(v_unused_4271_);
v___x_4262_ = v___x_4256_;
v_isShared_4263_ = v_isSharedCheck_4270_;
goto v_resetjp_4261_;
}
else
{
lean_inc(v_diag_4260_);
lean_inc(v_postponed_4259_);
lean_inc(v_zetaDeltaFVarIds_4258_);
lean_inc(v_mctx_4257_);
lean_dec(v___x_4256_);
v___x_4262_ = lean_box(0);
v_isShared_4263_ = v_isSharedCheck_4270_;
goto v_resetjp_4261_;
}
v_resetjp_4261_:
{
lean_object* v___x_4264_; lean_object* v___x_4266_; 
v___x_4264_ = lean_box(0);
if (v_isShared_4263_ == 0)
{
lean_ctor_set(v___x_4262_, 1, v___x_4229_);
v___x_4266_ = v___x_4262_;
goto v_reusejp_4265_;
}
else
{
lean_object* v_reuseFailAlloc_4269_; 
v_reuseFailAlloc_4269_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4269_, 0, v_mctx_4257_);
lean_ctor_set(v_reuseFailAlloc_4269_, 1, v___x_4229_);
lean_ctor_set(v_reuseFailAlloc_4269_, 2, v_zetaDeltaFVarIds_4258_);
lean_ctor_set(v_reuseFailAlloc_4269_, 3, v_postponed_4259_);
lean_ctor_set(v_reuseFailAlloc_4269_, 4, v_diag_4260_);
v___x_4266_ = v_reuseFailAlloc_4269_;
goto v_reusejp_4265_;
}
v_reusejp_4265_:
{
lean_object* v___x_4267_; uint8_t v_tag_4268_; 
v___x_4267_ = lean_st_ref_put(v___y_4232_, v___x_4266_);
v_tag_4268_ = 0;
struct lean_results_1 _res = {v___x_4264_, v_tag_4268_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object* v_name_4293_, lean_object* v_argKinds_4294_, lean_object* v___x_4295_, lean_object* v___x_4296_, lean_object* v___x_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
uint8_t v___x_11475__boxed_4303_; lean_object* v_res_4304_; 
v___x_11475__boxed_4303_ = lean_unbox(v___x_4295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(v_name_4293_, v_argKinds_4294_, v___x_11475__boxed_4303_, v___x_4296_, v___x_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_);
v_res_4304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4304_, 0, _res.v0);
}
lean_dec(v___y_4301_);
lean_dec_ref(v___y_4300_);
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
return v_res_4304_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4305_; lean_object* v___x_4306_; 
v___x_4305_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_4306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4306_, 0, v___x_4305_);
return v___x_4306_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_4308_; 
v___x_4308_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0);
return v___x_4308_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v___dummy_4309_){
_start:
{
lean_object* v_res_4310_; 
v_res_4310_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg();
return v_res_4310_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__2(lean_object* v_a_4311_, lean_object* v_a_4312_){
_start:
{
if (!lean_is_scalar(v_a_4311_))
{
lean_object* v_head_4314_; lean_object* v_tail_4315_; lean_object* v___x_4317_; uint8_t v_isShared_4318_; uint8_t v_isSharedCheck_4324_; 
v_head_4314_ = lean_ctor_get(v_a_4311_, 0);
v_tail_4315_ = lean_ctor_get(v_a_4311_, 1);
v_isSharedCheck_4324_ = !lean_is_exclusive(v_a_4311_);
if (v_isSharedCheck_4324_ == 0)
{
v___x_4317_ = v_a_4311_;
v_isShared_4318_ = v_isSharedCheck_4324_;
goto v_resetjp_4316_;
}
else
{
lean_inc(v_tail_4315_);
lean_inc(v_head_4314_);
lean_dec(v_a_4311_);
v___x_4317_ = lean_box(0);
v_isShared_4318_ = v_isSharedCheck_4324_;
goto v_resetjp_4316_;
}
v_resetjp_4316_:
{
lean_object* v___x_4319_; lean_object* v___x_4321_; 
v___x_4319_ = l_Lean_mkLevelParam(v_head_4314_);
if (v_isShared_4318_ == 0)
{
lean_ctor_set(v___x_4317_, 1, v_a_4312_);
lean_ctor_set(v___x_4317_, 0, v___x_4319_);
v___x_4321_ = v___x_4317_;
goto v_reusejp_4320_;
}
else
{
lean_object* v_reuseFailAlloc_4323_; 
v_reuseFailAlloc_4323_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4323_, 0, v___x_4319_);
lean_ctor_set(v_reuseFailAlloc_4323_, 1, v_a_4312_);
v___x_4321_ = v_reuseFailAlloc_4323_;
goto v_reusejp_4320_;
}
v_reusejp_4320_:
{
v_a_4311_ = v_tail_4315_;
v_a_4312_ = v___x_4321_;
goto _start;
}
}
}
else
{
lean_object* v___x_4313_; 
v___x_4313_ = l_List_reverse___redArg(v_a_4312_);
return v___x_4313_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; 
v___x_4325_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_4326_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4326_, 0, v___x_4325_);
return v___x_4326_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4327_ = lean_box(1);
v___x_4328_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_4329_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4330_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
lean_ctor_set(v___x_4330_, 1, v___x_4328_);
lean_ctor_set(v___x_4330_, 2, v___x_4327_);
return v___x_4330_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4335_; 
v___x_4333_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4334_ = lean_unsigned_to_nat(0u);
v___x_4335_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_4335_, 0, v___x_4334_);
lean_ctor_set(v___x_4335_, 1, v___x_4334_);
lean_ctor_set(v___x_4335_, 2, v___x_4334_);
lean_ctor_set(v___x_4335_, 3, v___x_4334_);
lean_ctor_set(v___x_4335_, 4, v___x_4333_);
lean_ctor_set(v___x_4335_, 5, v___x_4333_);
lean_ctor_set(v___x_4335_, 6, v___x_4333_);
lean_ctor_set(v___x_4335_, 7, v___x_4333_);
lean_ctor_set(v___x_4335_, 8, v___x_4333_);
lean_ctor_set(v___x_4335_, 9, v___x_4333_);
lean_ctor_set(v___x_4335_, 10, v___x_4333_);
return v___x_4335_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4336_; 
v___x_4336_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0___redArg();
return v___x_4336_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; 
v___x_4337_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4338_, 0, v___x_4337_);
lean_ctor_set(v___x_4338_, 1, v___x_4337_);
return v___x_4338_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4339_ = lean_unsigned_to_nat(0u);
v___x_4340_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4341_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4341_, 0, v___x_4340_);
lean_ctor_set(v___x_4341_, 1, v___x_4340_);
lean_ctor_set(v___x_4341_, 2, v___x_4339_);
return v___x_4341_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4342_; lean_object* v___x_4343_; 
v___x_4342_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0);
v___x_4343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4343_, 0, v___x_4342_);
lean_ctor_set(v___x_4343_, 1, v___x_4342_);
return v___x_4343_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; 
v___x_4344_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__1___closed__0);
v___x_4345_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__7_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4346_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__6_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4347_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__5_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4348_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4349_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4350_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_4350_, 0, v___x_4349_);
lean_ctor_set(v___x_4350_, 1, v___x_4348_);
lean_ctor_set(v___x_4350_, 2, v___x_4347_);
lean_ctor_set(v___x_4350_, 3, v___x_4348_);
lean_ctor_set(v___x_4350_, 4, v___x_4348_);
lean_ctor_set(v___x_4350_, 5, v___x_4348_);
lean_ctor_set(v___x_4350_, 6, v___x_4346_);
lean_ctor_set(v___x_4350_, 7, v___x_4345_);
lean_ctor_set(v___x_4350_, 8, v___x_4344_);
return v___x_4350_;
}
}
static lean_object* _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4351_; lean_object* v___x_4352_; 
v___x_4351_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4352_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4352_, 0, v___x_4351_);
lean_ctor_set(v___x_4352_, 1, v___x_4351_);
lean_ctor_set(v___x_4352_, 2, v___x_4351_);
lean_ctor_set(v___x_4352_, 3, v___x_4351_);
lean_ctor_set(v___x_4352_, 4, v___x_4351_);
return v___x_4352_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(lean_object* v___x_4353_, lean_object* v_name_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_){
_start:
{
if (lean_obj_tag(v_name_4354_) == 1)
{
lean_object* v_pre_4358_; lean_object* v_str_4359_; lean_object* v___x_4360_; lean_object* v_env_4361_; uint8_t v___x_4362_; uint8_t v___x_4363_; 
v_pre_4358_ = lean_ctor_get(v_name_4354_, 0);
lean_inc(v_pre_4358_);
v_str_4359_ = lean_ctor_get(v_name_4354_, 1);
v___x_4360_ = lean_st_ref_get(v___y_4356_);
v_env_4361_ = lean_ctor_get(v___x_4360_, 0);
lean_inc_ref(v_env_4361_);
lean_dec(v___x_4360_);
v___x_4362_ = 1;
v___x_4363_ = l_Lean_Environment_contains(v_env_4361_, v_pre_4358_, v___x_4362_);
lean_dec_ref(v_env_4361_);
if (v___x_4363_ == 0)
{
uint8_t v_tag_4364_; lean_object* v___x_4365_; 
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
lean_dec(v___x_4353_);
v_tag_4364_ = 0;
v___x_4365_ = lean_box(v___x_4363_);
struct lean_results_1 _res = {v___x_4365_, v_tag_4364_};
return _res;
}
else
{
uint8_t v___x_4366_; lean_object* v_a_4368_; 
lean_inc_ref(v_str_4359_);
v___x_4366_ = l_Lean_Meta_isHCongrReservedNameSuffix(v_str_4359_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4375_; uint8_t v___x_4376_; 
v___x_4375_ = ((lean_object*)(l_Lean_Meta_congrSimpSuffix___closed__0));
v___x_4376_ = lean_string_dec_eq(v_str_4359_, v___x_4375_);
if (v___x_4376_ == 0)
{
uint8_t v_tag_4377_; lean_object* v___x_4378_; 
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
lean_dec(v___x_4353_);
v_tag_4377_ = 0;
v___x_4378_ = lean_box(v___x_4376_);
struct lean_results_1 _res = {v___x_4378_, v_tag_4377_};
return _res;
}
else
{
uint8_t v___x_4379_; uint8_t v___x_4380_; uint8_t v___x_4381_; lean_object* v___x_4382_; uint64_t v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; uint8_t v_a_4397_; lean_object* v___y_4401_; uint8_t v___y_4402_; 
v___x_4379_ = 1;
v___x_4380_ = 0;
v___x_4381_ = 2;
v___x_4382_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_4382_, 0, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 1, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 2, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 3, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 4, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 5, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 6, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 7, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 8, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 9, v___x_4379_);
lean_ctor_set_uint8(v___x_4382_, 10, v___x_4380_);
lean_ctor_set_uint8(v___x_4382_, 11, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 12, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 13, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 14, v___x_4381_);
lean_ctor_set_uint8(v___x_4382_, 15, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 16, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 17, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 18, v___x_4376_);
lean_ctor_set_uint8(v___x_4382_, 19, v___x_4366_);
lean_ctor_set_uint8(v___x_4382_, 20, v___x_4376_);
v___x_4383_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4382_);
v___x_4384_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4384_, 0, v___x_4382_);
lean_ctor_set_uint64(v___x_4384_, sizeof(void*)*1, v___x_4383_);
v___x_4385_ = lean_unsigned_to_nat(0u);
v___x_4386_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_4387_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4388_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_));
v___x_4389_ = lean_box(0);
lean_inc(v___x_4353_);
v___x_4390_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4390_, 0, v___x_4384_);
lean_ctor_set(v___x_4390_, 1, v___x_4353_);
lean_ctor_set(v___x_4390_, 2, v___x_4387_);
lean_ctor_set(v___x_4390_, 3, v___x_4388_);
lean_ctor_set(v___x_4390_, 4, v___x_4389_);
lean_ctor_set(v___x_4390_, 5, v___x_4385_);
lean_ctor_set(v___x_4390_, 6, v___x_4389_);
lean_ctor_set_uint8(v___x_4390_, sizeof(void*)*7, v___x_4366_);
lean_ctor_set_uint8(v___x_4390_, sizeof(void*)*7 + 1, v___x_4366_);
lean_ctor_set_uint8(v___x_4390_, sizeof(void*)*7 + 2, v___x_4366_);
lean_ctor_set_uint8(v___x_4390_, sizeof(void*)*7 + 3, v___x_4362_);
v___x_4391_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4392_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4393_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4394_, 0, v___x_4391_);
lean_ctor_set(v___x_4394_, 1, v___x_4392_);
lean_ctor_set(v___x_4394_, 2, v___x_4353_);
lean_ctor_set(v___x_4394_, 3, v___x_4386_);
lean_ctor_set(v___x_4394_, 4, v___x_4393_);
v___x_4395_ = lean_st_mk_ref(v___x_4394_);
lean_inc(v_pre_4358_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(v_pre_4358_, v___x_4390_, v___x_4395_, v___y_4355_, v___y_4356_);
v___y_4401_ = _res.v0;
v___y_4402_ = _res.v1;
}
if (v___y_4402_ == 0)
{
lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___y_4407_; uint8_t v___y_4408_; 
v___x_4403_ = l_Lean_ConstantInfo_levelParams(v___y_4401_);
lean_dec(v___y_4401_);
v___x_4404_ = lean_box(0);
lean_inc(v___x_4403_);
v___x_4405_ = l_List_mapTR_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__2(v___x_4403_, v___x_4404_);
lean_inc(v_pre_4358_);
v___x_4406_ = l_Lean_mkConst(v_pre_4358_, v___x_4405_);
lean_inc_ref(v___x_4406_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v___x_4406_, v___x_4389_, v___x_4390_, v___x_4395_, v___y_4355_, v___y_4356_);
v___y_4407_ = _res.v0;
v___y_4408_ = _res.v1;
}
if (v___y_4408_ == 0)
{
lean_object* v___y_4409_; uint8_t v___y_4410_; 
lean_inc_ref(v___x_4406_);
{
struct lean_results_1 _res = l_Lean_Meta_getCongrSimpKinds(v___x_4406_, v___y_4407_, v___x_4390_, v___x_4395_, v___y_4355_, v___y_4356_);
v___y_4409_ = _res.v0;
v___y_4410_ = _res.v1;
}
if (v___y_4410_ == 0)
{
lean_object* v___y_4411_; uint8_t v___y_4412_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpCore_x3f(v___x_4406_, v___y_4407_, v___y_4409_, v___x_4362_, v___x_4390_, v___x_4395_, v___y_4355_, v___y_4356_);
v___y_4411_ = _res.v0;
v___y_4412_ = _res.v1;
}
if (v___y_4412_ == 0)
{
if (lean_obj_tag(v___y_4411_) == 1)
{
lean_object* v_val_4413_; lean_object* v_type_4414_; lean_object* v_proof_4415_; lean_object* v_argKinds_4416_; lean_object* v___x_4418_; uint8_t v_isShared_4419_; uint8_t v_isSharedCheck_4429_; 
v_val_4413_ = lean_ctor_get(v___y_4411_, 0);
lean_inc(v_val_4413_);
lean_dec_ref_known(v___y_4411_, 1);
v_type_4414_ = lean_ctor_get(v_val_4413_, 0);
v_proof_4415_ = lean_ctor_get(v_val_4413_, 1);
v_argKinds_4416_ = lean_ctor_get(v_val_4413_, 2);
v_isSharedCheck_4429_ = !lean_is_exclusive(v_val_4413_);
if (v_isSharedCheck_4429_ == 0)
{
v___x_4418_ = v_val_4413_;
v_isShared_4419_ = v_isSharedCheck_4429_;
goto v_resetjp_4417_;
}
else
{
lean_inc(v_argKinds_4416_);
lean_inc(v_proof_4415_);
lean_inc(v_type_4414_);
lean_dec(v_val_4413_);
v___x_4418_ = lean_box(0);
v_isShared_4419_ = v_isSharedCheck_4429_;
goto v_resetjp_4417_;
}
v_resetjp_4417_:
{
lean_object* v___x_4421_; 
lean_inc_ref(v_name_4354_);
if (v_isShared_4419_ == 0)
{
lean_ctor_set(v___x_4418_, 2, v_type_4414_);
lean_ctor_set(v___x_4418_, 1, v___x_4403_);
lean_ctor_set(v___x_4418_, 0, v_name_4354_);
v___x_4421_ = v___x_4418_;
goto v_reusejp_4420_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v_name_4354_);
lean_ctor_set(v_reuseFailAlloc_4428_, 1, v___x_4403_);
lean_ctor_set(v_reuseFailAlloc_4428_, 2, v_type_4414_);
v___x_4421_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4420_;
}
v_reusejp_4420_:
{
lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___f_4425_; lean_object* v___y_4426_; uint8_t v___y_4427_; 
lean_inc_ref_n(v_name_4354_, 2);
v___x_4422_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4422_, 0, v_name_4354_);
lean_ctor_set(v___x_4422_, 1, v___x_4404_);
v___x_4423_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4423_, 0, v___x_4421_);
lean_ctor_set(v___x_4423_, 1, v_proof_4415_);
lean_ctor_set(v___x_4423_, 2, v___x_4422_);
v___x_4424_ = lean_box(v___x_4366_);
v___f_4425_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed), 10, 5);
lean_closure_set(v___f_4425_, 0, v_name_4354_);
lean_closure_set(v___f_4425_, 1, v_argKinds_4416_);
lean_closure_set(v___f_4425_, 2, v___x_4424_);
lean_closure_set(v___f_4425_, 3, v___x_4392_);
lean_closure_set(v___f_4425_, 4, v___x_4423_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_pre_4358_, v_name_4354_, v___f_4425_, v___x_4390_, v___x_4395_, v___y_4355_, v___y_4356_);
v___y_4426_ = _res.v0;
v___y_4427_ = _res.v1;
}
lean_dec_ref_known(v___x_4390_, 7);
if (v___y_4427_ == 0)
{
lean_dec(v___y_4426_);
v_a_4397_ = v___x_4362_;
goto v___jp_4396_;
}
else
{
lean_dec(v___x_4395_);
v_a_4368_ = v___y_4426_;
goto v___jp_4367_;
}
}
}
}
else
{
lean_dec(v___y_4411_);
lean_dec(v___x_4403_);
lean_dec_ref_known(v___x_4390_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4397_ = v___x_4366_;
goto v___jp_4396_;
}
}
else
{
lean_dec(v___x_4403_);
lean_dec(v___x_4395_);
lean_dec_ref_known(v___x_4390_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4368_ = v___y_4411_;
goto v___jp_4367_;
}
}
else
{
lean_dec(v___y_4407_);
lean_dec_ref(v___x_4406_);
lean_dec(v___x_4403_);
lean_dec(v___x_4395_);
lean_dec_ref_known(v___x_4390_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4368_ = v___y_4409_;
goto v___jp_4367_;
}
}
else
{
lean_dec_ref(v___x_4406_);
lean_dec(v___x_4403_);
lean_dec(v___x_4395_);
lean_dec_ref_known(v___x_4390_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4368_ = v___y_4407_;
goto v___jp_4367_;
}
}
else
{
lean_dec(v___x_4395_);
lean_dec_ref_known(v___x_4390_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4368_ = v___y_4401_;
goto v___jp_4367_;
}
v___jp_4396_:
{
lean_object* v___x_4398_; uint8_t v_tag_4399_; lean_object* v___x_4400_; 
v___x_4398_ = lean_st_ref_get(v___x_4395_);
lean_dec(v___x_4395_);
lean_dec(v___x_4398_);
v_tag_4399_ = 0;
v___x_4400_ = lean_box(v_a_4397_);
struct lean_results_1 _res = {v___x_4400_, v_tag_4399_};
return _res;
}
}
}
else
{
lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; uint8_t v___x_4437_; lean_object* v_a_4439_; uint8_t v___x_4446_; uint8_t v___x_4447_; uint8_t v___x_4448_; lean_object* v___x_4449_; uint64_t v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; lean_object* v___x_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___x_4456_; lean_object* v___x_4457_; lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___y_4462_; uint8_t v___y_4463_; 
v___x_4430_ = lean_unsigned_to_nat(7u);
v___x_4431_ = lean_unsigned_to_nat(0u);
v___x_4432_ = lean_string_utf8_byte_size(v_str_4359_);
lean_inc_ref_n(v_str_4359_, 2);
v___x_4433_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4433_, 0, v_str_4359_);
lean_ctor_set(v___x_4433_, 1, v___x_4431_);
lean_ctor_set(v___x_4433_, 2, v___x_4432_);
v___x_4434_ = l_String_Slice_Pos_nextn(v___x_4433_, v___x_4431_, v___x_4430_);
lean_dec_ref_known(v___x_4433_, 3);
v___x_4435_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4435_, 0, v_str_4359_);
lean_ctor_set(v___x_4435_, 1, v___x_4434_);
lean_ctor_set(v___x_4435_, 2, v___x_4432_);
v___x_4436_ = l_String_Slice_toNatImpl_x21(v___x_4435_);
v___x_4437_ = 0;
v___x_4446_ = 1;
v___x_4447_ = 0;
v___x_4448_ = 2;
v___x_4449_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_4449_, 0, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 1, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 2, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 3, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 4, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 5, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 6, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 7, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 8, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 9, v___x_4446_);
lean_ctor_set_uint8(v___x_4449_, 10, v___x_4447_);
lean_ctor_set_uint8(v___x_4449_, 11, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 12, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 13, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 14, v___x_4448_);
lean_ctor_set_uint8(v___x_4449_, 15, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 16, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 17, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 18, v___x_4366_);
lean_ctor_set_uint8(v___x_4449_, 19, v___x_4437_);
lean_ctor_set_uint8(v___x_4449_, 20, v___x_4366_);
v___x_4450_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_4449_);
v___x_4451_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_4451_, 0, v___x_4449_);
lean_ctor_set_uint64(v___x_4451_, sizeof(void*)*1, v___x_4450_);
v___x_4452_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_4453_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__1_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4454_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_));
v___x_4455_ = lean_box(0);
lean_inc(v___x_4353_);
v___x_4456_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4456_, 0, v___x_4451_);
lean_ctor_set(v___x_4456_, 1, v___x_4353_);
lean_ctor_set(v___x_4456_, 2, v___x_4453_);
lean_ctor_set(v___x_4456_, 3, v___x_4454_);
lean_ctor_set(v___x_4456_, 4, v___x_4455_);
lean_ctor_set(v___x_4456_, 5, v___x_4431_);
lean_ctor_set(v___x_4456_, 6, v___x_4455_);
lean_ctor_set_uint8(v___x_4456_, sizeof(void*)*7, v___x_4437_);
lean_ctor_set_uint8(v___x_4456_, sizeof(void*)*7 + 1, v___x_4437_);
lean_ctor_set_uint8(v___x_4456_, sizeof(void*)*7 + 2, v___x_4437_);
lean_ctor_set_uint8(v___x_4456_, sizeof(void*)*7 + 3, v___x_4362_);
v___x_4457_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__3_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4458_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__8_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4459_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__9_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4460_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4460_, 0, v___x_4457_);
lean_ctor_set(v___x_4460_, 1, v___x_4458_);
lean_ctor_set(v___x_4460_, 2, v___x_4353_);
lean_ctor_set(v___x_4460_, 3, v___x_4452_);
lean_ctor_set(v___x_4460_, 4, v___x_4459_);
v___x_4461_ = lean_st_mk_ref(v___x_4460_);
lean_inc(v_pre_4358_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_getClassSubobjectMask_x3f_spec__0(v_pre_4358_, v___x_4456_, v___x_4461_, v___y_4355_, v___y_4356_);
v___y_4462_ = _res.v0;
v___y_4463_ = _res.v1;
}
if (v___y_4463_ == 0)
{
lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___y_4468_; uint8_t v___y_4469_; 
v___x_4464_ = l_Lean_ConstantInfo_levelParams(v___y_4462_);
lean_dec(v___y_4462_);
v___x_4465_ = lean_box(0);
lean_inc(v___x_4464_);
v___x_4466_ = l_List_mapTR_loop___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__2(v___x_4464_, v___x_4465_);
lean_inc(v_pre_4358_);
v___x_4467_ = l_Lean_mkConst(v_pre_4358_, v___x_4466_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArity(v___x_4467_, v___x_4436_, v___x_4456_, v___x_4461_, v___y_4355_, v___y_4356_);
v___y_4468_ = _res.v0;
v___y_4469_ = _res.v1;
}
if (v___y_4469_ == 0)
{
lean_object* v_type_4470_; lean_object* v_proof_4471_; lean_object* v_argKinds_4472_; lean_object* v___x_4474_; uint8_t v_isShared_4475_; uint8_t v_isSharedCheck_4488_; 
v_type_4470_ = lean_ctor_get(v___y_4468_, 0);
v_proof_4471_ = lean_ctor_get(v___y_4468_, 1);
v_argKinds_4472_ = lean_ctor_get(v___y_4468_, 2);
v_isSharedCheck_4488_ = !lean_is_exclusive(v___y_4468_);
if (v_isSharedCheck_4488_ == 0)
{
v___x_4474_ = v___y_4468_;
v_isShared_4475_ = v_isSharedCheck_4488_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_argKinds_4472_);
lean_inc(v_proof_4471_);
lean_inc(v_type_4470_);
lean_dec(v___y_4468_);
v___x_4474_ = lean_box(0);
v_isShared_4475_ = v_isSharedCheck_4488_;
goto v_resetjp_4473_;
}
v_resetjp_4473_:
{
lean_object* v___x_4477_; 
lean_inc_ref(v_name_4354_);
if (v_isShared_4475_ == 0)
{
lean_ctor_set(v___x_4474_, 2, v_type_4470_);
lean_ctor_set(v___x_4474_, 1, v___x_4464_);
lean_ctor_set(v___x_4474_, 0, v_name_4354_);
v___x_4477_ = v___x_4474_;
goto v_reusejp_4476_;
}
else
{
lean_object* v_reuseFailAlloc_4487_; 
v_reuseFailAlloc_4487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_4487_, 0, v_name_4354_);
lean_ctor_set(v_reuseFailAlloc_4487_, 1, v___x_4464_);
lean_ctor_set(v_reuseFailAlloc_4487_, 2, v_type_4470_);
v___x_4477_ = v_reuseFailAlloc_4487_;
goto v_reusejp_4476_;
}
v_reusejp_4476_:
{
lean_object* v___x_4478_; lean_object* v___x_4479_; lean_object* v___x_4480_; lean_object* v___f_4481_; lean_object* v___y_4482_; uint8_t v___y_4483_; 
lean_inc_ref_n(v_name_4354_, 2);
v___x_4478_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4478_, 0, v_name_4354_);
lean_ctor_set(v___x_4478_, 1, v___x_4465_);
v___x_4479_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4479_, 0, v___x_4477_);
lean_ctor_set(v___x_4479_, 1, v_proof_4471_);
lean_ctor_set(v___x_4479_, 2, v___x_4478_);
v___x_4480_ = lean_box(v___x_4437_);
v___f_4481_ = lean_alloc_closure((void*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed), 10, 5);
lean_closure_set(v___f_4481_, 0, v_name_4354_);
lean_closure_set(v___f_4481_, 1, v_argKinds_4472_);
lean_closure_set(v___f_4481_, 2, v___x_4480_);
lean_closure_set(v___f_4481_, 3, v___x_4458_);
lean_closure_set(v___f_4481_, 4, v___x_4479_);
{
struct lean_results_1 _res = l_Lean_Meta_realizeConst(v_pre_4358_, v_name_4354_, v___f_4481_, v___x_4456_, v___x_4461_, v___y_4355_, v___y_4356_);
v___y_4482_ = _res.v0;
v___y_4483_ = _res.v1;
}
lean_dec_ref_known(v___x_4456_, 7);
if (v___y_4483_ == 0)
{
lean_object* v___x_4484_; uint8_t v_tag_4485_; lean_object* v___x_4486_; 
lean_dec(v___y_4482_);
v___x_4484_ = lean_st_ref_get(v___x_4461_);
lean_dec(v___x_4461_);
lean_dec(v___x_4484_);
v_tag_4485_ = 0;
v___x_4486_ = lean_box(v___x_4362_);
struct lean_results_1 _res = {v___x_4486_, v_tag_4485_};
return _res;
}
else
{
lean_dec(v___x_4461_);
v_a_4439_ = v___y_4482_;
goto v___jp_4438_;
}
}
}
}
else
{
lean_dec(v___x_4464_);
lean_dec(v___x_4461_);
lean_dec_ref_known(v___x_4456_, 7);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4439_ = v___y_4468_;
goto v___jp_4438_;
}
}
else
{
lean_dec(v___x_4461_);
lean_dec_ref_known(v___x_4456_, 7);
lean_dec(v___x_4436_);
lean_dec_ref_known(v_name_4354_, 2);
lean_dec(v_pre_4358_);
v_a_4439_ = v___y_4462_;
goto v___jp_4438_;
}
v___jp_4438_:
{
uint8_t v___x_4440_; 
v___x_4440_ = l_Lean_Exception_isInterrupt(v_a_4439_);
if (v___x_4440_ == 0)
{
uint8_t v___x_4441_; 
lean_inc_ref(v_a_4439_);
v___x_4441_ = l_Lean_Exception_isRuntime(v_a_4439_);
if (v___x_4441_ == 0)
{
uint8_t v_tag_4442_; lean_object* v___x_4443_; 
lean_dec_ref(v_a_4439_);
v_tag_4442_ = 0;
v___x_4443_ = lean_box(v___x_4437_);
struct lean_results_1 _res = {v___x_4443_, v_tag_4442_};
return _res;
}
else
{
uint8_t v_tag_4444_; 
v_tag_4444_ = 1;
struct lean_results_1 _res = {v_a_4439_, v_tag_4444_};
return _res;
}
}
else
{
uint8_t v_tag_4445_; 
v_tag_4445_ = 1;
struct lean_results_1 _res = {v_a_4439_, v_tag_4445_};
return _res;
}
}
}
v___jp_4367_:
{
uint8_t v___x_4369_; 
v___x_4369_ = l_Lean_Exception_isInterrupt(v_a_4368_);
if (v___x_4369_ == 0)
{
uint8_t v___x_4370_; 
lean_inc_ref(v_a_4368_);
v___x_4370_ = l_Lean_Exception_isRuntime(v_a_4368_);
if (v___x_4370_ == 0)
{
uint8_t v_tag_4371_; lean_object* v___x_4372_; 
lean_dec_ref(v_a_4368_);
v_tag_4371_ = 0;
v___x_4372_ = lean_box(v___x_4366_);
struct lean_results_1 _res = {v___x_4372_, v_tag_4371_};
return _res;
}
else
{
uint8_t v_tag_4373_; 
v_tag_4373_ = 1;
struct lean_results_1 _res = {v_a_4368_, v_tag_4373_};
return _res;
}
}
else
{
uint8_t v_tag_4374_; 
v_tag_4374_ = 1;
struct lean_results_1 _res = {v_a_4368_, v_tag_4374_};
return _res;
}
}
}
}
else
{
uint8_t v___x_4489_; uint8_t v_tag_4490_; lean_object* v___x_4491_; 
lean_dec(v_name_4354_);
lean_dec(v___x_4353_);
v___x_4489_ = 0;
v_tag_4490_ = 0;
v___x_4491_ = lean_box(v___x_4489_);
struct lean_results_1 _res = {v___x_4491_, v_tag_4490_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object* v___x_4492_, lean_object* v_name_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_, lean_object* v___y_4496_){
_start:
{
lean_object* v_res_4497_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(v___x_4492_, v_name_4493_, v___y_4494_, v___y_4495_);
v_res_4497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4497_, 0, _res.v0);
}
lean_dec(v___y_4495_);
lean_dec_ref(v___y_4494_);
return v_res_4497_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_4501_; 
v___f_4501_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_));
return l_Lean_registerReservedNameAction(v___f_4501_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_object* v_a_4504_){
_start:
{
lean_object* v_res_4505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_();
v_res_4505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4505_, 0, _res.v0);
}
return v_res_4505_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_4506_){
_start:
{
lean_object* v___x_4507_; 
v___x_4507_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0___redArg(){
_start:
{
lean_object* v___x_4509_; 
v___x_4509_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
return v___x_4509_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v___dummy_4510_){
_start:
{
lean_object* v_res_4511_; 
v_res_4511_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0___redArg();
return v_res_4511_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b2_4512_){
_start:
{
lean_object* v___x_4513_; 
v___x_4513_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__2___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
return v___x_4513_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0(lean_object* v_msg_4514_, lean_object* v___y_4515_, lean_object* v___y_4516_, lean_object* v___y_4517_, lean_object* v___y_4518_){
_start:
{
lean_object* v___f_4520_; lean_object* v___x_1394__overap_4521_; lean_object* v___x_4522_; 
v___f_4520_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go_spec__0___closed__0));
v___x_1394__overap_4521_ = lean_panic_fn_borrowed(v___f_4520_, v_msg_4514_);
lean_inc(v___y_4518_);
lean_inc_ref(v___y_4517_);
lean_inc(v___y_4516_);
lean_inc_ref(v___y_4515_);
v___x_4522_ = lean_apply_5(v___x_1394__overap_4521_, v___y_4515_, v___y_4516_, v___y_4517_, v___y_4518_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4522_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4522_);
lean_dec_ref(v___x_4522_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0___boxed(lean_object* v_msg_4523_, lean_object* v___y_4524_, lean_object* v___y_4525_, lean_object* v___y_4526_, lean_object* v___y_4527_, lean_object* v___y_4528_){
_start:
{
lean_object* v_res_4529_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0(v_msg_4523_, v___y_4524_, v___y_4525_, v___y_4526_, v___y_4527_);
v_res_4529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4529_, 0, _res.v0);
}
lean_dec(v___y_4527_);
lean_dec_ref(v___y_4526_);
lean_dec(v___y_4525_);
lean_dec_ref(v___y_4524_);
return v_res_4529_;
}
}
static lean_object* _init_l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; lean_object* v___x_4536_; 
v___x_4531_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2));
v___x_4532_ = lean_unsigned_to_nat(8u);
v___x_4533_ = lean_unsigned_to_nat(464u);
v___x_4534_ = ((lean_object*)(l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__0));
v___x_4535_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0));
v___x_4536_ = l_mkPanicMessageWithDecl(v___x_4535_, v___x_4534_, v___x_4533_, v___x_4532_, v___x_4531_);
return v___x_4536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0(lean_object* v_thmName_4537_, lean_object* v_levels_4538_, lean_object* v_____r_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_){
_start:
{
lean_object* v___x_4545_; lean_object* v___x_4546_; 
lean_inc(v_thmName_4537_);
v___x_4545_ = l_Lean_mkConst(v_thmName_4537_, v_levels_4538_);
lean_inc_ref(v___x_4545_);
v___x_4546_ = lean_infer_type(v___x_4545_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_);
if (lean_ptr_tag(v___x_4546_) == 0)
{
lean_object* v_a_4547_; lean_object* v___x_4549_; uint8_t v_isShared_4550_; uint8_t v_isSharedCheck_4579_; 
v_a_4547_ = lean_ctor_get(v___x_4546_, 0);
v_isSharedCheck_4579_ = !lean_is_exclusive(v___x_4546_);
if (v_isSharedCheck_4579_ == 0)
{
v___x_4549_ = v___x_4546_;
v_isShared_4550_ = v_isSharedCheck_4579_;
goto v_resetjp_4548_;
}
else
{
lean_inc(v_a_4547_);
lean_dec(v___x_4546_);
v___x_4549_ = lean_box(0);
v_isShared_4550_ = v_isSharedCheck_4579_;
goto v_resetjp_4548_;
}
v_resetjp_4548_:
{
lean_object* v___x_4551_; lean_object* v_env_4552_; lean_object* v___x_4553_; lean_object* v_toEnvExtension_4554_; lean_object* v_asyncMode_4555_; uint8_t v___x_4556_; lean_object* v___x_4557_; 
v___x_4551_ = lean_st_ref_get(v___y_4543_);
v_env_4552_ = lean_ctor_get(v___x_4551_, 0);
lean_inc_ref(v_env_4552_);
lean_dec(v___x_4551_);
v___x_4553_ = l_Lean_Meta_congrKindsExt;
v_toEnvExtension_4554_ = lean_ctor_get(v___x_4553_, 0);
v_asyncMode_4555_ = lean_ctor_get(v_toEnvExtension_4554_, 2);
v___x_4556_ = 0;
v___x_4557_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4553_, v_env_4552_, v_thmName_4537_, v_asyncMode_4555_, v___x_4556_);
lean_dec_ref(v_env_4552_);
if (lean_obj_tag(v___x_4557_) == 1)
{
lean_object* v_val_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4570_; 
v_val_4558_ = lean_ctor_get(v___x_4557_, 0);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4557_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4560_ = v___x_4557_;
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_val_4558_);
lean_dec(v___x_4557_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4570_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___x_4562_; lean_object* v___x_4564_; 
v___x_4562_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4562_, 0, v_a_4547_);
lean_ctor_set(v___x_4562_, 1, v___x_4545_);
lean_ctor_set(v___x_4562_, 2, v_val_4558_);
if (v_isShared_4561_ == 0)
{
lean_ctor_set(v___x_4560_, 0, v___x_4562_);
v___x_4564_ = v___x_4560_;
goto v_reusejp_4563_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v___x_4562_);
v___x_4564_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4563_;
}
v_reusejp_4563_:
{
lean_object* v___x_4566_; 
if (v_isShared_4550_ == 0)
{
lean_ctor_set(v___x_4549_, 0, v___x_4564_);
v___x_4566_ = v___x_4549_;
goto v_reusejp_4565_;
}
else
{
lean_object* v_reuseFailAlloc_4568_; 
v_reuseFailAlloc_4568_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4568_, 0, v___x_4564_);
v___x_4566_ = v_reuseFailAlloc_4568_;
goto v_reusejp_4565_;
}
v_reusejp_4565_:
{
uint8_t v_tag_4567_; 
v_tag_4567_ = 0;
struct lean_results_1 _res = {v___x_4566_, v_tag_4567_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4571_; lean_object* v___y_4572_; uint8_t v___y_4573_; 
lean_dec(v___x_4557_);
lean_dec(v_a_4547_);
lean_dec_ref(v___x_4545_);
v___x_4571_ = lean_obj_once(&l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1, &l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1_once, _init_l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___closed__1);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0(v___x_4571_, v___y_4540_, v___y_4541_, v___y_4542_, v___y_4543_);
v___y_4572_ = _res.v0;
v___y_4573_ = _res.v1;
}
if (v___y_4573_ == 0)
{
lean_object* v___x_4575_; 
if (v_isShared_4550_ == 0)
{
lean_ctor_set_tag(v___x_4549_, 1);
lean_ctor_set(v___x_4549_, 0, v___y_4572_);
v___x_4575_ = v___x_4549_;
goto v_reusejp_4574_;
}
else
{
lean_object* v_reuseFailAlloc_4577_; 
v_reuseFailAlloc_4577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4577_, 0, v___y_4572_);
v___x_4575_ = v_reuseFailAlloc_4577_;
goto v_reusejp_4574_;
}
v_reusejp_4574_:
{
uint8_t v_tag_4576_; 
v_tag_4576_ = 0;
struct lean_results_1 _res = {v___x_4575_, v_tag_4576_};
return _res;
}
}
else
{
uint8_t v_tag_4578_; 
lean_del_object(v___x_4549_);
v_tag_4578_ = 1;
struct lean_results_1 _res = {v___y_4572_, v_tag_4578_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4580_; uint8_t v_tag_4581_; 
lean_dec_ref(v___x_4545_);
lean_dec(v_thmName_4537_);
v_a_4580_ = lean_ctor_get(v___x_4546_, 0);
lean_inc(v_a_4580_);
lean_dec_ref_known(v___x_4546_, 1);
v_tag_4581_ = 1;
struct lean_results_1 _res = {v_a_4580_, v_tag_4581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0___boxed(lean_object* v_thmName_4582_, lean_object* v_levels_4583_, lean_object* v_____r_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_){
_start:
{
lean_object* v_res_4590_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0(v_thmName_4582_, v_levels_4583_, v_____r_4584_, v___y_4585_, v___y_4586_, v___y_4587_, v___y_4588_);
v_res_4590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4590_, 0, _res.v0);
}
lean_dec(v___y_4588_);
lean_dec_ref(v___y_4587_);
lean_dec(v___y_4586_);
lean_dec_ref(v___y_4585_);
return v_res_4590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkHCongrWithArityForConst_x3f(lean_object* v_declName_4591_, lean_object* v_levels_4592_, lean_object* v_numArgs_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_, lean_object* v_a_4596_, lean_object* v_a_4597_){
_start:
{
lean_object* v_a_4600_; lean_object* v___y_4608_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v_suffix_4615_; lean_object* v_thmName_4616_; lean_object* v___x_4617_; lean_object* v_env_4618_; uint8_t v___x_4619_; 
v___x_4613_ = ((lean_object*)(l_Lean_Meta_hcongrThmSuffixBasePrefix___closed__0));
v___x_4614_ = l_Nat_reprFast(v_numArgs_4593_);
v_suffix_4615_ = lean_string_append(v___x_4613_, v___x_4614_);
lean_dec_ref(v___x_4614_);
v_thmName_4616_ = l_Lean_Name_str___override(v_declName_4591_, v_suffix_4615_);
v___x_4617_ = lean_st_ref_get(v_a_4597_);
v_env_4618_ = lean_ctor_get(v___x_4617_, 0);
lean_inc_ref(v_env_4618_);
lean_dec(v___x_4617_);
v___x_4619_ = l_Lean_Environment_containsOnBranch(v_env_4618_, v_thmName_4616_);
lean_dec_ref(v_env_4618_);
if (v___x_4619_ == 0)
{
lean_object* v___y_4620_; uint8_t v___y_4621_; 
lean_inc(v_thmName_4616_);
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction(v_thmName_4616_, v_a_4596_, v_a_4597_);
v___y_4620_ = _res.v0;
v___y_4621_ = _res.v1;
}
if (v___y_4621_ == 0)
{
lean_object* v___x_4622_; lean_object* v___x_4623_; 
lean_dec(v___y_4620_);
v___x_4622_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0(v_thmName_4616_, v_levels_4592_, v___x_4622_, v_a_4594_, v_a_4595_, v_a_4596_, v_a_4597_);
v___x_4623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4623_, 0, _res.v0);
}
v___y_4608_ = v___x_4623_;
goto v___jp_4607_;
}
else
{
lean_dec(v_thmName_4616_);
lean_dec(v_levels_4592_);
v_a_4600_ = v___y_4620_;
goto v___jp_4599_;
}
}
else
{
lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4624_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArityForConst_x3f___lam__0(v_thmName_4616_, v_levels_4592_, v___x_4624_, v_a_4594_, v_a_4595_, v_a_4596_, v_a_4597_);
v___x_4625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4625_, 0, _res.v0);
}
v___y_4608_ = v___x_4625_;
goto v___jp_4607_;
}
v___jp_4599_:
{
uint8_t v___x_4601_; 
v___x_4601_ = l_Lean_Exception_isInterrupt(v_a_4600_);
if (v___x_4601_ == 0)
{
uint8_t v___x_4602_; 
lean_inc_ref(v_a_4600_);
v___x_4602_ = l_Lean_Exception_isRuntime(v_a_4600_);
if (v___x_4602_ == 0)
{
lean_object* v___x_4603_; uint8_t v_tag_4604_; 
lean_dec_ref(v_a_4600_);
v___x_4603_ = lean_box(0);
v_tag_4604_ = 0;
struct lean_results_1 _res = {v___x_4603_, v_tag_4604_};
return _res;
}
else
{
uint8_t v_tag_4605_; 
v_tag_4605_ = 1;
struct lean_results_1 _res = {v_a_4600_, v_tag_4605_};
return _res;
}
}
else
{
uint8_t v_tag_4606_; 
v_tag_4606_ = 1;
struct lean_results_1 _res = {v_a_4600_, v_tag_4606_};
return _res;
}
}
v___jp_4607_:
{
if (lean_ptr_tag(v___y_4608_) == 0)
{
lean_object* v_a_4609_; lean_object* v_a_4610_; uint8_t v_tag_4611_; 
v_a_4609_ = lean_ctor_get(v___y_4608_, 0);
lean_inc(v_a_4609_);
lean_dec_ref_known(v___y_4608_, 1);
v_a_4610_ = lean_ctor_get(v_a_4609_, 0);
lean_inc(v_a_4610_);
lean_dec(v_a_4609_);
v_tag_4611_ = 0;
struct lean_results_1 _res = {v_a_4610_, v_tag_4611_};
return _res;
}
else
{
lean_object* v_a_4612_; 
v_a_4612_ = lean_ctor_get(v___y_4608_, 0);
lean_inc(v_a_4612_);
lean_dec_ref_known(v___y_4608_, 1);
v_a_4600_ = v_a_4612_;
goto v___jp_4599_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkHCongrWithArityForConst_x3f___boxed(lean_object* v_declName_4626_, lean_object* v_levels_4627_, lean_object* v_numArgs_4628_, lean_object* v_a_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_, lean_object* v_a_4632_, lean_object* v_a_4633_){
_start:
{
lean_object* v_res_4634_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHCongrWithArityForConst_x3f(v_declName_4626_, v_levels_4627_, v_numArgs_4628_, v_a_4629_, v_a_4630_, v_a_4631_, v_a_4632_);
v_res_4634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4634_, 0, _res.v0);
}
lean_dec(v_a_4632_);
lean_dec_ref(v_a_4631_);
lean_dec(v_a_4630_);
lean_dec_ref(v_a_4629_);
lean_dec(v_numArgs_4628_);
return v_res_4634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0(lean_object* v_____r_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_, lean_object* v___y_4640_, lean_object* v___y_4641_){
_start:
{
lean_object* v___x_4643_; uint8_t v_tag_4644_; 
v___x_4643_ = ((lean_object*)(l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___closed__0));
v_tag_4644_ = 0;
struct lean_results_1 _res = {v___x_4643_, v_tag_4644_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0___boxed(lean_object* v_____r_4645_, lean_object* v___y_4646_, lean_object* v___y_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_){
_start:
{
lean_object* v_res_4651_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0(v_____r_4645_, v___y_4646_, v___y_4647_, v___y_4648_, v___y_4649_);
v_res_4651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4651_, 0, _res.v0);
}
lean_dec(v___y_4649_);
lean_dec_ref(v___y_4648_);
lean_dec(v___y_4647_);
lean_dec_ref(v___y_4646_);
return v_res_4651_;
}
}
static lean_object* _init_l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1(void){
_start:
{
lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; 
v___x_4653_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__2));
v___x_4654_ = lean_unsigned_to_nat(8u);
v___x_4655_ = lean_unsigned_to_nat(481u);
v___x_4656_ = ((lean_object*)(l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__0));
v___x_4657_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_mkCongrSimpCore_x3f_mkProof_go___closed__0));
v___x_4658_ = l_mkPanicMessageWithDecl(v___x_4657_, v___x_4656_, v___x_4655_, v___x_4654_, v___x_4653_);
return v___x_4658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1(lean_object* v_thmName_4659_, lean_object* v_levels_4660_, lean_object* v_____r_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_, lean_object* v___y_4664_, lean_object* v___y_4665_){
_start:
{
lean_object* v___x_4667_; lean_object* v___x_4668_; 
lean_inc(v_thmName_4659_);
v___x_4667_ = l_Lean_mkConst(v_thmName_4659_, v_levels_4660_);
lean_inc_ref(v___x_4667_);
v___x_4668_ = lean_infer_type(v___x_4667_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_);
if (lean_ptr_tag(v___x_4668_) == 0)
{
lean_object* v_a_4669_; lean_object* v___x_4671_; uint8_t v_isShared_4672_; uint8_t v_isSharedCheck_4701_; 
v_a_4669_ = lean_ctor_get(v___x_4668_, 0);
v_isSharedCheck_4701_ = !lean_is_exclusive(v___x_4668_);
if (v_isSharedCheck_4701_ == 0)
{
v___x_4671_ = v___x_4668_;
v_isShared_4672_ = v_isSharedCheck_4701_;
goto v_resetjp_4670_;
}
else
{
lean_inc(v_a_4669_);
lean_dec(v___x_4668_);
v___x_4671_ = lean_box(0);
v_isShared_4672_ = v_isSharedCheck_4701_;
goto v_resetjp_4670_;
}
v_resetjp_4670_:
{
lean_object* v___x_4673_; lean_object* v_env_4674_; lean_object* v___x_4675_; lean_object* v_toEnvExtension_4676_; lean_object* v_asyncMode_4677_; uint8_t v___x_4678_; lean_object* v___x_4679_; 
v___x_4673_ = lean_st_ref_get(v___y_4665_);
v_env_4674_ = lean_ctor_get(v___x_4673_, 0);
lean_inc_ref(v_env_4674_);
lean_dec(v___x_4673_);
v___x_4675_ = l_Lean_Meta_congrKindsExt;
v_toEnvExtension_4676_ = lean_ctor_get(v___x_4675_, 0);
v_asyncMode_4677_ = lean_ctor_get(v_toEnvExtension_4676_, 2);
v___x_4678_ = 0;
v___x_4679_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_4675_, v_env_4674_, v_thmName_4659_, v_asyncMode_4677_, v___x_4678_);
lean_dec_ref(v_env_4674_);
if (lean_obj_tag(v___x_4679_) == 1)
{
lean_object* v_val_4680_; lean_object* v___x_4682_; uint8_t v_isShared_4683_; uint8_t v_isSharedCheck_4692_; 
v_val_4680_ = lean_ctor_get(v___x_4679_, 0);
v_isSharedCheck_4692_ = !lean_is_exclusive(v___x_4679_);
if (v_isSharedCheck_4692_ == 0)
{
v___x_4682_ = v___x_4679_;
v_isShared_4683_ = v_isSharedCheck_4692_;
goto v_resetjp_4681_;
}
else
{
lean_inc(v_val_4680_);
lean_dec(v___x_4679_);
v___x_4682_ = lean_box(0);
v_isShared_4683_ = v_isSharedCheck_4692_;
goto v_resetjp_4681_;
}
v_resetjp_4681_:
{
lean_object* v___x_4684_; lean_object* v___x_4686_; 
v___x_4684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4684_, 0, v_a_4669_);
lean_ctor_set(v___x_4684_, 1, v___x_4667_);
lean_ctor_set(v___x_4684_, 2, v_val_4680_);
if (v_isShared_4683_ == 0)
{
lean_ctor_set(v___x_4682_, 0, v___x_4684_);
v___x_4686_ = v___x_4682_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4691_; 
v_reuseFailAlloc_4691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4691_, 0, v___x_4684_);
v___x_4686_ = v_reuseFailAlloc_4691_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
lean_object* v___x_4688_; 
if (v_isShared_4672_ == 0)
{
lean_ctor_set(v___x_4671_, 0, v___x_4686_);
v___x_4688_ = v___x_4671_;
goto v_reusejp_4687_;
}
else
{
lean_object* v_reuseFailAlloc_4690_; 
v_reuseFailAlloc_4690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4690_, 0, v___x_4686_);
v___x_4688_ = v_reuseFailAlloc_4690_;
goto v_reusejp_4687_;
}
v_reusejp_4687_:
{
uint8_t v_tag_4689_; 
v_tag_4689_ = 0;
struct lean_results_1 _res = {v___x_4688_, v_tag_4689_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4693_; lean_object* v___y_4694_; uint8_t v___y_4695_; 
lean_dec(v___x_4679_);
lean_dec(v_a_4669_);
lean_dec_ref(v___x_4667_);
v___x_4693_ = lean_obj_once(&l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1, &l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1_once, _init_l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___closed__1);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_mkHCongrWithArityForConst_x3f_spec__0(v___x_4693_, v___y_4662_, v___y_4663_, v___y_4664_, v___y_4665_);
v___y_4694_ = _res.v0;
v___y_4695_ = _res.v1;
}
if (v___y_4695_ == 0)
{
lean_object* v___x_4697_; 
if (v_isShared_4672_ == 0)
{
lean_ctor_set_tag(v___x_4671_, 1);
lean_ctor_set(v___x_4671_, 0, v___y_4694_);
v___x_4697_ = v___x_4671_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4699_; 
v_reuseFailAlloc_4699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4699_, 0, v___y_4694_);
v___x_4697_ = v_reuseFailAlloc_4699_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
uint8_t v_tag_4698_; 
v_tag_4698_ = 0;
struct lean_results_1 _res = {v___x_4697_, v_tag_4698_};
return _res;
}
}
else
{
uint8_t v_tag_4700_; 
lean_del_object(v___x_4671_);
v_tag_4700_ = 1;
struct lean_results_1 _res = {v___y_4694_, v_tag_4700_};
return _res;
}
}
}
}
else
{
lean_object* v_a_4702_; uint8_t v_tag_4703_; 
lean_dec_ref(v___x_4667_);
lean_dec(v_thmName_4659_);
v_a_4702_ = lean_ctor_get(v___x_4668_, 0);
lean_inc(v_a_4702_);
lean_dec_ref_known(v___x_4668_, 1);
v_tag_4703_ = 1;
struct lean_results_1 _res = {v_a_4702_, v_tag_4703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1___boxed(lean_object* v_thmName_4704_, lean_object* v_levels_4705_, lean_object* v_____r_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_){
_start:
{
lean_object* v_res_4712_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1(v_thmName_4704_, v_levels_4705_, v_____r_4706_, v___y_4707_, v___y_4708_, v___y_4709_, v___y_4710_);
v_res_4712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4712_, 0, _res.v0);
}
lean_dec(v___y_4710_);
lean_dec_ref(v___y_4709_);
lean_dec(v___y_4708_);
lean_dec_ref(v___y_4707_);
return v_res_4712_;
}
}
static lean_object* _init_l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1(void){
_start:
{
lean_object* v___x_4714_; lean_object* v___x_4715_; 
v___x_4714_ = ((lean_object*)(l_Lean_Meta_mkCongrSimpForConst_x3f___closed__0));
v___x_4715_ = l_Lean_stringToMessageData(v___x_4714_);
return v___x_4715_;
}
}
static lean_object* _init_l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3(void){
_start:
{
lean_object* v___x_4717_; lean_object* v___x_4718_; 
v___x_4717_ = ((lean_object*)(l_Lean_Meta_mkCongrSimpForConst_x3f___closed__2));
v___x_4718_ = l_Lean_stringToMessageData(v___x_4717_);
return v___x_4718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkCongrSimpForConst_x3f(lean_object* v_declName_4719_, lean_object* v_levels_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_){
_start:
{
lean_object* v_a_4727_; lean_object* v___y_4731_; lean_object* v___x_4736_; lean_object* v_thmName_4737_; lean_object* v_a_4739_; lean_object* v___y_4763_; lean_object* v___x_4766_; lean_object* v_env_4767_; uint8_t v___x_4768_; 
v___x_4736_ = ((lean_object*)(l_Lean_Meta_congrSimpSuffix___closed__0));
v_thmName_4737_ = l_Lean_Name_str___override(v_declName_4719_, v___x_4736_);
v___x_4766_ = lean_st_ref_get(v_a_4724_);
v_env_4767_ = lean_ctor_get(v___x_4766_, 0);
lean_inc_ref(v_env_4767_);
lean_dec(v___x_4766_);
v___x_4768_ = l_Lean_Environment_containsOnBranch(v_env_4767_, v_thmName_4737_);
lean_dec_ref(v_env_4767_);
if (v___x_4768_ == 0)
{
lean_object* v___y_4769_; uint8_t v___y_4770_; 
lean_inc(v_thmName_4737_);
{
struct lean_results_1 _res = l_Lean_executeReservedNameAction(v_thmName_4737_, v_a_4723_, v_a_4724_);
v___y_4769_ = _res.v0;
v___y_4770_ = _res.v1;
}
if (v___y_4770_ == 0)
{
lean_object* v___x_4771_; lean_object* v___x_4772_; 
lean_dec(v___y_4769_);
v___x_4771_ = lean_box(0);
lean_inc(v_thmName_4737_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1(v_thmName_4737_, v_levels_4720_, v___x_4771_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
v___x_4772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4772_, 0, _res.v0);
}
v___y_4763_ = v___x_4772_;
goto v___jp_4762_;
}
else
{
lean_dec(v_levels_4720_);
v_a_4739_ = v___y_4769_;
goto v___jp_4738_;
}
}
else
{
lean_object* v___x_4773_; lean_object* v___x_4774_; 
v___x_4773_ = lean_box(0);
lean_inc(v_thmName_4737_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__1(v_thmName_4737_, v_levels_4720_, v___x_4773_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
v___x_4774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4774_, 0, _res.v0);
}
v___y_4763_ = v___x_4774_;
goto v___jp_4762_;
}
v___jp_4726_:
{
lean_object* v_a_4728_; uint8_t v_tag_4729_; 
v_a_4728_ = lean_ctor_get(v_a_4727_, 0);
lean_inc(v_a_4728_);
lean_dec_ref(v_a_4727_);
v_tag_4729_ = 0;
struct lean_results_1 _res = {v_a_4728_, v_tag_4729_};
return _res;
}
v___jp_4730_:
{
lean_object* v_a_4732_; 
v_a_4732_ = lean_ctor_get(v___y_4731_, 0);
lean_inc(v_a_4732_);
lean_dec_ref(v___y_4731_);
v_a_4727_ = v_a_4732_;
goto v___jp_4726_;
}
v___jp_4733_:
{
lean_object* v___x_4734_; lean_object* v___x_4735_; 
v___x_4734_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0(v___x_4734_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
v___x_4735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4735_, 0, _res.v0);
}
v___y_4731_ = v___x_4735_;
goto v___jp_4730_;
}
v___jp_4738_:
{
uint8_t v___x_4740_; 
v___x_4740_ = l_Lean_Exception_isInterrupt(v_a_4739_);
if (v___x_4740_ == 0)
{
uint8_t v___x_4741_; 
lean_inc_ref(v_a_4739_);
v___x_4741_ = l_Lean_Exception_isRuntime(v_a_4739_);
if (v___x_4741_ == 0)
{
lean_object* v_toCold_4742_; lean_object* v_options_4743_; uint8_t v_hasTrace_4744_; 
v_toCold_4742_ = lean_ctor_get(v_a_4723_, 0);
v_options_4743_ = lean_ctor_get(v_toCold_4742_, 2);
v_hasTrace_4744_ = lean_ctor_get_uint8(v_options_4743_, sizeof(void*)*1);
if (v_hasTrace_4744_ == 0)
{
lean_dec_ref(v_a_4739_);
lean_dec(v_thmName_4737_);
goto v___jp_4733_;
}
else
{
lean_object* v_inheritedTraceOptions_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; uint8_t v___x_4748_; 
v_inheritedTraceOptions_4745_ = lean_ctor_get(v_toCold_4742_, 11);
v___x_4746_ = ((lean_object*)(l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2_));
v___x_4747_ = lean_obj_once(&l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_, &l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn___lam__0___closed__4_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2_);
v___x_4748_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4745_, v_options_4743_, v___x_4747_);
if (v___x_4748_ == 0)
{
lean_dec_ref(v_a_4739_);
lean_dec(v_thmName_4737_);
goto v___jp_4733_;
}
else
{
lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; lean_object* v___y_4756_; uint8_t v___y_4757_; 
v___x_4749_ = lean_obj_once(&l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1, &l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1_once, _init_l_Lean_Meta_mkCongrSimpForConst_x3f___closed__1);
v___x_4750_ = l_Lean_MessageData_ofName(v_thmName_4737_);
v___x_4751_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4751_, 0, v___x_4749_);
lean_ctor_set(v___x_4751_, 1, v___x_4750_);
v___x_4752_ = lean_obj_once(&l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3, &l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3_once, _init_l_Lean_Meta_mkCongrSimpForConst_x3f___closed__3);
v___x_4753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4753_, 0, v___x_4751_);
lean_ctor_set(v___x_4753_, 1, v___x_4752_);
v___x_4754_ = l_Lean_Exception_toMessageData(v_a_4739_);
lean_dec_ref(v_a_4739_);
v___x_4755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4755_, 0, v___x_4753_);
lean_ctor_set(v___x_4755_, 1, v___x_4754_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2__spec__4(v___x_4746_, v___x_4755_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
v___y_4756_ = _res.v0;
v___y_4757_ = _res.v1;
}
if (v___y_4757_ == 0)
{
lean_object* v___x_4758_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f___lam__0(v___y_4756_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_);
v___x_4758_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4758_, 0, _res.v0);
}
v___y_4731_ = v___x_4758_;
goto v___jp_4730_;
}
else
{
uint8_t v_tag_4759_; 
v_tag_4759_ = 1;
struct lean_results_1 _res = {v___y_4756_, v_tag_4759_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4760_; 
lean_dec(v_thmName_4737_);
v_tag_4760_ = 1;
struct lean_results_1 _res = {v_a_4739_, v_tag_4760_};
return _res;
}
}
else
{
uint8_t v_tag_4761_; 
lean_dec(v_thmName_4737_);
v_tag_4761_ = 1;
struct lean_results_1 _res = {v_a_4739_, v_tag_4761_};
return _res;
}
}
v___jp_4762_:
{
if (lean_ptr_tag(v___y_4763_) == 0)
{
lean_object* v_a_4764_; 
lean_dec(v_thmName_4737_);
v_a_4764_ = lean_ctor_get(v___y_4763_, 0);
lean_inc(v_a_4764_);
lean_dec_ref_known(v___y_4763_, 1);
v_a_4727_ = v_a_4764_;
goto v___jp_4726_;
}
else
{
lean_object* v_a_4765_; 
v_a_4765_ = lean_ctor_get(v___y_4763_, 0);
lean_inc(v_a_4765_);
lean_dec_ref_known(v___y_4763_, 1);
v_a_4739_ = v_a_4765_;
goto v___jp_4738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCongrSimpForConst_x3f___boxed(lean_object* v_declName_4775_, lean_object* v_levels_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_, lean_object* v_a_4779_, lean_object* v_a_4780_, lean_object* v_a_4781_){
_start:
{
lean_object* v_res_4782_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrSimpForConst_x3f(v_declName_4775_, v_levels_4776_, v_a_4777_, v_a_4778_, v_a_4779_, v_a_4780_);
v_res_4782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4782_, 0, _res.v0);
}
lean_dec(v_a_4780_);
lean_dec_ref(v_a_4779_);
lean_dec(v_a_4778_);
lean_dec_ref(v_a_4777_);
return v_res_4782_;
}
}
lean_object* runtime_initialize_Lean_AddDecl(uint8_t builtin);
lean_object* runtime_initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_CongrTheorems(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_instInhabitedCongrArgKind_default = _init_l_Lean_Meta_instInhabitedCongrArgKind_default();
l_Lean_Meta_instInhabitedCongrArgKind = _init_l_Lean_Meta_instInhabitedCongrArgKind();
res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_3482611248____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_118617060____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_congrKindsExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_congrKindsExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_1460259042____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_CongrTheorems_0__Lean_Meta_initFn_00___x40_Lean_Meta_CongrTheorems_4172217453____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_CongrTheorems(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_AddDecl(uint8_t builtin);
lean_object* initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_CongrTheorems(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_AddDecl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_CongrTheorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_CongrTheorems(builtin);
}
#ifdef __cplusplus
}
#endif
