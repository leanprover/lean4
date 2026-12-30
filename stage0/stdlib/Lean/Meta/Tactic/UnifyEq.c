// Lean compiler output
// Module: Lean.Meta.Tactic.UnifyEq
// Imports: public import Lean.Meta.Tactic.Injection import Lean.Meta.LitValues import Lean.Meta.StringLitProof import Init.Data.Nat.Internal.Linear import Init.Data.Char.Basic import Init.Data.Int.Basic import Init.Data.SInt.Basic import Lean.Meta.Tactic.OneFieldStructure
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
lean_object* l_Lean_Meta_OneFieldStructure_Bijection_inv(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_evalNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_substCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
struct lean_results_1 l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
struct lean_results_1 l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_getUInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
struct lean_results_1 l_Lean_Meta_getUInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getUInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
struct lean_results_1 l_Lean_Meta_getInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int8_dec_eq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_getInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int16_dec_eq(uint16_t, uint16_t);
struct lean_results_1 l_Lean_Meta_getInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int32_dec_eq(uint32_t, uint32_t);
struct lean_results_1 l_Lean_Meta_getInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int64_dec_eq(uint64_t, uint64_t);
lean_object* l_Lean_Level_ofNat(lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_collectForwardDeps(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkStringLitNeProof___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_injectionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ne_of_beq_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(152, 213, 144, 137, 140, 238, 73, 24)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "ne_of_toNat_beq_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(242, 84, 129, 199, 181, 37, 69, 95)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "ne_of_neg_toNat_beq_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(144, 99, 31, 109, 68, 235, 99, 37)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__9_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(105, 132, 165, 49, 57, 212, 177, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__12_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "ne_of_val_beq_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(37, 129, 185, 84, 165, 77, 20, 245)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__16_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(23, 116, 193, 2, 245, 244, 80, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__19_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(19, 142, 158, 229, 248, 103, 18, 168)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__22_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__24_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(101, 48, 5, 44, 219, 160, 121, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__25_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(153, 160, 209, 250, 44, 43, 85, 193)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__28_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__29_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__30_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__30_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(177, 201, 208, 243, 23, 206, 4, 18)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__31_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__32_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__33 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__33_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(254, 117, 38, 80, 176, 126, 99, 161)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__34_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__35 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__35_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__36 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__36_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__36_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(242, 180, 43, 253, 27, 114, 53, 71)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__37_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__38 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__38_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__39 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__39_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__39_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(33, 168, 88, 24, 55, 185, 59, 80)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__40_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__41 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__41_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__42 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__42_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__42_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(100, 248, 212, 194, 194, 182, 16, 71)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__43_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__44 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__44_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "ByteArray"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "ne_of_getAsNat!_beq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(16, 14, 5, 86, 33, 2, 113, 205)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(129, 105, 68, 118, 236, 199, 46, 27)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(100, 15, 236, 186, 254, 44, 170, 70)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "ne_of_toByteArray_getAsNat!_beq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(7, 129, 74, 87, 236, 194, 167, 197)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__18_value),LEAN_SCALAR_PTR_LITERAL(124, 104, 18, 182, 200, 74, 29, 227)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "z"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(6, 196, 150, 181, 147, 170, 254, 79)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Dependent elimination failed: Failed to solve equation"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nat case `"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "elimOffset"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(238, 85, 239, 193, 128, 115, 38, 143)}};
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(94, 91, 22, 141, 221, 120, 153, 253)}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__3_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "succ_ne_zero"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(87, 138, 114, 183, 27, 252, 104, 142)}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__5_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__6_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__6_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(106, 137, 24, 74, 49, 62, 0, 94)}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__8 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_Meta_unifyEq_x3f___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Expected an equality, but found"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_unifyEq_x3f___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(lean_object* v_mvarId_1_, lean_object* v_eqDecl_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v___x_10_; lean_object* v___y_11_; uint8_t v___y_12_; 
v___x_8_ = l_Lean_LocalDecl_fvarId(v_eqDecl_2_);
lean_inc(v___x_8_);
v___x_9_ = l_Lean_mkFVar(v___x_8_);
v___x_10_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_9_, v___x_10_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
if (v___y_12_ == 0)
{
lean_object* v___x_13_; 
lean_inc(v___y_11_);
v___x_13_ = lean_infer_type(v___y_11_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_15_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_13_, 1);
v___x_15_ = lean_whnf(v_a_14_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v___x_17_; lean_object* v___y_18_; uint8_t v___y_19_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_15_, 1);
v___x_17_ = l_Lean_LocalDecl_userName(v_eqDecl_2_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_1_, v___x_17_, v_a_16_, v___y_11_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
v___y_18_ = _res.v0;
v___y_19_ = _res.v1;
}
if (v___y_19_ == 0)
{
return l_Lean_MVarId_clear(v___y_18_, v___x_8_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
}
else
{
lean_dec(v___x_8_);
struct lean_results_1 _res = {v___y_18_, v___y_19_};
return _res;
}
}
else
{
lean_object* v_a_22_; uint8_t v_tag_23_; 
lean_dec(v___y_11_);
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_a_22_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_22_);
lean_dec_ref_known(v___x_15_, 1);
v_tag_23_ = 1;
struct lean_results_1 _res = {v_a_22_, v_tag_23_};
return _res;
}
}
else
{
lean_object* v_a_24_; uint8_t v_tag_25_; 
lean_dec(v___y_11_);
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_a_24_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_24_);
lean_dec_ref_known(v___x_13_, 1);
v_tag_25_ = 1;
struct lean_results_1 _res = {v_a_24_, v_tag_25_};
return _res;
}
}
else
{
uint8_t v_tag_26_; 
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_11_, v_tag_26_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27___boxed(lean_object* v_mvarId_27_, lean_object* v_eqDecl_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v_res_34_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(v_mvarId_27_, v_eqDecl_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_);
v_res_34_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_34_, 0, _res.v0);
}
lean_dec(v_a_32_);
lean_dec_ref(v_a_31_);
lean_dec(v_a_30_);
lean_dec_ref(v_a_29_);
lean_dec_ref(v_eqDecl_28_);
return v_res_34_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0(void){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_35_ = lean_unsigned_to_nat(0u);
v___x_36_ = l_Lean_mkNatLit(v___x_35_);
return v___x_36_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(lean_object* v_e_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___y_43_; uint8_t v___y_44_; 
lean_inc_ref(v_e_37_);
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_e_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
v___y_43_ = _res.v0;
v___y_44_ = _res.v1;
}
if (v___y_44_ == 0)
{
if (!lean_is_scalar(v___y_43_))
{
lean_object* v_val_47_; lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_57_; 
lean_dec_ref(v_e_37_);
v_val_47_ = lean_ctor_get(v___y_43_, 0);
v_isSharedCheck_57_ = !lean_is_exclusive(v___y_43_);
if (v_isSharedCheck_57_ == 0)
{
v___x_49_ = v___y_43_;
v_isShared_50_ = v_isSharedCheck_57_;
goto v_resetjp_48_;
}
else
{
lean_inc(v_val_47_);
lean_dec(v___y_43_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_57_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_54_; 
v___x_51_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0);
v___x_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
lean_ctor_set(v___x_52_, 1, v_val_47_);
if (v_isShared_50_ == 0)
{
lean_ctor_set(v___x_49_, 0, v___x_52_);
v___x_54_ = v___x_49_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v___x_52_);
v___x_54_ = v_reuseFailAlloc_56_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
uint8_t v_tag_55_; 
v_tag_55_ = 0;
struct lean_results_1 _res = {v___x_54_, v_tag_55_};
return _res;
}
}
}
else
{
return l_Lean_Meta_isOffset_x3f(v_e_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
}
}
else
{
uint8_t v_tag_58_; 
lean_dec_ref(v_e_37_);
v_tag_58_ = 1;
struct lean_results_1 _res = {v___y_43_, v_tag_58_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___boxed(lean_object* v_e_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_e_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(lean_object* v_a_153_, lean_object* v_b_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v___y_160_; uint8_t v___y_161_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
if (lean_obj_tag(v___y_160_) == 1)
{
lean_object* v_val_162_; lean_object* v___y_163_; uint8_t v___y_164_; 
lean_dec_ref(v_a_153_);
v_val_162_ = lean_ctor_get(v___y_160_, 0);
lean_inc(v_val_162_);
lean_dec_ref_known(v___y_160_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_163_ = _res.v0;
v___y_164_ = _res.v1;
}
lean_dec_ref(v_b_154_);
if (v___y_164_ == 0)
{
if (lean_obj_tag(v___y_163_) == 1)
{
lean_object* v_val_165_; uint8_t v___x_166_; 
v_val_165_ = lean_ctor_get(v___y_163_, 0);
lean_inc(v_val_165_);
lean_dec_ref_known(v___y_163_, 1);
v___x_166_ = lean_nat_dec_eq(v_val_162_, v_val_165_);
lean_dec(v_val_165_);
lean_dec(v_val_162_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; uint8_t v_tag_168_; 
v___x_167_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__3));
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_167_, v_tag_168_};
return _res;
}
else
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
v___x_169_ = lean_box(0);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
}
else
{
lean_object* v___x_171_; uint8_t v_tag_172_; 
lean_dec(v___y_163_);
lean_dec(v_val_162_);
v___x_171_ = lean_box(0);
v_tag_172_ = 0;
struct lean_results_1 _res = {v___x_171_, v_tag_172_};
return _res;
}
}
else
{
uint8_t v_tag_173_; 
lean_dec(v_val_162_);
v_tag_173_ = 1;
struct lean_results_1 _res = {v___y_163_, v_tag_173_};
return _res;
}
}
else
{
lean_object* v___y_174_; uint8_t v___y_175_; 
lean_dec(v___y_160_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_174_ = _res.v0;
v___y_175_ = _res.v1;
}
if (v___y_175_ == 0)
{
if (lean_obj_tag(v___y_174_) == 1)
{
lean_object* v_val_176_; lean_object* v___y_177_; uint8_t v___y_178_; 
lean_dec_ref(v_a_153_);
v_val_176_ = lean_ctor_get(v___y_174_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___y_174_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_177_ = _res.v0;
v___y_178_ = _res.v1;
}
if (v___y_178_ == 0)
{
if (lean_obj_tag(v___y_177_) == 1)
{
lean_object* v_val_179_; uint8_t v___x_180_; 
v_val_179_ = lean_ctor_get(v___y_177_, 0);
lean_inc(v_val_179_);
lean_dec_ref_known(v___y_177_, 1);
v___x_180_ = lean_int_dec_eq(v_val_176_, v_val_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_181_ = l_Int_toNat(v_val_176_);
lean_dec(v_val_176_);
v___x_182_ = l_Int_toNat(v_val_179_);
lean_dec(v_val_179_);
v___x_183_ = lean_nat_dec_eq(v___x_181_, v___x_182_);
lean_dec(v___x_182_);
lean_dec(v___x_181_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; uint8_t v_tag_185_; 
v___x_184_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__7));
v_tag_185_ = 0;
struct lean_results_1 _res = {v___x_184_, v_tag_185_};
return _res;
}
else
{
lean_object* v___x_186_; uint8_t v_tag_187_; 
v___x_186_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__10));
v_tag_187_ = 0;
struct lean_results_1 _res = {v___x_186_, v_tag_187_};
return _res;
}
}
else
{
lean_object* v___x_188_; uint8_t v_tag_189_; 
lean_dec(v_val_179_);
lean_dec(v_val_176_);
v___x_188_ = lean_box(0);
v_tag_189_ = 0;
struct lean_results_1 _res = {v___x_188_, v_tag_189_};
return _res;
}
}
else
{
lean_object* v___x_190_; uint8_t v_tag_191_; 
lean_dec(v___y_177_);
lean_dec(v_val_176_);
v___x_190_ = lean_box(0);
v_tag_191_ = 0;
struct lean_results_1 _res = {v___x_190_, v_tag_191_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
lean_dec(v_val_176_);
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_177_, v_tag_192_};
return _res;
}
}
else
{
lean_object* v___y_193_; uint8_t v___y_194_; 
lean_dec(v___y_174_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_193_ = _res.v0;
v___y_194_ = _res.v1;
}
if (v___y_194_ == 0)
{
if (lean_obj_tag(v___y_193_) == 1)
{
lean_object* v_val_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
lean_dec_ref(v_a_153_);
v_val_195_ = lean_ctor_get(v___y_193_, 0);
lean_inc(v_val_195_);
lean_dec_ref_known(v___y_193_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getCharValue_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
if (lean_obj_tag(v___y_196_) == 1)
{
lean_object* v_val_198_; uint32_t v___x_199_; uint32_t v___x_200_; uint8_t v___x_201_; 
v_val_198_ = lean_ctor_get(v___y_196_, 0);
lean_inc(v_val_198_);
lean_dec_ref_known(v___y_196_, 1);
v___x_199_ = lean_unbox_uint32(v_val_195_);
lean_dec(v_val_195_);
v___x_200_ = lean_unbox_uint32(v_val_198_);
lean_dec(v_val_198_);
v___x_201_ = lean_uint32_dec_eq(v___x_199_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; uint8_t v_tag_203_; 
v___x_202_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__13));
v_tag_203_ = 0;
struct lean_results_1 _res = {v___x_202_, v_tag_203_};
return _res;
}
else
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
v___x_204_ = lean_box(0);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
}
else
{
lean_object* v___x_206_; uint8_t v_tag_207_; 
lean_dec(v___y_196_);
lean_dec(v_val_195_);
v___x_206_ = lean_box(0);
v_tag_207_ = 0;
struct lean_results_1 _res = {v___x_206_, v_tag_207_};
return _res;
}
}
else
{
uint8_t v_tag_208_; 
lean_dec(v_val_195_);
v_tag_208_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_208_};
return _res;
}
}
else
{
lean_object* v___y_209_; uint8_t v___y_210_; 
lean_dec(v___y_193_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
if (lean_obj_tag(v___y_209_) == 1)
{
lean_object* v_val_211_; lean_object* v_fst_212_; lean_object* v_snd_213_; lean_object* v___y_214_; uint8_t v___y_215_; 
lean_dec_ref(v_a_153_);
v_val_211_ = lean_ctor_get(v___y_209_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___y_209_, 1);
v_fst_212_ = lean_ctor_get(v_val_211_, 0);
lean_inc(v_fst_212_);
v_snd_213_ = lean_ctor_get(v_val_211_, 1);
lean_inc(v_snd_213_);
lean_dec(v_val_211_);
{
struct lean_results_1 _res = l_Lean_Meta_getFinValue_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
if (lean_obj_tag(v___y_214_) == 1)
{
lean_object* v_val_219_; lean_object* v_fst_220_; lean_object* v_snd_221_; uint8_t v___x_222_; 
v_val_219_ = lean_ctor_get(v___y_214_, 0);
lean_inc(v_val_219_);
lean_dec_ref_known(v___y_214_, 1);
v_fst_220_ = lean_ctor_get(v_val_219_, 0);
lean_inc(v_fst_220_);
v_snd_221_ = lean_ctor_get(v_val_219_, 1);
lean_inc(v_snd_221_);
lean_dec(v_val_219_);
v___x_222_ = lean_nat_dec_eq(v_fst_212_, v_fst_220_);
lean_dec(v_fst_220_);
lean_dec(v_fst_212_);
if (v___x_222_ == 0)
{
lean_dec(v_snd_221_);
lean_dec(v_snd_213_);
goto v___jp_216_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = lean_nat_dec_eq(v_snd_213_, v_snd_221_);
lean_dec(v_snd_221_);
lean_dec(v_snd_213_);
if (v___x_223_ == 0)
{
lean_object* v___x_224_; uint8_t v_tag_225_; 
v___x_224_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__17));
v_tag_225_ = 0;
struct lean_results_1 _res = {v___x_224_, v_tag_225_};
return _res;
}
else
{
goto v___jp_216_;
}
}
}
else
{
lean_object* v___x_226_; uint8_t v_tag_227_; 
lean_dec(v___y_214_);
lean_dec(v_snd_213_);
lean_dec(v_fst_212_);
v___x_226_ = lean_box(0);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
v___jp_216_:
{
lean_object* v___x_217_; uint8_t v_tag_218_; 
v___x_217_ = lean_box(0);
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
else
{
uint8_t v_tag_228_; 
lean_dec(v_snd_213_);
lean_dec(v_fst_212_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_228_};
return _res;
}
}
else
{
lean_object* v___y_229_; uint8_t v___y_230_; 
lean_dec(v___y_209_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (v___y_230_ == 0)
{
if (lean_obj_tag(v___y_229_) == 1)
{
lean_object* v_val_231_; lean_object* v_fst_232_; lean_object* v_snd_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
lean_dec_ref(v_a_153_);
v_val_231_ = lean_ctor_get(v___y_229_, 0);
lean_inc(v_val_231_);
lean_dec_ref_known(v___y_229_, 1);
v_fst_232_ = lean_ctor_get(v_val_231_, 0);
lean_inc(v_fst_232_);
v_snd_233_ = lean_ctor_get(v_val_231_, 1);
lean_inc(v_snd_233_);
lean_dec(v_val_231_);
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
if (lean_obj_tag(v___y_234_) == 1)
{
lean_object* v_val_239_; lean_object* v_fst_240_; lean_object* v_snd_241_; uint8_t v___x_242_; 
v_val_239_ = lean_ctor_get(v___y_234_, 0);
lean_inc(v_val_239_);
lean_dec_ref_known(v___y_234_, 1);
v_fst_240_ = lean_ctor_get(v_val_239_, 0);
lean_inc(v_fst_240_);
v_snd_241_ = lean_ctor_get(v_val_239_, 1);
lean_inc(v_snd_241_);
lean_dec(v_val_239_);
v___x_242_ = lean_nat_dec_eq(v_fst_232_, v_fst_240_);
lean_dec(v_fst_240_);
lean_dec(v_fst_232_);
if (v___x_242_ == 0)
{
lean_dec(v_snd_241_);
lean_dec(v_snd_233_);
goto v___jp_236_;
}
else
{
uint8_t v___x_243_; 
v___x_243_ = lean_nat_dec_eq(v_snd_233_, v_snd_241_);
lean_dec(v_snd_241_);
lean_dec(v_snd_233_);
if (v___x_243_ == 0)
{
lean_object* v___x_244_; uint8_t v_tag_245_; 
v___x_244_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__20));
v_tag_245_ = 0;
struct lean_results_1 _res = {v___x_244_, v_tag_245_};
return _res;
}
else
{
goto v___jp_236_;
}
}
}
else
{
lean_object* v___x_246_; uint8_t v_tag_247_; 
lean_dec(v___y_234_);
lean_dec(v_snd_233_);
lean_dec(v_fst_232_);
v___x_246_ = lean_box(0);
v_tag_247_ = 0;
struct lean_results_1 _res = {v___x_246_, v_tag_247_};
return _res;
}
v___jp_236_:
{
lean_object* v___x_237_; uint8_t v_tag_238_; 
v___x_237_ = lean_box(0);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
}
else
{
uint8_t v_tag_248_; 
lean_dec(v_snd_233_);
lean_dec(v_fst_232_);
v_tag_248_ = 1;
struct lean_results_1 _res = {v___y_234_, v_tag_248_};
return _res;
}
}
else
{
lean_object* v___y_249_; uint8_t v___y_250_; 
lean_dec(v___y_229_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt8Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
if (lean_obj_tag(v___y_249_) == 1)
{
lean_object* v_val_251_; lean_object* v___y_252_; uint8_t v___y_253_; 
lean_dec_ref(v_a_153_);
v_val_251_ = lean_ctor_get(v___y_249_, 0);
lean_inc(v_val_251_);
lean_dec_ref_known(v___y_249_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt8Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
if (lean_obj_tag(v___y_252_) == 1)
{
lean_object* v_val_254_; uint8_t v___x_255_; uint8_t v___x_256_; uint8_t v___x_257_; 
v_val_254_ = lean_ctor_get(v___y_252_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v___y_252_, 1);
v___x_255_ = lean_unbox(v_val_251_);
lean_dec(v_val_251_);
v___x_256_ = lean_unbox(v_val_254_);
lean_dec(v_val_254_);
v___x_257_ = lean_uint8_dec_eq(v___x_255_, v___x_256_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; uint8_t v_tag_259_; 
v___x_258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__23));
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
else
{
lean_object* v___x_260_; uint8_t v_tag_261_; 
v___x_260_ = lean_box(0);
v_tag_261_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
}
else
{
lean_object* v___x_262_; uint8_t v_tag_263_; 
lean_dec(v___y_252_);
lean_dec(v_val_251_);
v___x_262_ = lean_box(0);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_262_, v_tag_263_};
return _res;
}
}
else
{
uint8_t v_tag_264_; 
lean_dec(v_val_251_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_252_, v_tag_264_};
return _res;
}
}
else
{
lean_object* v___y_265_; uint8_t v___y_266_; 
lean_dec(v___y_249_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt16Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
if (lean_obj_tag(v___y_265_) == 1)
{
lean_object* v_val_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
lean_dec_ref(v_a_153_);
v_val_267_ = lean_ctor_get(v___y_265_, 0);
lean_inc(v_val_267_);
lean_dec_ref_known(v___y_265_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt16Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
if (lean_obj_tag(v___y_268_) == 1)
{
lean_object* v_val_270_; uint16_t v___x_271_; uint16_t v___x_272_; uint8_t v___x_273_; 
v_val_270_ = lean_ctor_get(v___y_268_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v___y_268_, 1);
v___x_271_ = lean_unbox(v_val_267_);
lean_dec(v_val_267_);
v___x_272_ = lean_unbox(v_val_270_);
lean_dec(v_val_270_);
v___x_273_ = lean_uint16_dec_eq(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; uint8_t v_tag_275_; 
v___x_274_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__26));
v_tag_275_ = 0;
struct lean_results_1 _res = {v___x_274_, v_tag_275_};
return _res;
}
else
{
lean_object* v___x_276_; uint8_t v_tag_277_; 
v___x_276_ = lean_box(0);
v_tag_277_ = 0;
struct lean_results_1 _res = {v___x_276_, v_tag_277_};
return _res;
}
}
else
{
lean_object* v___x_278_; uint8_t v_tag_279_; 
lean_dec(v___y_268_);
lean_dec(v_val_267_);
v___x_278_ = lean_box(0);
v_tag_279_ = 0;
struct lean_results_1 _res = {v___x_278_, v_tag_279_};
return _res;
}
}
else
{
uint8_t v_tag_280_; 
lean_dec(v_val_267_);
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_280_};
return _res;
}
}
else
{
lean_object* v___y_281_; uint8_t v___y_282_; 
lean_dec(v___y_265_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt32Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_281_ = _res.v0;
v___y_282_ = _res.v1;
}
if (v___y_282_ == 0)
{
if (lean_obj_tag(v___y_281_) == 1)
{
lean_object* v_val_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
lean_dec_ref(v_a_153_);
v_val_283_ = lean_ctor_get(v___y_281_, 0);
lean_inc(v_val_283_);
lean_dec_ref_known(v___y_281_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt32Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
if (lean_obj_tag(v___y_284_) == 1)
{
lean_object* v_val_286_; uint32_t v___x_287_; uint32_t v___x_288_; uint8_t v___x_289_; 
v_val_286_ = lean_ctor_get(v___y_284_, 0);
lean_inc(v_val_286_);
lean_dec_ref_known(v___y_284_, 1);
v___x_287_ = lean_unbox_uint32(v_val_283_);
lean_dec(v_val_283_);
v___x_288_ = lean_unbox_uint32(v_val_286_);
lean_dec(v_val_286_);
v___x_289_ = lean_uint32_dec_eq(v___x_287_, v___x_288_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; uint8_t v_tag_291_; 
v___x_290_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__29));
v_tag_291_ = 0;
struct lean_results_1 _res = {v___x_290_, v_tag_291_};
return _res;
}
else
{
lean_object* v___x_292_; uint8_t v_tag_293_; 
v___x_292_ = lean_box(0);
v_tag_293_ = 0;
struct lean_results_1 _res = {v___x_292_, v_tag_293_};
return _res;
}
}
else
{
lean_object* v___x_294_; uint8_t v_tag_295_; 
lean_dec(v___y_284_);
lean_dec(v_val_283_);
v___x_294_ = lean_box(0);
v_tag_295_ = 0;
struct lean_results_1 _res = {v___x_294_, v_tag_295_};
return _res;
}
}
else
{
uint8_t v_tag_296_; 
lean_dec(v_val_283_);
v_tag_296_ = 1;
struct lean_results_1 _res = {v___y_284_, v_tag_296_};
return _res;
}
}
else
{
lean_object* v___y_297_; uint8_t v___y_298_; 
lean_dec(v___y_281_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt64Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
if (v___y_298_ == 0)
{
if (lean_obj_tag(v___y_297_) == 1)
{
lean_object* v_val_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
lean_dec_ref(v_a_153_);
v_val_299_ = lean_ctor_get(v___y_297_, 0);
lean_inc(v_val_299_);
lean_dec_ref_known(v___y_297_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getUInt64Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
if (lean_obj_tag(v___y_300_) == 1)
{
lean_object* v_val_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint8_t v___x_305_; 
v_val_302_ = lean_ctor_get(v___y_300_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v___y_300_, 1);
v___x_303_ = lean_unbox_uint64(v_val_299_);
lean_dec(v_val_299_);
v___x_304_ = lean_unbox_uint64(v_val_302_);
lean_dec(v_val_302_);
v___x_305_ = lean_uint64_dec_eq(v___x_303_, v___x_304_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; uint8_t v_tag_307_; 
v___x_306_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__32));
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
else
{
lean_object* v___x_308_; uint8_t v_tag_309_; 
v___x_308_ = lean_box(0);
v_tag_309_ = 0;
struct lean_results_1 _res = {v___x_308_, v_tag_309_};
return _res;
}
}
else
{
lean_object* v___x_310_; uint8_t v_tag_311_; 
lean_dec(v___y_300_);
lean_dec(v_val_299_);
v___x_310_ = lean_box(0);
v_tag_311_ = 0;
struct lean_results_1 _res = {v___x_310_, v_tag_311_};
return _res;
}
}
else
{
uint8_t v_tag_312_; 
lean_dec(v_val_299_);
v_tag_312_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_312_};
return _res;
}
}
else
{
lean_object* v___y_313_; uint8_t v___y_314_; 
lean_dec(v___y_297_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt8Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
if (lean_obj_tag(v___y_313_) == 1)
{
lean_object* v_val_315_; lean_object* v___y_316_; uint8_t v___y_317_; 
lean_dec_ref(v_a_153_);
v_val_315_ = lean_ctor_get(v___y_313_, 0);
lean_inc(v_val_315_);
lean_dec_ref_known(v___y_313_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getInt8Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
if (lean_obj_tag(v___y_316_) == 1)
{
lean_object* v_val_318_; uint8_t v___x_319_; uint8_t v___x_320_; uint8_t v___x_321_; 
v_val_318_ = lean_ctor_get(v___y_316_, 0);
lean_inc(v_val_318_);
lean_dec_ref_known(v___y_316_, 1);
v___x_319_ = lean_unbox(v_val_315_);
lean_dec(v_val_315_);
v___x_320_ = lean_unbox(v_val_318_);
lean_dec(v_val_318_);
v___x_321_ = lean_int8_dec_eq(v___x_319_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; uint8_t v_tag_323_; 
v___x_322_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__35));
v_tag_323_ = 0;
struct lean_results_1 _res = {v___x_322_, v_tag_323_};
return _res;
}
else
{
lean_object* v___x_324_; uint8_t v_tag_325_; 
v___x_324_ = lean_box(0);
v_tag_325_ = 0;
struct lean_results_1 _res = {v___x_324_, v_tag_325_};
return _res;
}
}
else
{
lean_object* v___x_326_; uint8_t v_tag_327_; 
lean_dec(v___y_316_);
lean_dec(v_val_315_);
v___x_326_ = lean_box(0);
v_tag_327_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_327_};
return _res;
}
}
else
{
uint8_t v_tag_328_; 
lean_dec(v_val_315_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___y_316_, v_tag_328_};
return _res;
}
}
else
{
lean_object* v___y_329_; uint8_t v___y_330_; 
lean_dec(v___y_313_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt16Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
if (lean_obj_tag(v___y_329_) == 1)
{
lean_object* v_val_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
lean_dec_ref(v_a_153_);
v_val_331_ = lean_ctor_get(v___y_329_, 0);
lean_inc(v_val_331_);
lean_dec_ref_known(v___y_329_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getInt16Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
if (v___y_333_ == 0)
{
if (lean_obj_tag(v___y_332_) == 1)
{
lean_object* v_val_334_; uint16_t v___x_335_; uint16_t v___x_336_; uint8_t v___x_337_; 
v_val_334_ = lean_ctor_get(v___y_332_, 0);
lean_inc(v_val_334_);
lean_dec_ref_known(v___y_332_, 1);
v___x_335_ = lean_unbox(v_val_331_);
lean_dec(v_val_331_);
v___x_336_ = lean_unbox(v_val_334_);
lean_dec(v_val_334_);
v___x_337_ = lean_int16_dec_eq(v___x_335_, v___x_336_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; uint8_t v_tag_339_; 
v___x_338_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__38));
v_tag_339_ = 0;
struct lean_results_1 _res = {v___x_338_, v_tag_339_};
return _res;
}
else
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
v___x_340_ = lean_box(0);
v_tag_341_ = 0;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
else
{
lean_object* v___x_342_; uint8_t v_tag_343_; 
lean_dec(v___y_332_);
lean_dec(v_val_331_);
v___x_342_ = lean_box(0);
v_tag_343_ = 0;
struct lean_results_1 _res = {v___x_342_, v_tag_343_};
return _res;
}
}
else
{
uint8_t v_tag_344_; 
lean_dec(v_val_331_);
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_332_, v_tag_344_};
return _res;
}
}
else
{
lean_object* v___y_345_; uint8_t v___y_346_; 
lean_dec(v___y_329_);
lean_inc_ref(v_a_153_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt32Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
if (lean_obj_tag(v___y_345_) == 1)
{
lean_object* v_val_347_; lean_object* v___y_348_; uint8_t v___y_349_; 
lean_dec_ref(v_a_153_);
v_val_347_ = lean_ctor_get(v___y_345_, 0);
lean_inc(v_val_347_);
lean_dec_ref_known(v___y_345_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getInt32Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
if (lean_obj_tag(v___y_348_) == 1)
{
lean_object* v_val_350_; uint32_t v___x_351_; uint32_t v___x_352_; uint8_t v___x_353_; 
v_val_350_ = lean_ctor_get(v___y_348_, 0);
lean_inc(v_val_350_);
lean_dec_ref_known(v___y_348_, 1);
v___x_351_ = lean_unbox_uint32(v_val_347_);
lean_dec(v_val_347_);
v___x_352_ = lean_unbox_uint32(v_val_350_);
lean_dec(v_val_350_);
v___x_353_ = lean_int32_dec_eq(v___x_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_354_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__41));
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
else
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
v___x_356_ = lean_box(0);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
else
{
lean_object* v___x_358_; uint8_t v_tag_359_; 
lean_dec(v___y_348_);
lean_dec(v_val_347_);
v___x_358_ = lean_box(0);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_359_};
return _res;
}
}
else
{
uint8_t v_tag_360_; 
lean_dec(v_val_347_);
v_tag_360_ = 1;
struct lean_results_1 _res = {v___y_348_, v_tag_360_};
return _res;
}
}
else
{
lean_object* v___y_361_; uint8_t v___y_362_; 
lean_dec(v___y_345_);
{
struct lean_results_1 _res = l_Lean_Meta_getInt64Value_x3f(v_a_153_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
if (lean_obj_tag(v___y_361_) == 1)
{
lean_object* v_val_363_; lean_object* v___y_364_; uint8_t v___y_365_; 
v_val_363_ = lean_ctor_get(v___y_361_, 0);
lean_inc(v_val_363_);
lean_dec_ref_known(v___y_361_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getInt64Value_x3f(v_b_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
if (lean_obj_tag(v___y_364_) == 1)
{
lean_object* v_val_366_; uint64_t v___x_367_; uint64_t v___x_368_; uint8_t v___x_369_; 
v_val_366_ = lean_ctor_get(v___y_364_, 0);
lean_inc(v_val_366_);
lean_dec_ref_known(v___y_364_, 1);
v___x_367_ = lean_unbox_uint64(v_val_363_);
lean_dec(v_val_363_);
v___x_368_ = lean_unbox_uint64(v_val_366_);
lean_dec(v_val_366_);
v___x_369_ = lean_int64_dec_eq(v___x_367_, v___x_368_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; uint8_t v_tag_371_; 
v___x_370_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__44));
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
else
{
lean_object* v___x_372_; uint8_t v_tag_373_; 
v___x_372_ = lean_box(0);
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
else
{
lean_object* v___x_374_; uint8_t v_tag_375_; 
lean_dec(v___y_364_);
lean_dec(v_val_363_);
v___x_374_ = lean_box(0);
v_tag_375_ = 0;
struct lean_results_1 _res = {v___x_374_, v_tag_375_};
return _res;
}
}
else
{
uint8_t v_tag_376_; 
lean_dec(v_val_363_);
v_tag_376_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_376_};
return _res;
}
}
else
{
lean_object* v___x_377_; uint8_t v_tag_378_; 
lean_dec(v___y_361_);
lean_dec_ref(v_b_154_);
v___x_377_ = lean_box(0);
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
else
{
uint8_t v_tag_379_; 
lean_dec_ref(v_b_154_);
v_tag_379_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_379_};
return _res;
}
}
}
else
{
uint8_t v_tag_380_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_380_};
return _res;
}
}
}
else
{
uint8_t v_tag_381_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_381_ = 1;
struct lean_results_1 _res = {v___y_329_, v_tag_381_};
return _res;
}
}
}
else
{
uint8_t v_tag_382_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_382_ = 1;
struct lean_results_1 _res = {v___y_313_, v_tag_382_};
return _res;
}
}
}
else
{
uint8_t v_tag_383_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_383_ = 1;
struct lean_results_1 _res = {v___y_297_, v_tag_383_};
return _res;
}
}
}
else
{
uint8_t v_tag_384_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_384_ = 1;
struct lean_results_1 _res = {v___y_281_, v_tag_384_};
return _res;
}
}
}
else
{
uint8_t v_tag_385_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_385_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_385_};
return _res;
}
}
}
else
{
uint8_t v_tag_386_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_386_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_386_};
return _res;
}
}
}
else
{
uint8_t v_tag_387_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_229_, v_tag_387_};
return _res;
}
}
}
else
{
uint8_t v_tag_388_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_388_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_388_};
return _res;
}
}
}
else
{
uint8_t v_tag_389_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_193_, v_tag_389_};
return _res;
}
}
}
else
{
uint8_t v_tag_390_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_390_ = 1;
struct lean_results_1 _res = {v___y_174_, v_tag_390_};
return _res;
}
}
}
else
{
uint8_t v_tag_391_; 
lean_dec_ref(v_b_154_);
lean_dec_ref(v_a_153_);
v_tag_391_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_391_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___boxed(lean_object* v_a_392_, lean_object* v_b_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(v_a_392_, v_b_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
return v_res_399_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; 
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = l_Lean_Level_ofNat(v___x_405_);
return v___x_406_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4(void){
_start:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = lean_box(0);
v___x_408_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3);
v___x_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v___x_407_);
return v___x_409_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4);
v___x_411_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2));
v___x_412_ = l_Lean_mkConst(v___x_411_, v___x_410_);
return v___x_412_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_416_ = lean_box(0);
v___x_417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__7));
v___x_418_ = l_Lean_mkConst(v___x_417_, v___x_416_);
return v___x_418_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_423_ = lean_box(0);
v___x_424_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10));
v___x_425_ = l_Lean_mkConst(v___x_424_, v___x_423_);
return v___x_425_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12(void){
_start:
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_426_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11);
v___x_427_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8);
v___x_428_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5);
v___x_429_ = l_Lean_mkAppB(v___x_428_, v___x_427_, v___x_426_);
return v___x_429_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(lean_object* v_a_443_, lean_object* v_b_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v___y_454_; lean_object* v___y_455_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; lean_object* v___y_463_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; 
if (lean_ptr_tag(v_a_443_) == 9)
{
lean_object* v_a_531_; 
v_a_531_ = lean_ctor_get(v_a_443_, 0);
if (lean_ptr_tag(v_a_531_) == 1)
{
lean_inc_ref(v_a_531_);
lean_dec_ref_known(v_a_443_, 1);
if (lean_ptr_tag(v_b_444_) == 9)
{
lean_object* v_a_532_; 
v_a_532_ = lean_ctor_get(v_b_444_, 0);
lean_inc_ref(v_a_532_);
lean_dec_ref_known(v_b_444_, 1);
if (lean_ptr_tag(v_a_532_) == 1)
{
lean_object* v_val_533_; lean_object* v_val_534_; lean_object* v___x_536_; uint8_t v_isShared_537_; uint8_t v_isSharedCheck_555_; 
v_val_533_ = lean_ctor_get(v_a_531_, 0);
lean_inc_ref(v_val_533_);
lean_dec_ref_known(v_a_531_, 1);
v_val_534_ = lean_ctor_get(v_a_532_, 0);
v_isSharedCheck_555_ = !lean_is_exclusive(v_a_532_);
if (v_isSharedCheck_555_ == 0)
{
v___x_536_ = v_a_532_;
v_isShared_537_ = v_isSharedCheck_555_;
goto v_resetjp_535_;
}
else
{
lean_inc(v_val_534_);
lean_dec(v_a_532_);
v___x_536_ = lean_box(0);
v_isShared_537_ = v_isSharedCheck_555_;
goto v_resetjp_535_;
}
v_resetjp_535_:
{
uint8_t v___x_538_; 
v___x_538_ = lean_string_dec_eq(v_val_533_, v_val_534_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; lean_object* v___x_540_; lean_object* v_env_541_; lean_object* v___x_542_; uint8_t v___x_543_; 
v___x_539_ = 1;
v___x_540_ = lean_st_ref_get(v_a_448_);
v_env_541_ = lean_ctor_get(v___x_540_, 0);
lean_inc_ref(v_env_541_);
lean_dec(v___x_540_);
v___x_542_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19));
v___x_543_ = l_Lean_Environment_contains(v_env_541_, v___x_542_, v___x_539_);
lean_dec_ref(v_env_541_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; uint8_t v_tag_545_; 
lean_del_object(v___x_536_);
lean_dec_ref(v_val_534_);
lean_dec_ref(v_val_533_);
v___x_544_ = lean_box(0);
v_tag_545_ = 0;
struct lean_results_1 _res = {v___x_544_, v_tag_545_};
return _res;
}
else
{
lean_object* v___y_546_; uint8_t v___y_547_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkStringLitNeProof___redArg(v_val_533_, v_val_534_);
v___y_546_ = _res.v0;
v___y_547_ = _res.v1;
}
if (v___y_547_ == 0)
{
lean_object* v___x_549_; 
if (v_isShared_537_ == 0)
{
lean_ctor_set(v___x_536_, 0, v___y_546_);
v___x_549_ = v___x_536_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v___y_546_);
v___x_549_ = v_reuseFailAlloc_551_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
uint8_t v_tag_550_; 
v_tag_550_ = 0;
struct lean_results_1 _res = {v___x_549_, v_tag_550_};
return _res;
}
}
else
{
uint8_t v_tag_552_; 
lean_del_object(v___x_536_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_546_, v_tag_552_};
return _res;
}
}
}
else
{
lean_object* v___x_553_; uint8_t v_tag_554_; 
lean_del_object(v___x_536_);
lean_dec_ref(v_val_534_);
lean_dec_ref(v_val_533_);
v___x_553_ = lean_box(0);
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_532_);
lean_dec_ref_known(v_a_531_, 1);
goto v___jp_528_;
}
}
else
{
lean_dec_ref_known(v_a_531_, 1);
lean_dec_ref(v_b_444_);
goto v___jp_528_;
}
}
else
{
v___y_501_ = v_a_445_;
v___y_502_ = v_a_446_;
v___y_503_ = v_a_447_;
v___y_504_ = v_a_448_;
goto v___jp_500_;
}
}
else
{
v___y_501_ = v_a_445_;
v___y_502_ = v_a_446_;
v___y_503_ = v_a_447_;
v___y_504_ = v_a_448_;
goto v___jp_500_;
}
v___jp_450_:
{
lean_object* v___x_451_; uint8_t v_tag_452_; 
v___x_451_ = lean_box(0);
v_tag_452_ = 0;
struct lean_results_1 _res = {v___x_451_, v_tag_452_};
return _res;
}
v___jp_453_:
{
lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v_tag_458_; 
lean_inc_ref(v___y_454_);
v___x_456_ = l_Lean_mkApp3(v___y_455_, v_a_443_, v_b_444_, v___y_454_);
v___x_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_457_, 0, v___x_456_);
v_tag_458_ = 0;
struct lean_results_1 _res = {v___x_457_, v_tag_458_};
return _res;
}
v___jp_459_:
{
lean_object* v___y_464_; uint8_t v___y_465_; 
lean_inc_ref(v_a_443_);
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_a_443_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_464_ = _res.v0;
v___y_465_ = _res.v1;
}
if (v___y_465_ == 0)
{
lean_object* v___y_466_; uint8_t v___y_467_; 
lean_inc_ref(v_b_444_);
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_b_444_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
uint8_t v___x_468_; 
v___x_468_ = lean_expr_eqv(v___y_464_, v_a_443_);
lean_dec(v___y_464_);
if (v___x_468_ == 0)
{
lean_dec(v___y_466_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
goto v___jp_450_;
}
else
{
uint8_t v___x_469_; 
v___x_469_ = lean_expr_eqv(v___y_466_, v_b_444_);
lean_dec(v___y_466_);
if (v___x_469_ == 0)
{
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
goto v___jp_450_;
}
else
{
lean_object* v___y_470_; uint8_t v___y_471_; 
lean_inc_ref(v_b_444_);
lean_inc_ref(v_a_443_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(v_a_443_, v_b_444_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
if (lean_obj_tag(v___y_470_) == 1)
{
lean_object* v_val_472_; lean_object* v___x_473_; lean_object* v_env_474_; uint8_t v___x_475_; 
v_val_472_ = lean_ctor_get(v___y_470_, 0);
lean_inc(v_val_472_);
lean_dec_ref_known(v___y_470_, 1);
v___x_473_ = lean_st_ref_get(v___y_463_);
v_env_474_ = lean_ctor_get(v___x_473_, 0);
lean_inc_ref(v_env_474_);
lean_dec(v___x_473_);
v___x_475_ = l_Lean_Environment_contains(v_env_474_, v_val_472_, v___x_468_);
lean_dec_ref(v_env_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; uint8_t v_tag_477_; 
lean_dec(v_val_472_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v___x_476_ = lean_box(0);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
else
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_478_ = lean_box(0);
v___x_479_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12);
lean_inc_ref(v_a_443_);
v___x_480_ = lean_infer_type(v_a_443_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
if (lean_ptr_tag(v___x_480_) == 0)
{
lean_object* v_a_481_; lean_object* v___y_482_; uint8_t v___y_483_; 
v_a_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_a_481_);
lean_dec_ref_known(v___x_480_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_a_481_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v___y_482_ = _res.v0;
v___y_483_ = _res.v1;
}
if (v___y_483_ == 0)
{
uint8_t v___x_484_; 
v___x_484_ = l_Lean_Expr_isApp(v___y_482_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; 
lean_dec(v___y_482_);
v___x_485_ = l_Lean_mkConst(v_val_472_, v___x_478_);
v___y_454_ = v___x_479_;
v___y_455_ = v___x_485_;
goto v___jp_453_;
}
else
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_486_ = l_Lean_mkConst(v_val_472_, v___x_478_);
v___x_487_ = l_Lean_Expr_appArg_x21(v___y_482_);
lean_dec(v___y_482_);
v___x_488_ = l_Lean_Expr_app___override(v___x_486_, v___x_487_);
v___y_454_ = v___x_479_;
v___y_455_ = v___x_488_;
goto v___jp_453_;
}
}
else
{
uint8_t v_tag_489_; 
lean_dec(v_val_472_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v_tag_489_ = 1;
struct lean_results_1 _res = {v___y_482_, v_tag_489_};
return _res;
}
}
else
{
lean_object* v_a_490_; uint8_t v_tag_491_; 
lean_dec(v_val_472_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v_a_490_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_a_490_);
lean_dec_ref_known(v___x_480_, 1);
v_tag_491_ = 1;
struct lean_results_1 _res = {v_a_490_, v_tag_491_};
return _res;
}
}
}
else
{
lean_object* v___x_492_; uint8_t v_tag_493_; 
lean_dec(v___y_470_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v___x_492_ = lean_box(0);
v_tag_493_ = 0;
struct lean_results_1 _res = {v___x_492_, v_tag_493_};
return _res;
}
}
else
{
uint8_t v_tag_494_; 
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v_tag_494_ = 1;
struct lean_results_1 _res = {v___y_470_, v_tag_494_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_495_; 
lean_dec(v___y_464_);
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_495_};
return _res;
}
}
else
{
uint8_t v_tag_496_; 
lean_dec_ref(v_b_444_);
lean_dec_ref(v_a_443_);
v_tag_496_ = 1;
struct lean_results_1 _res = {v___y_464_, v_tag_496_};
return _res;
}
}
v___jp_497_:
{
lean_object* v___x_498_; uint8_t v_tag_499_; 
v___x_498_ = lean_box(0);
v_tag_499_ = 0;
struct lean_results_1 _res = {v___x_498_, v_tag_499_};
return _res;
}
v___jp_500_:
{
if (lean_ptr_tag(v_a_443_) == 9)
{
lean_object* v_a_505_; 
v_a_505_ = lean_ctor_get(v_a_443_, 0);
if (lean_ptr_tag(v_a_505_) == 2)
{
lean_inc_ref(v_a_505_);
lean_dec_ref_known(v_a_443_, 1);
if (lean_ptr_tag(v_b_444_) == 9)
{
lean_object* v_a_506_; 
v_a_506_ = lean_ctor_get(v_b_444_, 0);
lean_inc_ref(v_a_506_);
lean_dec_ref_known(v_b_444_, 1);
if (lean_ptr_tag(v_a_506_) == 2)
{
lean_object* v_val_507_; lean_object* v_val_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_527_; 
v_val_507_ = lean_ctor_get(v_a_505_, 0);
lean_inc_ref(v_val_507_);
lean_dec_ref_known(v_a_505_, 1);
v_val_508_ = lean_ctor_get(v_a_506_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v_a_506_);
if (v_isSharedCheck_527_ == 0)
{
v___x_510_ = v_a_506_;
v_isShared_511_ = v_isSharedCheck_527_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_val_508_);
lean_dec(v_a_506_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_527_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
uint8_t v___x_512_; 
v___x_512_ = lean_sarray_dec_eq(v_val_507_, v_val_508_);
if (v___x_512_ == 0)
{
uint8_t v___x_513_; lean_object* v___x_514_; lean_object* v_env_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_513_ = 1;
v___x_514_ = lean_st_ref_get(v___y_504_);
v_env_515_ = lean_ctor_get(v___x_514_, 0);
lean_inc_ref(v_env_515_);
lean_dec(v___x_514_);
v___x_516_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16));
v___x_517_ = l_Lean_Environment_contains(v_env_515_, v___x_516_, v___x_513_);
lean_dec_ref(v_env_515_);
if (v___x_517_ == 0)
{
lean_object* v___x_518_; uint8_t v_tag_519_; 
lean_del_object(v___x_510_);
lean_dec_ref(v_val_508_);
lean_dec_ref(v_val_507_);
v___x_518_ = lean_box(0);
v_tag_519_ = 0;
struct lean_results_1 _res = {v___x_518_, v_tag_519_};
return _res;
}
else
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_507_, v_val_508_);
if (v_isShared_511_ == 0)
{
lean_ctor_set_tag(v___x_510_, 1);
lean_ctor_set(v___x_510_, 0, v___x_520_);
v___x_522_ = v___x_510_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_520_);
v___x_522_ = v_reuseFailAlloc_524_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
uint8_t v_tag_523_; 
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
}
}
else
{
lean_object* v___x_525_; uint8_t v_tag_526_; 
lean_del_object(v___x_510_);
lean_dec_ref(v_val_508_);
lean_dec_ref(v_val_507_);
v___x_525_ = lean_box(0);
v_tag_526_ = 0;
struct lean_results_1 _res = {v___x_525_, v_tag_526_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_506_);
lean_dec_ref_known(v_a_505_, 1);
goto v___jp_497_;
}
}
else
{
lean_dec_ref_known(v_a_505_, 1);
lean_dec_ref(v_b_444_);
goto v___jp_497_;
}
}
else
{
v___y_460_ = v___y_501_;
v___y_461_ = v___y_502_;
v___y_462_ = v___y_503_;
v___y_463_ = v___y_504_;
goto v___jp_459_;
}
}
else
{
v___y_460_ = v___y_501_;
v___y_461_ = v___y_502_;
v___y_462_ = v___y_503_;
v___y_463_ = v___y_504_;
goto v___jp_459_;
}
}
v___jp_528_:
{
lean_object* v___x_529_; uint8_t v_tag_530_; 
v___x_529_ = lean_box(0);
v_tag_530_ = 0;
struct lean_results_1 _res = {v___x_529_, v_tag_530_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___boxed(lean_object* v_a_556_, lean_object* v_b_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_){
_start:
{
lean_object* v_res_563_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(v_a_556_, v_b_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_);
v_res_563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_563_, 0, _res.v0);
}
lean_dec(v_a_561_);
lean_dec_ref(v_a_560_);
lean_dec(v_a_559_);
lean_dec_ref(v_a_558_);
return v_res_563_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(lean_object* v_x_564_, lean_object* v_x_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
if (!lean_is_scalar(v_x_565_))
{
lean_object* v_head_572_; lean_object* v_tail_573_; lean_object* v___x_574_; lean_object* v___y_575_; uint8_t v___y_576_; 
v_head_572_ = lean_ctor_get(v_x_565_, 0);
lean_inc(v_head_572_);
v_tail_573_ = lean_ctor_get(v_x_565_, 1);
lean_inc(v_tail_573_);
lean_dec_ref_known(v_x_565_, 2);
v___x_574_ = l_Lean_Meta_OneFieldStructure_Bijection_inv(v_head_572_);
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(v___x_574_, v_x_564_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
if (v___y_576_ == 0)
{
v_x_564_ = v___y_575_;
v_x_565_ = v_tail_573_;
goto _start;
}
else
{
lean_dec(v_tail_573_);
struct lean_results_1 _res = {v___y_575_, v___y_576_};
return _res;
}
}
else
{
uint8_t v_tag_571_; 
v_tag_571_ = 0;
struct lean_results_1 _res = {v_x_564_, v_tag_571_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0___boxed(lean_object* v_x_579_, lean_object* v_x_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_){
_start:
{
lean_object* v_res_586_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(v_x_579_, v_x_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_);
v_res_586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_586_, 0, _res.v0);
}
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
return v_res_586_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(lean_object* v_bijectionsInsideOut_587_, lean_object* v_e_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_List_reverse___redArg(v_bijectionsInsideOut_587_);
return l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(v_e_588_, v___x_594_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed(lean_object* v_bijectionsInsideOut_597_, lean_object* v_e_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(v_bijectionsInsideOut_597_, v_e_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
return v_res_604_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(uint8_t v___x_605_, lean_object* v_x_606_){
_start:
{
return v___x_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed(lean_object* v___x_607_, lean_object* v_x_608_){
_start:
{
uint8_t v___x_5318__boxed_609_; uint8_t v_res_610_; lean_object* v_r_611_; 
v___x_5318__boxed_609_ = lean_unbox(v___x_607_);
v_res_610_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(v___x_5318__boxed_609_, v_x_608_);
lean_dec(v_x_608_);
v_r_611_ = lean_box(v_res_610_);
return v_r_611_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(lean_object* v___f_612_, uint8_t v___x_613_, uint8_t v___x_614_, lean_object* v_z_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
lean_object* v___x_621_; 
lean_inc(v___y_619_);
lean_inc_ref(v___y_618_);
lean_inc(v___y_617_);
lean_inc_ref(v___y_616_);
lean_inc_ref(v_z_615_);
v___x_621_ = lean_apply_6(v___f_612_, v_z_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, lean_box(0));
if (lean_ptr_tag(v___x_621_) == 0)
{
lean_object* v_a_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; uint8_t v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v_a_622_ = lean_ctor_get(v___x_621_, 0);
lean_inc(v_a_622_);
lean_dec_ref_known(v___x_621_, 1);
v___x_623_ = lean_unsigned_to_nat(1u);
v___x_624_ = lean_mk_empty_array_with_capacity(v___x_623_);
v___x_625_ = lean_array_push(v___x_624_, v_z_615_);
v___x_626_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_625_, v_a_622_, v___x_613_, v___x_614_, v___x_613_, v___x_614_, v___x_626_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec_ref(v___x_625_);
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
else
{
lean_dec_ref(v_z_615_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_621_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_621_);
lean_dec_ref(v___x_621_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2___boxed(lean_object* v___f_629_, lean_object* v___x_630_, lean_object* v___x_631_, lean_object* v_z_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
uint8_t v___x_5327__boxed_638_; uint8_t v___x_5328__boxed_639_; lean_object* v_res_640_; 
v___x_5327__boxed_638_ = lean_unbox(v___x_630_);
v___x_5328__boxed_639_ = lean_unbox(v___x_631_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(v___f_629_, v___x_5327__boxed_638_, v___x_5328__boxed_639_, v_z_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
return v_res_640_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(lean_object* v_k_641_, lean_object* v_t_642_){
_start:
{
if (!lean_is_scalar(v_t_642_))
{
lean_object* v_k_643_; lean_object* v_l_644_; lean_object* v_r_645_; uint8_t v___x_646_; 
v_k_643_ = lean_ctor_get(v_t_642_, 1);
v_l_644_ = lean_ctor_get(v_t_642_, 3);
v_r_645_ = lean_ctor_get(v_t_642_, 4);
v___x_646_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_641_, v_k_643_);
switch(v___x_646_)
{
case 0:
{
v_t_642_ = v_l_644_;
goto _start;
}
case 1:
{
uint8_t v___x_648_; 
v___x_648_ = 1;
return v___x_648_;
}
case 2:
{
v_t_642_ = v_r_645_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_650_; 
v___x_650_ = 0;
return v___x_650_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg___boxed(lean_object* v_k_651_, lean_object* v_t_652_){
_start:
{
uint8_t v_res_653_; lean_object* v_r_654_; 
v_res_653_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v_k_651_, v_t_652_);
lean_dec(v_t_652_);
lean_dec(v_k_651_);
v_r_654_ = lean_box(v_res_653_);
return v_r_654_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3(lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
uint8_t v___x_657_; 
v___x_657_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v___y_656_, v___y_655_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3___boxed(lean_object* v___y_658_, lean_object* v___y_659_){
_start:
{
uint8_t v_res_660_; lean_object* v_r_661_; 
v_res_660_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3(v___y_658_, v___y_659_);
lean_dec(v___y_659_);
lean_dec(v___y_658_);
v_r_661_ = lean_box(v_res_660_);
return v_r_661_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1(uint8_t v___x_662_, lean_object* v_x_663_){
_start:
{
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1___boxed(lean_object* v___x_664_, lean_object* v_x_665_){
_start:
{
uint8_t v___x_5393__boxed_666_; uint8_t v_res_667_; lean_object* v_r_668_; 
v___x_5393__boxed_666_ = lean_unbox(v___x_664_);
v_res_667_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1(v___x_5393__boxed_666_, v_x_665_);
lean_dec(v_x_665_);
v_r_668_ = lean_box(v_res_667_);
return v_r_668_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0(lean_object* v___y_669_, lean_object* v___y_670_){
_start:
{
uint8_t v___x_671_; 
v___x_671_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v___y_670_, v___y_669_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0___boxed(lean_object* v___y_672_, lean_object* v___y_673_){
_start:
{
uint8_t v_res_674_; lean_object* v_r_675_; 
v_res_674_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0(v___y_672_, v___y_673_);
lean_dec(v___y_673_);
lean_dec(v___y_672_);
v_r_675_ = lean_box(v_res_674_);
return v_r_675_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_679_ = lean_box(0);
v___x_680_ = lean_unsigned_to_nat(16u);
v___x_681_ = lean_mk_array(v___x_680_, v___x_679_);
return v___x_681_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set(v___x_684_, 1, v___x_682_);
return v___x_684_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(lean_object* v___y_685_, lean_object* v_as_686_, size_t v_i_687_, size_t v_stop_688_, lean_object* v___y_689_){
_start:
{
uint8_t v___x_691_; uint8_t v___x_692_; 
v___x_691_ = 0;
v___x_692_ = lean_usize_dec_eq(v_i_687_, v_stop_688_);
if (v___x_692_ == 0)
{
lean_object* v___f_693_; lean_object* v___f_694_; uint8_t v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; uint8_t v_fst_699_; lean_object* v_mctx_700_; lean_object* v___y_722_; lean_object* v_mctx_727_; lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
lean_inc(v___y_685_);
v___f_693_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_693_, 0, v___y_685_);
v___f_694_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__0));
v___x_695_ = 1;
v___x_696_ = lean_array_uget_borrowed(v_as_686_, v_i_687_);
v___x_697_ = lean_st_ref_get(v___y_689_);
v_mctx_727_ = lean_ctor_get(v___x_697_, 0);
lean_inc_ref_n(v_mctx_727_, 2);
lean_dec(v___x_697_);
v___x_728_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2);
v___x_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
lean_ctor_set(v___x_729_, 1, v_mctx_727_);
v___x_730_ = l_Lean_Expr_hasFVar(v___x_696_);
if (v___x_730_ == 0)
{
uint8_t v___x_731_; 
v___x_731_ = l_Lean_Expr_hasMVar(v___x_696_);
if (v___x_731_ == 0)
{
lean_dec_ref_known(v___x_729_, 2);
lean_dec_ref(v___f_693_);
v_fst_699_ = v___x_731_;
v_mctx_700_ = v_mctx_727_;
goto v___jp_698_;
}
else
{
lean_object* v___x_732_; 
lean_dec_ref(v_mctx_727_);
lean_inc(v___x_696_);
v___x_732_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_693_, v___f_694_, v___x_696_, v___x_729_);
v___y_722_ = v___x_732_;
goto v___jp_721_;
}
}
else
{
lean_object* v___x_733_; 
lean_dec_ref(v_mctx_727_);
lean_inc(v___x_696_);
v___x_733_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_693_, v___f_694_, v___x_696_, v___x_729_);
v___y_722_ = v___x_733_;
goto v___jp_721_;
}
v___jp_698_:
{
lean_object* v___x_701_; lean_object* v_cache_702_; lean_object* v_zetaDeltaFVarIds_703_; lean_object* v_postponed_704_; lean_object* v_diag_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_719_; 
v___x_701_ = lean_st_ref_take(v___y_689_);
v_cache_702_ = lean_ctor_get(v___x_701_, 1);
v_zetaDeltaFVarIds_703_ = lean_ctor_get(v___x_701_, 2);
v_postponed_704_ = lean_ctor_get(v___x_701_, 3);
v_diag_705_ = lean_ctor_get(v___x_701_, 4);
v_isSharedCheck_719_ = !lean_is_exclusive(v___x_701_);
if (v_isSharedCheck_719_ == 0)
{
lean_object* v_unused_720_; 
v_unused_720_ = lean_ctor_get(v___x_701_, 0);
lean_dec(v_unused_720_);
v___x_707_ = v___x_701_;
v_isShared_708_ = v_isSharedCheck_719_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_diag_705_);
lean_inc(v_postponed_704_);
lean_inc(v_zetaDeltaFVarIds_703_);
lean_inc(v_cache_702_);
lean_dec(v___x_701_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_719_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
lean_ctor_set(v___x_707_, 0, v_mctx_700_);
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v_mctx_700_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_cache_702_);
lean_ctor_set(v_reuseFailAlloc_718_, 2, v_zetaDeltaFVarIds_703_);
lean_ctor_set(v_reuseFailAlloc_718_, 3, v_postponed_704_);
lean_ctor_set(v_reuseFailAlloc_718_, 4, v_diag_705_);
v___x_710_ = v_reuseFailAlloc_718_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; 
v___x_711_ = lean_st_ref_put(v___y_689_, v___x_710_);
if (v_fst_699_ == 0)
{
size_t v___x_712_; size_t v___x_713_; 
v___x_712_ = ((size_t)1ULL);
v___x_713_ = lean_usize_add(v_i_687_, v___x_712_);
v_i_687_ = v___x_713_;
goto _start;
}
else
{
uint8_t v_tag_716_; lean_object* v___x_717_; 
lean_dec(v___y_685_);
v_tag_716_ = 0;
v___x_717_ = lean_box(v___x_695_);
struct lean_results_1 _res = {v___x_717_, v_tag_716_};
return _res;
}
}
}
}
v___jp_721_:
{
lean_object* v_snd_723_; lean_object* v_fst_724_; lean_object* v_mctx_725_; uint8_t v___x_726_; 
v_snd_723_ = lean_ctor_get(v___y_722_, 1);
lean_inc(v_snd_723_);
v_fst_724_ = lean_ctor_get(v___y_722_, 0);
lean_inc(v_fst_724_);
lean_dec_ref(v___y_722_);
v_mctx_725_ = lean_ctor_get(v_snd_723_, 1);
lean_inc_ref(v_mctx_725_);
lean_dec(v_snd_723_);
v___x_726_ = lean_unbox(v_fst_724_);
lean_dec(v_fst_724_);
v_fst_699_ = v___x_726_;
v_mctx_700_ = v_mctx_725_;
goto v___jp_698_;
}
}
else
{
uint8_t v_tag_734_; lean_object* v___x_735_; 
lean_dec(v___y_685_);
v_tag_734_ = 0;
v___x_735_ = lean_box(v___x_691_);
struct lean_results_1 _res = {v___x_735_, v_tag_734_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___boxed(lean_object* v___y_736_, lean_object* v_as_737_, lean_object* v_i_738_, lean_object* v_stop_739_, lean_object* v___y_740_, lean_object* v___y_741_){
_start:
{
size_t v_i_boxed_742_; size_t v_stop_boxed_743_; lean_object* v_res_744_; 
v_i_boxed_742_ = lean_unbox_usize(v_i_738_);
lean_dec(v_i_738_);
v_stop_boxed_743_ = lean_unbox_usize(v_stop_739_);
lean_dec(v_stop_739_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_736_, v_as_737_, v_i_boxed_742_, v_stop_boxed_743_, v___y_740_);
v_res_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_744_, 0, _res.v0);
}
lean_dec(v___y_740_);
lean_dec_ref(v_as_737_);
return v_res_744_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(lean_object* v___y_745_, lean_object* v_x_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
if (!lean_is_scalar(v_x_746_))
{
lean_object* v_head_755_; lean_object* v_tail_756_; lean_object* v_params_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v___x_760_; 
v_head_755_ = lean_ctor_get(v_x_746_, 0);
v_tail_756_ = lean_ctor_get(v_x_746_, 1);
v_params_757_ = lean_ctor_get(v_head_755_, 2);
v___x_758_ = lean_unsigned_to_nat(0u);
v___x_759_ = lean_array_get_size(v_params_757_);
v___x_760_ = lean_nat_dec_lt(v___x_758_, v___x_759_);
if (v___x_760_ == 0)
{
v_x_746_ = v_tail_756_;
goto _start;
}
else
{
if (v___x_760_ == 0)
{
v_x_746_ = v_tail_756_;
goto _start;
}
else
{
size_t v___x_765_; size_t v___x_766_; lean_object* v___y_767_; uint8_t v___y_768_; 
v___x_765_ = ((size_t)0ULL);
v___x_766_ = lean_usize_of_nat(v___x_759_);
lean_inc(v___y_745_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_745_, v_params_757_, v___x_765_, v___x_766_, v___y_748_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
uint8_t v___x_769_; 
v___x_769_ = lean_unbox(v___y_767_);
if (v___x_769_ == 0)
{
lean_dec(v___y_767_);
v_x_746_ = v_tail_756_;
goto _start;
}
else
{
lean_dec(v___y_745_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
else
{
lean_dec(v___y_745_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
}
}
else
{
uint8_t v___x_752_; uint8_t v_tag_753_; lean_object* v___x_754_; 
lean_dec(v___y_745_);
v___x_752_ = 0;
v_tag_753_ = 0;
v___x_754_ = lean_box(v___x_752_);
struct lean_results_1 _res = {v___x_754_, v_tag_753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4___boxed(lean_object* v___y_772_, lean_object* v_x_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
lean_object* v_res_779_; 
{
struct lean_results_1 _res = l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(v___y_772_, v_x_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v_res_779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_779_, 0, _res.v0);
}
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v_x_773_);
return v_res_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(lean_object* v_k_780_, lean_object* v_b_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_){
_start:
{
lean_object* v___x_787_; 
lean_inc(v___y_785_);
lean_inc_ref(v___y_784_);
lean_inc(v___y_783_);
lean_inc_ref(v___y_782_);
v___x_787_ = lean_apply_6(v_k_780_, v_b_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_787_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_787_);
lean_dec_ref(v___x_787_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_k_788_, lean_object* v_b_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(v_k_788_, v_b_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
return v_res_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(lean_object* v_name_796_, uint8_t v_bi_797_, lean_object* v_type_798_, lean_object* v_k_799_, uint8_t v_kind_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
lean_object* v___f_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v___f_806_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_806_, 0, v_k_799_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_796_, v_bi_797_, v_type_798_, v___f_806_, v_kind_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
uint8_t v_tag_809_; 
v_tag_809_ = 0;
struct lean_results_1 _res = {v___y_807_, v_tag_809_};
return _res;
}
else
{
uint8_t v_tag_810_; 
v_tag_810_ = 1;
struct lean_results_1 _res = {v___y_807_, v_tag_810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_name_811_, lean_object* v_bi_812_, lean_object* v_type_813_, lean_object* v_k_814_, lean_object* v_kind_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
uint8_t v_bi_boxed_821_; uint8_t v_kind_boxed_822_; lean_object* v_res_823_; 
v_bi_boxed_821_ = lean_unbox(v_bi_812_);
v_kind_boxed_822_ = lean_unbox(v_kind_815_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_811_, v_bi_boxed_821_, v_type_813_, v_k_814_, v_kind_boxed_822_, v___y_816_, v___y_817_, v___y_818_, v___y_819_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v___y_819_);
lean_dec_ref(v___y_818_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(lean_object* v_name_824_, lean_object* v_type_825_, lean_object* v_k_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
uint8_t v___x_832_; uint8_t v___x_833_; 
v___x_832_ = 0;
v___x_833_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_824_, v___x_832_, v_type_825_, v_k_826_, v___x_833_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg___boxed(lean_object* v_name_836_, lean_object* v_type_837_, lean_object* v_k_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
lean_object* v_res_844_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v_name_836_, v_type_837_, v_k_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(lean_object* v_as_845_, size_t v_i_846_, size_t v_stop_847_, lean_object* v_b_848_){
_start:
{
uint8_t v___x_849_; 
v___x_849_ = lean_usize_dec_eq(v_i_846_, v_stop_847_);
if (v___x_849_ == 0)
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; size_t v___x_853_; size_t v___x_854_; 
v___x_850_ = lean_array_uget_borrowed(v_as_845_, v_i_846_);
v___x_851_ = l_Lean_Expr_fvarId_x21(v___x_850_);
v___x_852_ = l_Lean_FVarIdSet_insert(v_b_848_, v___x_851_);
v___x_853_ = ((size_t)1ULL);
v___x_854_ = lean_usize_add(v_i_846_, v___x_853_);
v_i_846_ = v___x_854_;
v_b_848_ = v___x_852_;
goto _start;
}
else
{
return v_b_848_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5___boxed(lean_object* v_as_856_, lean_object* v_i_857_, lean_object* v_stop_858_, lean_object* v_b_859_){
_start:
{
size_t v_i_boxed_860_; size_t v_stop_boxed_861_; lean_object* v_res_862_; 
v_i_boxed_860_ = lean_unbox_usize(v_i_857_);
lean_dec(v_i_857_);
v_stop_boxed_861_ = lean_unbox_usize(v_stop_858_);
lean_dec(v_stop_858_);
v_res_862_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(v_as_856_, v_i_boxed_860_, v_stop_boxed_861_, v_b_859_);
lean_dec_ref(v_as_856_);
return v_res_862_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(lean_object* v_00_u03b1_869_, lean_object* v_eqDecl_870_, lean_object* v_mvarId_871_, lean_object* v_subst_872_, lean_object* v___x_873_, lean_object* v_bx_874_, lean_object* v_t_875_, uint8_t v_symm_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v___x_885_; lean_object* v___y_886_; uint8_t v___y_887_; 
v___x_885_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_bx_874_, v___x_885_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_886_ = _res.v0;
v___y_887_ = _res.v1;
}
if (v___y_887_ == 0)
{
if (lean_obj_tag(v___y_886_) == 1)
{
lean_object* v_val_888_; lean_object* v___x_890_; uint8_t v_isShared_891_; uint8_t v_isSharedCheck_1006_; 
v_val_888_ = lean_ctor_get(v___y_886_, 0);
v_isSharedCheck_1006_ = !lean_is_exclusive(v___y_886_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_890_ = v___y_886_;
v_isShared_891_ = v_isSharedCheck_1006_;
goto v_resetjp_889_;
}
else
{
lean_inc(v_val_888_);
lean_dec(v___y_886_);
v___x_890_ = lean_box(0);
v_isShared_891_ = v_isSharedCheck_1006_;
goto v_resetjp_889_;
}
v_resetjp_889_:
{
lean_object* v_fvarId_892_; lean_object* v_bijectionsInsideOut_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_1005_; 
v_fvarId_892_ = lean_ctor_get(v_val_888_, 0);
v_bijectionsInsideOut_893_ = lean_ctor_get(v_val_888_, 1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_val_888_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_895_ = v_val_888_;
v_isShared_896_ = v_isSharedCheck_1005_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_bijectionsInsideOut_893_);
lean_inc(v_fvarId_892_);
lean_dec(v_val_888_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_1005_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___f_897_; lean_object* v___y_898_; uint8_t v___y_899_; 
lean_inc(v_bijectionsInsideOut_893_);
v___f_897_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed), 7, 1);
lean_closure_set(v___f_897_, 0, v_bijectionsInsideOut_893_);
lean_inc(v_fvarId_892_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_892_, v___y_877_, v___y_879_, v___y_880_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
if (v___y_899_ == 0)
{
uint8_t v___x_903_; uint8_t v___x_904_; 
v___x_903_ = 0;
v___x_904_ = l_Lean_LocalDecl_isLet(v___y_898_, v___x_903_);
if (v___x_904_ == 0)
{
uint8_t v___x_905_; 
v___x_905_ = l_Lean_LocalDecl_isImplementationDetail(v___y_898_);
lean_dec(v___y_898_);
if (v___x_905_ == 0)
{
lean_object* v___f_906_; uint8_t v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___f_910_; lean_object* v___x_911_; lean_object* v_prf_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_946_; uint8_t v_fst_947_; lean_object* v_mctx_948_; lean_object* v___y_972_; lean_object* v___y_973_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___y_981_; uint8_t v___y_982_; 
v___f_906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0));
v___x_907_ = 1;
v___x_908_ = lean_box(v___x_903_);
v___x_909_ = lean_box(v___x_907_);
v___f_910_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2___boxed), 9, 3);
lean_closure_set(v___f_910_, 0, v___f_897_);
lean_closure_set(v___f_910_, 1, v___x_908_);
lean_closure_set(v___f_910_, 2, v___x_909_);
lean_inc(v_fvarId_892_);
v___x_911_ = l_Lean_mkFVar(v_fvarId_892_);
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_mk_empty_array_with_capacity(v___x_978_);
lean_inc_ref(v___x_911_);
v___x_980_ = lean_array_push(v___x_979_, v___x_911_);
{
struct lean_results_1 _res = l_Lean_Meta_collectForwardDeps(v___x_980_, v___x_903_, v___x_907_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
if (v___y_982_ == 0)
{
lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___y_986_; lean_object* v___x_998_; uint8_t v___x_999_; 
v___x_983_ = l_Lean_FVarIdSet_insert(v___x_873_, v_fvarId_892_);
v___x_984_ = lean_unsigned_to_nat(0u);
v___x_998_ = lean_array_get_size(v___y_981_);
v___x_999_ = lean_nat_dec_lt(v___x_984_, v___x_998_);
if (v___x_999_ == 0)
{
lean_dec(v___y_981_);
v___y_986_ = v___x_983_;
goto v___jp_985_;
}
else
{
size_t v___x_1000_; size_t v___x_1001_; lean_object* v___x_1002_; 
v___x_1000_ = ((size_t)0ULL);
v___x_1001_ = lean_usize_of_nat(v___x_998_);
v___x_1002_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(v___y_981_, v___x_1000_, v___x_1001_, v___x_983_);
lean_dec(v___y_981_);
v___y_986_ = v___x_1002_;
goto v___jp_985_;
}
v___jp_985_:
{
lean_object* v___f_987_; lean_object* v___x_988_; lean_object* v_mctx_989_; lean_object* v___x_990_; lean_object* v___x_992_; 
lean_inc(v___y_986_);
v___f_987_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3___boxed), 2, 1);
lean_closure_set(v___f_987_, 0, v___y_986_);
v___x_988_ = lean_st_ref_get(v___y_878_);
v_mctx_989_ = lean_ctor_get(v___x_988_, 0);
lean_inc_ref_n(v_mctx_989_, 2);
lean_dec(v___x_988_);
v___x_990_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2);
if (v_isShared_896_ == 0)
{
lean_ctor_set(v___x_895_, 1, v_mctx_989_);
lean_ctor_set(v___x_895_, 0, v___x_990_);
v___x_992_ = v___x_895_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_997_; 
v_reuseFailAlloc_997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_997_, 0, v___x_990_);
lean_ctor_set(v_reuseFailAlloc_997_, 1, v_mctx_989_);
v___x_992_ = v_reuseFailAlloc_997_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
uint8_t v___x_993_; 
v___x_993_ = l_Lean_Expr_hasFVar(v_t_875_);
if (v___x_993_ == 0)
{
uint8_t v___x_994_; 
v___x_994_ = l_Lean_Expr_hasMVar(v_t_875_);
if (v___x_994_ == 0)
{
lean_dec_ref(v___x_992_);
lean_dec_ref(v___f_987_);
v___y_946_ = v___y_986_;
v_fst_947_ = v___x_994_;
v_mctx_948_ = v_mctx_989_;
goto v___jp_945_;
}
else
{
lean_object* v___x_995_; 
lean_dec_ref(v_mctx_989_);
lean_inc_ref(v_t_875_);
v___x_995_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_987_, v___f_906_, v_t_875_, v___x_992_);
v___y_972_ = v___y_986_;
v___y_973_ = v___x_995_;
goto v___jp_971_;
}
}
else
{
lean_object* v___x_996_; 
lean_dec_ref(v_mctx_989_);
lean_inc_ref(v_t_875_);
v___x_996_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_987_, v___f_906_, v_t_875_, v___x_992_);
v___y_972_ = v___y_986_;
v___y_973_ = v___x_996_;
goto v___jp_971_;
}
}
}
}
else
{
uint8_t v_tag_1003_; 
lean_dec_ref(v___x_911_);
lean_dec_ref(v___f_910_);
lean_del_object(v___x_895_);
lean_dec(v_bijectionsInsideOut_893_);
lean_dec(v_fvarId_892_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v_tag_1003_ = 1;
struct lean_results_1 _res = {v___y_981_, v_tag_1003_};
return _res;
}
v___jp_912_:
{
lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
v___x_918_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v___x_918_, v_00_u03b1_869_, v___f_910_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
lean_object* v___y_921_; uint8_t v___y_922_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___y_919_, v_prf_913_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
lean_object* v___y_923_; uint8_t v___y_924_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(v_bijectionsInsideOut_893_, v_t_875_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
lean_object* v___y_925_; uint8_t v___y_926_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_911_, v___y_923_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
lean_object* v___x_927_; lean_object* v___y_928_; uint8_t v___y_929_; 
v___x_927_ = l_Lean_LocalDecl_userName(v_eqDecl_870_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_871_, v___x_927_, v___y_925_, v___y_921_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_928_ = _res.v0;
v___y_929_ = _res.v1;
}
if (v___y_929_ == 0)
{
lean_object* v___x_930_; lean_object* v___y_931_; uint8_t v___y_932_; 
v___x_930_ = l_Lean_LocalDecl_fvarId(v_eqDecl_870_);
lean_dec_ref(v_eqDecl_870_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___y_928_, v___x_930_, v___y_914_, v___y_915_, v___y_916_, v___y_917_);
v___y_931_ = _res.v0;
v___y_932_ = _res.v1;
}
if (v___y_932_ == 0)
{
lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_936_; 
v___x_933_ = lean_unsigned_to_nat(1u);
v___x_934_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_934_, 0, v___y_931_);
lean_ctor_set(v___x_934_, 1, v_subst_872_);
lean_ctor_set(v___x_934_, 2, v___x_933_);
if (v_isShared_891_ == 0)
{
lean_ctor_set(v___x_890_, 0, v___x_934_);
v___x_936_ = v___x_890_;
goto v_reusejp_935_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v___x_934_);
v___x_936_ = v_reuseFailAlloc_938_;
goto v_reusejp_935_;
}
v_reusejp_935_:
{
uint8_t v_tag_937_; 
v_tag_937_ = 0;
struct lean_results_1 _res = {v___x_936_, v_tag_937_};
return _res;
}
}
else
{
uint8_t v_tag_939_; 
lean_del_object(v___x_890_);
lean_dec(v_subst_872_);
v_tag_939_ = 1;
struct lean_results_1 _res = {v___y_931_, v_tag_939_};
return _res;
}
}
else
{
uint8_t v_tag_940_; 
lean_del_object(v___x_890_);
lean_dec(v_subst_872_);
lean_dec_ref(v_eqDecl_870_);
v_tag_940_ = 1;
struct lean_results_1 _res = {v___y_928_, v_tag_940_};
return _res;
}
}
else
{
uint8_t v_tag_941_; 
lean_dec(v___y_921_);
lean_del_object(v___x_890_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
v_tag_941_ = 1;
struct lean_results_1 _res = {v___y_925_, v_tag_941_};
return _res;
}
}
else
{
uint8_t v_tag_942_; 
lean_dec(v___y_921_);
lean_dec_ref(v___x_911_);
lean_del_object(v___x_890_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_923_, v_tag_942_};
return _res;
}
}
else
{
uint8_t v_tag_943_; 
lean_dec_ref(v___x_911_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
v_tag_943_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_943_};
return _res;
}
}
else
{
uint8_t v_tag_944_; 
lean_dec_ref(v_prf_913_);
lean_dec_ref(v___x_911_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_944_};
return _res;
}
}
v___jp_945_:
{
lean_object* v___x_949_; lean_object* v_cache_950_; lean_object* v_zetaDeltaFVarIds_951_; lean_object* v_postponed_952_; lean_object* v_diag_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_969_; 
v___x_949_ = lean_st_ref_take(v___y_878_);
v_cache_950_ = lean_ctor_get(v___x_949_, 1);
v_zetaDeltaFVarIds_951_ = lean_ctor_get(v___x_949_, 2);
v_postponed_952_ = lean_ctor_get(v___x_949_, 3);
v_diag_953_ = lean_ctor_get(v___x_949_, 4);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_949_);
if (v_isSharedCheck_969_ == 0)
{
lean_object* v_unused_970_; 
v_unused_970_ = lean_ctor_get(v___x_949_, 0);
lean_dec(v_unused_970_);
v___x_955_ = v___x_949_;
v_isShared_956_ = v_isSharedCheck_969_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_diag_953_);
lean_inc(v_postponed_952_);
lean_inc(v_zetaDeltaFVarIds_951_);
lean_inc(v_cache_950_);
lean_dec(v___x_949_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_969_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_958_; 
if (v_isShared_956_ == 0)
{
lean_ctor_set(v___x_955_, 0, v_mctx_948_);
v___x_958_ = v___x_955_;
goto v_reusejp_957_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_mctx_948_);
lean_ctor_set(v_reuseFailAlloc_968_, 1, v_cache_950_);
lean_ctor_set(v_reuseFailAlloc_968_, 2, v_zetaDeltaFVarIds_951_);
lean_ctor_set(v_reuseFailAlloc_968_, 3, v_postponed_952_);
lean_ctor_set(v_reuseFailAlloc_968_, 4, v_diag_953_);
v___x_958_ = v_reuseFailAlloc_968_;
goto v_reusejp_957_;
}
v_reusejp_957_:
{
lean_object* v___x_959_; 
v___x_959_ = lean_st_ref_put(v___y_878_, v___x_958_);
if (v_fst_947_ == 0)
{
lean_object* v___y_960_; uint8_t v___y_961_; 
{
struct lean_results_1 _res = l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(v___y_946_, v_bijectionsInsideOut_893_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
uint8_t v___x_962_; 
v___x_962_ = lean_unbox(v___y_960_);
lean_dec(v___y_960_);
if (v___x_962_ == 0)
{
lean_object* v___x_963_; 
lean_inc_ref(v_eqDecl_870_);
v___x_963_ = l_Lean_LocalDecl_toExpr(v_eqDecl_870_);
if (v_symm_876_ == 0)
{
v_prf_913_ = v___x_963_;
v___y_914_ = v___y_877_;
v___y_915_ = v___y_878_;
v___y_916_ = v___y_879_;
v___y_917_ = v___y_880_;
goto v___jp_912_;
}
else
{
lean_object* v___y_964_; uint8_t v___y_965_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v___x_963_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
if (v___y_965_ == 0)
{
v_prf_913_ = v___y_964_;
v___y_914_ = v___y_877_;
v___y_915_ = v___y_878_;
v___y_916_ = v___y_879_;
v___y_917_ = v___y_880_;
goto v___jp_912_;
}
else
{
uint8_t v_tag_966_; 
lean_dec_ref(v___x_911_);
lean_dec_ref(v___f_910_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v_tag_966_ = 1;
struct lean_results_1 _res = {v___y_964_, v_tag_966_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_911_);
lean_dec_ref(v___f_910_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
goto v___jp_882_;
}
}
else
{
uint8_t v_tag_967_; 
lean_dec_ref(v___x_911_);
lean_dec_ref(v___f_910_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v_tag_967_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_967_};
return _res;
}
}
else
{
lean_dec(v___y_946_);
lean_dec_ref(v___x_911_);
lean_dec_ref(v___f_910_);
lean_dec(v_bijectionsInsideOut_893_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
goto v___jp_882_;
}
}
}
}
v___jp_971_:
{
lean_object* v_snd_974_; lean_object* v_fst_975_; lean_object* v_mctx_976_; uint8_t v___x_977_; 
v_snd_974_ = lean_ctor_get(v___y_973_, 1);
lean_inc(v_snd_974_);
v_fst_975_ = lean_ctor_get(v___y_973_, 0);
lean_inc(v_fst_975_);
lean_dec_ref(v___y_973_);
v_mctx_976_ = lean_ctor_get(v_snd_974_, 1);
lean_inc_ref(v_mctx_976_);
lean_dec(v_snd_974_);
v___x_977_ = lean_unbox(v_fst_975_);
lean_dec(v_fst_975_);
v___y_946_ = v___y_972_;
v_fst_947_ = v___x_977_;
v_mctx_948_ = v_mctx_976_;
goto v___jp_945_;
}
}
else
{
lean_dec_ref(v___f_897_);
lean_del_object(v___x_895_);
lean_dec(v_bijectionsInsideOut_893_);
lean_dec(v_fvarId_892_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
goto v___jp_900_;
}
}
else
{
lean_dec(v___y_898_);
lean_dec_ref(v___f_897_);
lean_del_object(v___x_895_);
lean_dec(v_bijectionsInsideOut_893_);
lean_dec(v_fvarId_892_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
goto v___jp_900_;
}
v___jp_900_:
{
lean_object* v___x_901_; uint8_t v_tag_902_; 
v___x_901_ = lean_box(0);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_902_};
return _res;
}
}
else
{
uint8_t v_tag_1004_; 
lean_dec_ref(v___f_897_);
lean_del_object(v___x_895_);
lean_dec(v_bijectionsInsideOut_893_);
lean_dec(v_fvarId_892_);
lean_del_object(v___x_890_);
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_898_, v_tag_1004_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1007_; uint8_t v_tag_1008_; 
lean_dec(v___y_886_);
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v___x_1007_ = lean_box(0);
v_tag_1008_ = 0;
struct lean_results_1 _res = {v___x_1007_, v_tag_1008_};
return _res;
}
}
else
{
uint8_t v_tag_1009_; 
lean_dec_ref(v_t_875_);
lean_dec(v___x_873_);
lean_dec(v_subst_872_);
lean_dec(v_mvarId_871_);
lean_dec_ref(v_eqDecl_870_);
lean_dec_ref(v_00_u03b1_869_);
v_tag_1009_ = 1;
struct lean_results_1 _res = {v___y_886_, v_tag_1009_};
return _res;
}
v___jp_882_:
{
lean_object* v___x_883_; uint8_t v_tag_884_; 
v___x_883_ = lean_box(0);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_883_, v_tag_884_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___boxed(lean_object* v_00_u03b1_1010_, lean_object* v_eqDecl_1011_, lean_object* v_mvarId_1012_, lean_object* v_subst_1013_, lean_object* v___x_1014_, lean_object* v_bx_1015_, lean_object* v_t_1016_, lean_object* v_symm_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
uint8_t v_symm_boxed_1023_; lean_object* v_res_1024_; 
v_symm_boxed_1023_ = lean_unbox(v_symm_1017_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1010_, v_eqDecl_1011_, v_mvarId_1012_, v_subst_1013_, v___x_1014_, v_bx_1015_, v_t_1016_, v_symm_boxed_1023_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v_res_1024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1024_, 0, _res.v0);
}
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1024_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(lean_object* v_mvarId_1025_, lean_object* v_eqDecl_1026_, lean_object* v_subst_1027_, lean_object* v_00_u03b1_1028_, lean_object* v_a_1029_, lean_object* v_b_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_){
_start:
{
lean_object* v___x_1036_; uint8_t v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
v___x_1036_ = lean_box(1);
v___x_1037_ = 0;
lean_inc_ref(v_b_1030_);
lean_inc_ref(v_a_1029_);
lean_inc(v_subst_1027_);
lean_inc(v_mvarId_1025_);
lean_inc_ref(v_eqDecl_1026_);
lean_inc_ref(v_00_u03b1_1028_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1028_, v_eqDecl_1026_, v_mvarId_1025_, v_subst_1027_, v___x_1036_, v_a_1029_, v_b_1030_, v___x_1037_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
if (lean_obj_tag(v___y_1038_) == 1)
{
lean_dec_ref(v_b_1030_);
lean_dec_ref(v_a_1029_);
lean_dec_ref(v_00_u03b1_1028_);
lean_dec(v_subst_1027_);
lean_dec_ref(v_eqDecl_1026_);
lean_dec(v_mvarId_1025_);
struct lean_results_1 _res = {v___y_1038_, v___y_1039_};
return _res;
}
else
{
uint8_t v___x_1040_; 
lean_dec(v___y_1038_);
v___x_1040_ = 1;
return l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1028_, v_eqDecl_1026_, v_mvarId_1025_, v_subst_1027_, v___x_1036_, v_b_1030_, v_a_1029_, v___x_1040_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_);
}
}
else
{
lean_dec_ref(v_b_1030_);
lean_dec_ref(v_a_1029_);
lean_dec_ref(v_00_u03b1_1028_);
lean_dec(v_subst_1027_);
lean_dec_ref(v_eqDecl_1026_);
lean_dec(v_mvarId_1025_);
struct lean_results_1 _res = {v___y_1038_, v___y_1039_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___boxed(lean_object* v_mvarId_1043_, lean_object* v_eqDecl_1044_, lean_object* v_subst_1045_, lean_object* v_00_u03b1_1046_, lean_object* v_a_1047_, lean_object* v_b_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(v_mvarId_1043_, v_eqDecl_1044_, v_subst_1045_, v_00_u03b1_1046_, v_a_1047_, v_b_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v_res_1054_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1054_, 0, _res.v0);
}
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
return v_res_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(lean_object* v_00_u03b1_1055_, lean_object* v_name_1056_, uint8_t v_bi_1057_, lean_object* v_type_1058_, lean_object* v_k_1059_, uint8_t v_kind_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_1056_, v_bi_1057_, v_type_1058_, v_k_1059_, v_kind_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1068_, lean_object* v_name_1069_, lean_object* v_bi_1070_, lean_object* v_type_1071_, lean_object* v_k_1072_, lean_object* v_kind_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
uint8_t v_bi_boxed_1079_; uint8_t v_kind_boxed_1080_; lean_object* v_res_1081_; 
v_bi_boxed_1079_ = lean_unbox(v_bi_1070_);
v_kind_boxed_1080_ = lean_unbox(v_kind_1073_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(v_00_u03b1_1068_, v_name_1069_, v_bi_boxed_1079_, v_type_1071_, v_k_1072_, v_kind_boxed_1080_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(lean_object* v_00_u03b1_1082_, lean_object* v_name_1083_, lean_object* v_type_1084_, lean_object* v_k_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v_name_1083_, v_type_1084_, v_k_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___boxed(lean_object* v_00_u03b1_1093_, lean_object* v_name_1094_, lean_object* v_type_1095_, lean_object* v_k_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_res_1102_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(v_00_u03b1_1093_, v_name_1094_, v_type_1095_, v_k_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
return v_res_1102_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(lean_object* v_00_u03b2_1103_, lean_object* v_k_1104_, lean_object* v_t_1105_){
_start:
{
uint8_t v___x_1106_; 
v___x_1106_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v_k_1104_, v_t_1105_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___boxed(lean_object* v_00_u03b2_1107_, lean_object* v_k_1108_, lean_object* v_t_1109_){
_start:
{
uint8_t v_res_1110_; lean_object* v_r_1111_; 
v_res_1110_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(v_00_u03b2_1107_, v_k_1108_, v_t_1109_);
lean_dec(v_t_1109_);
lean_dec(v_k_1108_);
v_r_1111_ = lean_box(v_res_1110_);
return v_r_1111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(lean_object* v___y_1112_, lean_object* v_as_1113_, size_t v_i_1114_, size_t v_stop_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_1112_, v_as_1113_, v_i_1114_, v_stop_1115_, v___y_1117_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___boxed(lean_object* v___y_1123_, lean_object* v_as_1124_, lean_object* v_i_1125_, lean_object* v_stop_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_){
_start:
{
size_t v_i_boxed_1132_; size_t v_stop_boxed_1133_; lean_object* v_res_1134_; 
v_i_boxed_1132_ = lean_unbox_usize(v_i_1125_);
lean_dec(v_i_1125_);
v_stop_boxed_1133_ = lean_unbox_usize(v_stop_1126_);
lean_dec(v_stop_1126_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(v___y_1123_, v_as_1124_, v_i_boxed_1132_, v_stop_boxed_1133_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
v_res_1134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1134_, 0, _res.v0);
}
lean_dec(v___y_1130_);
lean_dec_ref(v___y_1129_);
lean_dec(v___y_1128_);
lean_dec_ref(v___y_1127_);
lean_dec_ref(v_as_1124_);
return v_res_1134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(lean_object* v_x_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v___y_1141_; uint8_t v___y_1142_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1137_, v___y_1139_);
v___y_1141_ = _res.v0;
v___y_1142_ = _res.v1;
}
if (v___y_1142_ == 0)
{
lean_object* v___x_1143_; 
lean_inc(v___y_1139_);
lean_inc_ref(v___y_1138_);
lean_inc(v___y_1137_);
lean_inc_ref(v___y_1136_);
v___x_1143_ = lean_apply_5(v_x_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, lean_box(0));
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1152_; 
lean_dec(v___y_1141_);
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1152_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1146_ = v___x_1143_;
v_isShared_1147_ = v_isSharedCheck_1152_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1143_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1152_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
lean_ctor_set_tag(v___x_1146_, 1);
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
uint8_t v_tag_1150_; 
v_tag_1150_ = 0;
struct lean_results_1 _res = {v___x_1149_, v_tag_1150_};
return _res;
}
}
}
else
{
lean_object* v_a_1153_; uint8_t v___x_1154_; 
v_a_1153_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1153_);
lean_dec_ref_known(v___x_1143_, 1);
v___x_1154_ = l_Lean_Exception_isInterrupt(v_a_1153_);
if (v___x_1154_ == 0)
{
uint8_t v___x_1155_; 
lean_inc(v_a_1153_);
v___x_1155_ = l_Lean_Exception_isRuntime(v_a_1153_);
if (v___x_1155_ == 0)
{
lean_object* v___y_1156_; uint8_t v___y_1157_; 
lean_dec(v_a_1153_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1141_, v___y_1137_, v___y_1139_);
v___y_1156_ = _res.v0;
v___y_1157_ = _res.v1;
}
if (v___y_1157_ == 0)
{
lean_object* v___x_1158_; uint8_t v_tag_1159_; 
lean_dec(v___y_1156_);
v___x_1158_ = lean_box(0);
v_tag_1159_ = 0;
struct lean_results_1 _res = {v___x_1158_, v_tag_1159_};
return _res;
}
else
{
uint8_t v_tag_1160_; 
v_tag_1160_ = 1;
struct lean_results_1 _res = {v___y_1156_, v_tag_1160_};
return _res;
}
}
else
{
uint8_t v_tag_1161_; 
lean_dec(v___y_1141_);
v_tag_1161_ = 1;
struct lean_results_1 _res = {v_a_1153_, v_tag_1161_};
return _res;
}
}
else
{
uint8_t v_tag_1162_; 
lean_dec(v___y_1141_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v_a_1153_, v_tag_1162_};
return _res;
}
}
}
else
{
uint8_t v_tag_1163_; 
lean_dec_ref(v_x_1135_);
v_tag_1163_ = 1;
struct lean_results_1 _res = {v___y_1141_, v_tag_1163_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg___boxed(lean_object* v_x_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(lean_object* v_00_u03b1_1171_, lean_object* v_x_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
return l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___boxed(lean_object* v_00_u03b1_1180_, lean_object* v_x_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_){
_start:
{
lean_object* v_res_1187_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(v_00_u03b1_1180_, v_x_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_);
v_res_1187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1187_, 0, _res.v0);
}
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
return v_res_1187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(lean_object* v_msgData_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v___x_1194_; lean_object* v_env_1195_; uint8_t v___x_1196_; lean_object* v_env_1197_; lean_object* v___x_1198_; lean_object* v_toCold_1199_; lean_object* v_mctx_1200_; lean_object* v_lctx_1201_; lean_object* v_options_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v_tag_1205_; 
v___x_1194_ = lean_st_ref_get(v___y_1192_);
v_env_1195_ = lean_ctor_get(v___x_1194_, 0);
lean_inc_ref(v_env_1195_);
lean_dec(v___x_1194_);
v___x_1196_ = 0;
v_env_1197_ = l_Lean_Environment_setRecordingDeps(v_env_1195_, v___x_1196_);
v___x_1198_ = lean_st_ref_get(v___y_1190_);
v_toCold_1199_ = lean_ctor_get(v___y_1191_, 0);
v_mctx_1200_ = lean_ctor_get(v___x_1198_, 0);
lean_inc_ref(v_mctx_1200_);
lean_dec(v___x_1198_);
v_lctx_1201_ = lean_ctor_get(v___y_1189_, 2);
v_options_1202_ = lean_ctor_get(v_toCold_1199_, 2);
lean_inc_ref(v_options_1202_);
lean_inc_ref(v_lctx_1201_);
v___x_1203_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1203_, 0, v_env_1197_);
lean_ctor_set(v___x_1203_, 1, v_mctx_1200_);
lean_ctor_set(v___x_1203_, 2, v_lctx_1201_);
lean_ctor_set(v___x_1203_, 3, v_options_1202_);
v___x_1204_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1203_);
lean_ctor_set(v___x_1204_, 1, v_msgData_1188_);
v_tag_1205_ = 0;
struct lean_results_1 _res = {v___x_1204_, v_tag_1205_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1___boxed(lean_object* v_msgData_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v_res_1212_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msgData_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_);
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
return v_res_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(lean_object* v_msg_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_ref_1219_; lean_object* v___y_1220_; uint8_t v___y_1221_; lean_object* v___x_1222_; uint8_t v_tag_1223_; 
v_ref_1219_ = lean_ctor_get(v___y_1216_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msg_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
v___y_1220_ = _res.v0;
v___y_1221_ = _res.v1;
}
lean_inc(v_ref_1219_);
v___x_1222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1222_, 0, v_ref_1219_);
lean_ctor_set(v___x_1222_, 1, v___y_1220_);
v_tag_1223_ = 1;
struct lean_results_1 _res = {v___x_1222_, v_tag_1223_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg___boxed(lean_object* v_msg_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v_res_1230_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v_res_1230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1230_, 0, _res.v0);
}
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1230_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0));
v___x_1233_ = l_Lean_stringToMessageData(v___x_1232_);
return v___x_1233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(lean_object* v_mvarId_1234_, lean_object* v_eqFVarId_1235_, lean_object* v_subst_1236_, lean_object* v_acyclic_1237_, lean_object* v_eqDecl_1238_, lean_object* v_a_1239_, lean_object* v_b_1240_, uint8_t v_symm_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_){
_start:
{
uint8_t v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___y_1252_; uint8_t v___y_1253_; 
v___x_1247_ = 1;
v___x_1248_ = lean_box(v_symm_1241_);
v___x_1249_ = lean_box(v___x_1247_);
v___x_1250_ = lean_box(v___x_1247_);
lean_inc(v_subst_1236_);
lean_inc(v_eqFVarId_1235_);
lean_inc(v_mvarId_1234_);
v___x_1251_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___boxed), 11, 6);
lean_closure_set(v___x_1251_, 0, v_mvarId_1234_);
lean_closure_set(v___x_1251_, 1, v_eqFVarId_1235_);
lean_closure_set(v___x_1251_, 2, v___x_1248_);
lean_closure_set(v___x_1251_, 3, v_subst_1236_);
lean_closure_set(v___x_1251_, 4, v___x_1249_);
lean_closure_set(v___x_1251_, 5, v___x_1250_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v___x_1251_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
if (lean_obj_tag(v___y_1252_) == 1)
{
lean_object* v_val_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1266_; 
lean_dec_ref(v_b_1240_);
lean_dec_ref(v_a_1239_);
lean_dec_ref(v_acyclic_1237_);
lean_dec(v_subst_1236_);
lean_dec(v_eqFVarId_1235_);
lean_dec(v_mvarId_1234_);
v_val_1254_ = lean_ctor_get(v___y_1252_, 0);
v_isSharedCheck_1266_ = !lean_is_exclusive(v___y_1252_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1256_ = v___y_1252_;
v_isShared_1257_ = v_isSharedCheck_1266_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_val_1254_);
lean_dec(v___y_1252_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1266_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v_fst_1258_; lean_object* v_snd_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1263_; 
v_fst_1258_ = lean_ctor_get(v_val_1254_, 0);
lean_inc(v_fst_1258_);
v_snd_1259_ = lean_ctor_get(v_val_1254_, 1);
lean_inc(v_snd_1259_);
lean_dec(v_val_1254_);
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1261_, 0, v_snd_1259_);
lean_ctor_set(v___x_1261_, 1, v_fst_1258_);
lean_ctor_set(v___x_1261_, 2, v___x_1260_);
if (v_isShared_1257_ == 0)
{
lean_ctor_set(v___x_1256_, 0, v___x_1261_);
v___x_1263_ = v___x_1256_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
uint8_t v_tag_1264_; 
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
}
else
{
lean_object* v___y_1267_; uint8_t v___y_1268_; 
lean_dec(v___y_1252_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1239_, v_b_1240_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_);
v___y_1267_ = _res.v0;
v___y_1268_ = _res.v1;
}
if (v___y_1268_ == 0)
{
uint8_t v___x_1269_; 
v___x_1269_ = lean_unbox(v___y_1267_);
lean_dec(v___y_1267_);
if (v___x_1269_ == 0)
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
lean_dec(v_subst_1236_);
v___x_1270_ = l_Lean_mkFVar(v_eqFVarId_1235_);
lean_inc(v_a_1245_);
lean_inc_ref(v_a_1244_);
lean_inc(v_a_1243_);
lean_inc_ref(v_a_1242_);
v___x_1271_ = lean_apply_7(v_acyclic_1237_, v_mvarId_1234_, v___x_1270_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, lean_box(0));
if (lean_ptr_tag(v___x_1271_) == 0)
{
lean_object* v_a_1272_; uint8_t v___x_1273_; 
v_a_1272_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_a_1272_);
lean_dec_ref_known(v___x_1271_, 1);
v___x_1273_ = lean_unbox(v_a_1272_);
lean_dec(v_a_1272_);
if (v___x_1273_ == 0)
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1274_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1275_ = l_Lean_LocalDecl_type(v_eqDecl_1238_);
v___x_1276_ = l_Lean_indentExpr(v___x_1275_);
v___x_1277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1274_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1277_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_);
}
else
{
lean_object* v___x_1280_; uint8_t v_tag_1281_; 
v___x_1280_ = lean_box(0);
v_tag_1281_ = 0;
struct lean_results_1 _res = {v___x_1280_, v_tag_1281_};
return _res;
}
}
else
{
lean_object* v_a_1282_; uint8_t v_tag_1283_; 
v_a_1282_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_a_1282_);
lean_dec_ref_known(v___x_1271_, 1);
v_tag_1283_ = 1;
struct lean_results_1 _res = {v_a_1282_, v_tag_1283_};
return _res;
}
}
else
{
lean_object* v___y_1284_; uint8_t v___y_1285_; 
lean_dec_ref(v_acyclic_1237_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_mvarId_1234_, v_eqFVarId_1235_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
if (v___y_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v_tag_1289_; 
v___x_1286_ = lean_unsigned_to_nat(0u);
v___x_1287_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1287_, 0, v___y_1284_);
lean_ctor_set(v___x_1287_, 1, v_subst_1236_);
lean_ctor_set(v___x_1287_, 2, v___x_1286_);
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v___x_1287_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1289_};
return _res;
}
else
{
uint8_t v_tag_1290_; 
lean_dec(v_subst_1236_);
v_tag_1290_ = 1;
struct lean_results_1 _res = {v___y_1284_, v_tag_1290_};
return _res;
}
}
}
else
{
uint8_t v_tag_1291_; 
lean_dec_ref(v_acyclic_1237_);
lean_dec(v_subst_1236_);
lean_dec(v_eqFVarId_1235_);
lean_dec(v_mvarId_1234_);
v_tag_1291_ = 1;
struct lean_results_1 _res = {v___y_1267_, v_tag_1291_};
return _res;
}
}
}
else
{
uint8_t v_tag_1292_; 
lean_dec_ref(v_b_1240_);
lean_dec_ref(v_a_1239_);
lean_dec_ref(v_acyclic_1237_);
lean_dec(v_subst_1236_);
lean_dec(v_eqFVarId_1235_);
lean_dec(v_mvarId_1234_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1252_, v_tag_1292_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___boxed(lean_object* v_mvarId_1293_, lean_object* v_eqFVarId_1294_, lean_object* v_subst_1295_, lean_object* v_acyclic_1296_, lean_object* v_eqDecl_1297_, lean_object* v_a_1298_, lean_object* v_b_1299_, lean_object* v_symm_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
uint8_t v_symm_boxed_1306_; lean_object* v_res_1307_; 
v_symm_boxed_1306_ = lean_unbox(v_symm_1300_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_1293_, v_eqFVarId_1294_, v_subst_1295_, v_acyclic_1296_, v_eqDecl_1297_, v_a_1298_, v_b_1299_, v_symm_boxed_1306_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_);
v_res_1307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1307_, 0, _res.v0);
}
lean_dec(v_a_1304_);
lean_dec_ref(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec_ref(v_eqDecl_1297_);
return v_res_1307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(lean_object* v_00_u03b1_1308_, lean_object* v_msg_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___boxed(lean_object* v_00_u03b1_1317_, lean_object* v_msg_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(v_00_u03b1_1317_, v_msg_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec(v___y_1320_);
lean_dec_ref(v___y_1319_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_1325_, lean_object* v_x_1326_, lean_object* v_x_1327_, lean_object* v_x_1328_){
_start:
{
lean_object* v_ks_1329_; lean_object* v_vs_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1354_; 
v_ks_1329_ = lean_ctor_get(v_x_1325_, 0);
v_vs_1330_ = lean_ctor_get(v_x_1325_, 1);
v_isSharedCheck_1354_ = !lean_is_exclusive(v_x_1325_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1332_ = v_x_1325_;
v_isShared_1333_ = v_isSharedCheck_1354_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_vs_1330_);
lean_inc(v_ks_1329_);
lean_dec(v_x_1325_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1354_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1334_ = lean_array_get_size(v_ks_1329_);
v___x_1335_ = lean_nat_dec_lt(v_x_1326_, v___x_1334_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1339_; 
lean_dec(v_x_1326_);
v___x_1336_ = lean_array_push(v_ks_1329_, v_x_1327_);
v___x_1337_ = lean_array_push(v_vs_1330_, v_x_1328_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 1, v___x_1337_);
lean_ctor_set(v___x_1332_, 0, v___x_1336_);
v___x_1339_ = v___x_1332_;
goto v_reusejp_1338_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1336_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v___x_1337_);
v___x_1339_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1338_;
}
v_reusejp_1338_:
{
return v___x_1339_;
}
}
else
{
lean_object* v_k_x27_1341_; uint8_t v___x_1342_; 
v_k_x27_1341_ = lean_array_fget_borrowed(v_ks_1329_, v_x_1326_);
v___x_1342_ = l_Lean_instBEqMVarId_beq(v_x_1327_, v_k_x27_1341_);
if (v___x_1342_ == 0)
{
lean_object* v___x_1344_; 
if (v_isShared_1333_ == 0)
{
v___x_1344_ = v___x_1332_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1348_; 
v_reuseFailAlloc_1348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1348_, 0, v_ks_1329_);
lean_ctor_set(v_reuseFailAlloc_1348_, 1, v_vs_1330_);
v___x_1344_ = v_reuseFailAlloc_1348_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1345_ = lean_unsigned_to_nat(1u);
v___x_1346_ = lean_nat_add(v_x_1326_, v___x_1345_);
lean_dec(v_x_1326_);
v_x_1325_ = v___x_1344_;
v_x_1326_ = v___x_1346_;
goto _start;
}
}
else
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1352_; 
v___x_1349_ = lean_array_fset(v_ks_1329_, v_x_1326_, v_x_1327_);
v___x_1350_ = lean_array_fset(v_vs_1330_, v_x_1326_, v_x_1328_);
lean_dec(v_x_1326_);
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 1, v___x_1350_);
lean_ctor_set(v___x_1332_, 0, v___x_1349_);
v___x_1352_ = v___x_1332_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v___x_1349_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v___x_1350_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_n_1355_, lean_object* v_k_1356_, lean_object* v_v_1357_){
_start:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = lean_unsigned_to_nat(0u);
v___x_1359_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_n_1355_, v___x_1358_, v_k_1356_, v_v_1357_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1360_; 
v___x_1360_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1361_, size_t v_x_1362_, size_t v_x_1363_, lean_object* v_x_1364_, lean_object* v_x_1365_){
_start:
{
if (lean_ptr_tag(v_x_1361_) == 0)
{
lean_object* v_es_1366_; size_t v___x_1367_; size_t v___x_1368_; lean_object* v_j_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v_es_1366_ = lean_ctor_get(v_x_1361_, 0);
v___x_1367_ = ((size_t)31ULL);
v___x_1368_ = lean_usize_land(v_x_1362_, v___x_1367_);
v_j_1369_ = lean_usize_to_nat(v___x_1368_);
v___x_1370_ = lean_array_get_size(v_es_1366_);
v___x_1371_ = lean_nat_dec_lt(v_j_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_dec(v_j_1369_);
lean_dec(v_x_1365_);
lean_dec(v_x_1364_);
return v_x_1361_;
}
else
{
lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1411_; 
lean_inc_ref(v_es_1366_);
v_isSharedCheck_1411_ = !lean_is_exclusive(v_x_1361_);
if (v_isSharedCheck_1411_ == 0)
{
lean_object* v_unused_1412_; 
v_unused_1412_ = lean_ctor_get(v_x_1361_, 0);
lean_dec(v_unused_1412_);
v___x_1373_ = v_x_1361_;
v_isShared_1374_ = v_isSharedCheck_1411_;
goto v_resetjp_1372_;
}
else
{
lean_dec(v_x_1361_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1411_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v_xs_1375_; lean_object* v_v_1376_; lean_object* v___x_1377_; lean_object* v_xs_x27_1378_; lean_object* v___y_1380_; 
v_xs_1375_ = lean_ensure_exclusive_array(v_es_1366_);
v_v_1376_ = lean_array_fget_borrowed(v_xs_1375_, v_j_1369_);
v___x_1377_ = lean_box(0);
v_xs_x27_1378_ = lean_array_fset_exclusive_no_dec(v_xs_1375_, v_j_1369_, v___x_1377_);
switch(lean_obj_tag(v_v_1376_))
{
case 0:
{
lean_object* v_key_1385_; lean_object* v_val_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1396_; 
v_key_1385_ = lean_ctor_get(v_v_1376_, 0);
v_val_1386_ = lean_ctor_get(v_v_1376_, 1);
v_isSharedCheck_1396_ = !lean_is_exclusive(v_v_1376_);
if (v_isSharedCheck_1396_ == 0)
{
v___x_1388_ = v_v_1376_;
v_isShared_1389_ = v_isSharedCheck_1396_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_val_1386_);
lean_inc(v_key_1385_);
lean_dec(v_v_1376_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1396_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
uint8_t v___x_1390_; 
v___x_1390_ = l_Lean_instBEqMVarId_beq(v_x_1364_, v_key_1385_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; lean_object* v___x_1392_; 
lean_del_object(v___x_1388_);
v___x_1391_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1385_, v_val_1386_, v_x_1364_, v_x_1365_);
v___x_1392_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1392_, 0, v___x_1391_);
v___y_1380_ = v___x_1392_;
goto v___jp_1379_;
}
else
{
lean_object* v___x_1394_; 
lean_dec(v_val_1386_);
lean_dec(v_key_1385_);
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 1, v_x_1365_);
lean_ctor_set(v___x_1388_, 0, v_x_1364_);
v___x_1394_ = v___x_1388_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_x_1364_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v_x_1365_);
v___x_1394_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
v___y_1380_ = v___x_1394_;
goto v___jp_1379_;
}
}
}
}
case 1:
{
lean_object* v_node_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1409_; 
v_node_1397_ = lean_ctor_get(v_v_1376_, 0);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_v_1376_);
if (v_isSharedCheck_1409_ == 0)
{
v___x_1399_ = v_v_1376_;
v_isShared_1400_ = v_isSharedCheck_1409_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_node_1397_);
lean_dec(v_v_1376_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1409_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
size_t v___x_1401_; size_t v___x_1402_; size_t v___x_1403_; size_t v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1407_; 
v___x_1401_ = ((size_t)5ULL);
v___x_1402_ = lean_usize_shift_right(v_x_1362_, v___x_1401_);
v___x_1403_ = ((size_t)1ULL);
v___x_1404_ = lean_usize_add(v_x_1363_, v___x_1403_);
v___x_1405_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_node_1397_, v___x_1402_, v___x_1404_, v_x_1364_, v_x_1365_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v___x_1405_);
v___x_1407_ = v___x_1399_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v___x_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
v___y_1380_ = v___x_1407_;
goto v___jp_1379_;
}
}
}
case 2:
{
lean_object* v___x_1410_; 
v___x_1410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1410_, 0, v_x_1364_);
lean_ctor_set(v___x_1410_, 1, v_x_1365_);
v___y_1380_ = v___x_1410_;
goto v___jp_1379_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1379_:
{
lean_object* v___x_1381_; lean_object* v___x_1383_; 
v___x_1381_ = lean_array_fset(v_xs_x27_1378_, v_j_1369_, v___y_1380_);
lean_dec(v_j_1369_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 0, v___x_1381_);
v___x_1383_ = v___x_1373_;
goto v_reusejp_1382_;
}
else
{
lean_object* v_reuseFailAlloc_1384_; 
v_reuseFailAlloc_1384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1384_, 0, v___x_1381_);
v___x_1383_ = v_reuseFailAlloc_1384_;
goto v_reusejp_1382_;
}
v_reusejp_1382_:
{
return v___x_1383_;
}
}
}
}
}
else
{
lean_object* v_ks_1413_; lean_object* v_vs_1414_; lean_object* v___x_1416_; uint8_t v_isShared_1417_; uint8_t v_isSharedCheck_1432_; 
v_ks_1413_ = lean_ctor_get(v_x_1361_, 0);
v_vs_1414_ = lean_ctor_get(v_x_1361_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v_x_1361_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1416_ = v_x_1361_;
v_isShared_1417_ = v_isSharedCheck_1432_;
goto v_resetjp_1415_;
}
else
{
lean_inc(v_vs_1414_);
lean_inc(v_ks_1413_);
lean_dec(v_x_1361_);
v___x_1416_ = lean_box(0);
v_isShared_1417_ = v_isSharedCheck_1432_;
goto v_resetjp_1415_;
}
v_resetjp_1415_:
{
lean_object* v___x_1419_; 
if (v_isShared_1417_ == 0)
{
v___x_1419_ = v___x_1416_;
goto v_reusejp_1418_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_ks_1413_);
lean_ctor_set(v_reuseFailAlloc_1431_, 1, v_vs_1414_);
v___x_1419_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1418_;
}
v_reusejp_1418_:
{
lean_object* v_newNode_1420_; size_t v___x_1421_; uint8_t v___x_1422_; 
v_newNode_1420_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v___x_1419_, v_x_1364_, v_x_1365_);
v___x_1421_ = ((size_t)7ULL);
v___x_1422_ = lean_usize_dec_le(v___x_1421_, v_x_1363_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1423_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1420_);
v___x_1424_ = lean_unsigned_to_nat(4u);
v___x_1425_ = lean_nat_dec_lt(v___x_1423_, v___x_1424_);
lean_dec(v___x_1423_);
if (v___x_1425_ == 0)
{
lean_object* v_ks_1426_; lean_object* v_vs_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v_ks_1426_ = lean_ctor_get(v_newNode_1420_, 0);
lean_inc_ref(v_ks_1426_);
v_vs_1427_ = lean_ctor_get(v_newNode_1420_, 1);
lean_inc_ref(v_vs_1427_);
lean_dec_ref(v_newNode_1420_);
v___x_1428_ = lean_unsigned_to_nat(0u);
v___x_1429_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_1430_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_x_1363_, v_ks_1426_, v_vs_1427_, v___x_1428_, v___x_1429_);
lean_dec_ref(v_vs_1427_);
lean_dec_ref(v_ks_1426_);
return v___x_1430_;
}
else
{
return v_newNode_1420_;
}
}
else
{
return v_newNode_1420_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(size_t v_depth_1433_, lean_object* v_keys_1434_, lean_object* v_vals_1435_, lean_object* v_i_1436_, lean_object* v_entries_1437_){
_start:
{
lean_object* v___x_1438_; uint8_t v___x_1439_; 
v___x_1438_ = lean_array_get_size(v_keys_1434_);
v___x_1439_ = lean_nat_dec_lt(v_i_1436_, v___x_1438_);
if (v___x_1439_ == 0)
{
lean_dec(v_i_1436_);
return v_entries_1437_;
}
else
{
lean_object* v_k_1440_; lean_object* v_v_1441_; uint64_t v___x_1442_; size_t v_h_1443_; size_t v___x_1444_; lean_object* v___x_1445_; size_t v___x_1446_; size_t v___x_1447_; size_t v___x_1448_; size_t v_h_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v_k_1440_ = lean_array_fget_borrowed(v_keys_1434_, v_i_1436_);
v_v_1441_ = lean_array_fget_borrowed(v_vals_1435_, v_i_1436_);
v___x_1442_ = l_Lean_instHashableMVarId_hash(v_k_1440_);
v_h_1443_ = lean_uint64_to_usize(v___x_1442_);
v___x_1444_ = ((size_t)5ULL);
v___x_1445_ = lean_unsigned_to_nat(1u);
v___x_1446_ = ((size_t)1ULL);
v___x_1447_ = lean_usize_sub(v_depth_1433_, v___x_1446_);
v___x_1448_ = lean_usize_mul(v___x_1444_, v___x_1447_);
v_h_1449_ = lean_usize_shift_right(v_h_1443_, v___x_1448_);
v___x_1450_ = lean_nat_add(v_i_1436_, v___x_1445_);
lean_dec(v_i_1436_);
lean_inc(v_v_1441_);
lean_inc(v_k_1440_);
v___x_1451_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_entries_1437_, v_h_1449_, v_depth_1433_, v_k_1440_, v_v_1441_);
v_i_1436_ = v___x_1450_;
v_entries_1437_ = v___x_1451_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_depth_1453_, lean_object* v_keys_1454_, lean_object* v_vals_1455_, lean_object* v_i_1456_, lean_object* v_entries_1457_){
_start:
{
size_t v_depth_boxed_1458_; lean_object* v_res_1459_; 
v_depth_boxed_1458_ = lean_unbox_usize(v_depth_1453_);
lean_dec(v_depth_1453_);
v_res_1459_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_boxed_1458_, v_keys_1454_, v_vals_1455_, v_i_1456_, v_entries_1457_);
lean_dec_ref(v_vals_1455_);
lean_dec_ref(v_keys_1454_);
return v_res_1459_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1460_, lean_object* v_x_1461_, lean_object* v_x_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_){
_start:
{
size_t v_x_5596__boxed_1465_; size_t v_x_5597__boxed_1466_; lean_object* v_res_1467_; 
v_x_5596__boxed_1465_ = lean_unbox_usize(v_x_1461_);
lean_dec(v_x_1461_);
v_x_5597__boxed_1466_ = lean_unbox_usize(v_x_1462_);
lean_dec(v_x_1462_);
v_res_1467_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1460_, v_x_5596__boxed_1465_, v_x_5597__boxed_1466_, v_x_1463_, v_x_1464_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(lean_object* v_x_1468_, lean_object* v_x_1469_, lean_object* v_x_1470_){
_start:
{
uint64_t v___x_1471_; size_t v___x_1472_; size_t v___x_1473_; lean_object* v___x_1474_; 
v___x_1471_ = l_Lean_instHashableMVarId_hash(v_x_1469_);
v___x_1472_ = lean_uint64_to_usize(v___x_1471_);
v___x_1473_ = ((size_t)1ULL);
v___x_1474_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1468_, v___x_1472_, v___x_1473_, v_x_1469_, v_x_1470_);
return v___x_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object* v_mvarId_1475_, lean_object* v_val_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v___x_1479_; lean_object* v_mctx_1480_; lean_object* v_cache_1481_; lean_object* v_zetaDeltaFVarIds_1482_; lean_object* v_postponed_1483_; lean_object* v_diag_1484_; lean_object* v___x_1486_; uint8_t v_isShared_1487_; uint8_t v_isSharedCheck_1513_; 
v___x_1479_ = lean_st_ref_take(v___y_1477_);
v_mctx_1480_ = lean_ctor_get(v___x_1479_, 0);
v_cache_1481_ = lean_ctor_get(v___x_1479_, 1);
v_zetaDeltaFVarIds_1482_ = lean_ctor_get(v___x_1479_, 2);
v_postponed_1483_ = lean_ctor_get(v___x_1479_, 3);
v_diag_1484_ = lean_ctor_get(v___x_1479_, 4);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1479_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1486_ = v___x_1479_;
v_isShared_1487_ = v_isSharedCheck_1513_;
goto v_resetjp_1485_;
}
else
{
lean_inc(v_diag_1484_);
lean_inc(v_postponed_1483_);
lean_inc(v_zetaDeltaFVarIds_1482_);
lean_inc(v_cache_1481_);
lean_inc(v_mctx_1480_);
lean_dec(v___x_1479_);
v___x_1486_ = lean_box(0);
v_isShared_1487_ = v_isSharedCheck_1513_;
goto v_resetjp_1485_;
}
v_resetjp_1485_:
{
lean_object* v_depth_1488_; lean_object* v_levelAssignDepth_1489_; lean_object* v_lmvarCounter_1490_; lean_object* v_mvarCounter_1491_; lean_object* v_lDecls_1492_; lean_object* v_decls_1493_; lean_object* v_userNames_1494_; lean_object* v_lAssignment_1495_; lean_object* v_eAssignment_1496_; lean_object* v_dAssignment_1497_; lean_object* v_instanceTypedMVars_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1512_; 
v_depth_1488_ = lean_ctor_get(v_mctx_1480_, 0);
v_levelAssignDepth_1489_ = lean_ctor_get(v_mctx_1480_, 1);
v_lmvarCounter_1490_ = lean_ctor_get(v_mctx_1480_, 2);
v_mvarCounter_1491_ = lean_ctor_get(v_mctx_1480_, 3);
v_lDecls_1492_ = lean_ctor_get(v_mctx_1480_, 4);
v_decls_1493_ = lean_ctor_get(v_mctx_1480_, 5);
v_userNames_1494_ = lean_ctor_get(v_mctx_1480_, 6);
v_lAssignment_1495_ = lean_ctor_get(v_mctx_1480_, 7);
v_eAssignment_1496_ = lean_ctor_get(v_mctx_1480_, 8);
v_dAssignment_1497_ = lean_ctor_get(v_mctx_1480_, 9);
v_instanceTypedMVars_1498_ = lean_ctor_get(v_mctx_1480_, 10);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_mctx_1480_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1500_ = v_mctx_1480_;
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_instanceTypedMVars_1498_);
lean_inc(v_dAssignment_1497_);
lean_inc(v_eAssignment_1496_);
lean_inc(v_lAssignment_1495_);
lean_inc(v_userNames_1494_);
lean_inc(v_decls_1493_);
lean_inc(v_lDecls_1492_);
lean_inc(v_mvarCounter_1491_);
lean_inc(v_lmvarCounter_1490_);
lean_inc(v_levelAssignDepth_1489_);
lean_inc(v_depth_1488_);
lean_dec(v_mctx_1480_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1512_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1505_; 
v___x_1502_ = lean_box(0);
v___x_1503_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_eAssignment_1496_, v_mvarId_1475_, v_val_1476_);
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 8, v___x_1503_);
v___x_1505_ = v___x_1500_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_depth_1488_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_levelAssignDepth_1489_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_lmvarCounter_1490_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_mvarCounter_1491_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_lDecls_1492_);
lean_ctor_set(v_reuseFailAlloc_1511_, 5, v_decls_1493_);
lean_ctor_set(v_reuseFailAlloc_1511_, 6, v_userNames_1494_);
lean_ctor_set(v_reuseFailAlloc_1511_, 7, v_lAssignment_1495_);
lean_ctor_set(v_reuseFailAlloc_1511_, 8, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1511_, 9, v_dAssignment_1497_);
lean_ctor_set(v_reuseFailAlloc_1511_, 10, v_instanceTypedMVars_1498_);
v___x_1505_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1507_; 
if (v_isShared_1487_ == 0)
{
lean_ctor_set(v___x_1486_, 0, v___x_1505_);
v___x_1507_ = v___x_1486_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v___x_1505_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_cache_1481_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_zetaDeltaFVarIds_1482_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_postponed_1483_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v_diag_1484_);
v___x_1507_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
lean_object* v___x_1508_; uint8_t v_tag_1509_; 
v___x_1508_ = lean_st_ref_put(v___y_1477_, v___x_1507_);
v_tag_1509_ = 0;
struct lean_results_1 _res = {v___x_1502_, v_tag_1509_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object* v_mvarId_1514_, lean_object* v_val_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_){
_start:
{
lean_object* v_res_1518_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1514_, v_val_1515_, v___y_1516_);
v_res_1518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1518_, 0, _res.v0);
}
lean_dec(v___y_1516_);
return v_res_1518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object* v_ref_1519_, lean_object* v_msg_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_toCold_1526_; lean_object* v_currRecDepth_1527_; lean_object* v_ref_1528_; uint16_t v_optionFlags_1529_; uint8_t v_suppressElabErrors_1530_; uint8_t v_checkDeprecated_1531_; uint8_t v_isRecordingDeps_1532_; lean_object* v_ref_1533_; lean_object* v___x_1534_; lean_object* v___y_1535_; uint8_t v___y_1536_; 
v_toCold_1526_ = lean_ctor_get(v___y_1523_, 0);
v_currRecDepth_1527_ = lean_ctor_get(v___y_1523_, 1);
v_ref_1528_ = lean_ctor_get(v___y_1523_, 2);
v_optionFlags_1529_ = lean_ctor_get_uint16(v___y_1523_, sizeof(void*)*3);
v_suppressElabErrors_1530_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 2);
v_checkDeprecated_1531_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1532_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 4);
v_ref_1533_ = l_Lean_replaceRef(v_ref_1519_, v_ref_1528_);
lean_inc(v_currRecDepth_1527_);
lean_inc_ref(v_toCold_1526_);
v___x_1534_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1534_, 0, v_toCold_1526_);
lean_ctor_set(v___x_1534_, 1, v_currRecDepth_1527_);
lean_ctor_set(v___x_1534_, 2, v_ref_1533_);
lean_ctor_set_uint16(v___x_1534_, sizeof(void*)*3, v_optionFlags_1529_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 2, v_suppressElabErrors_1530_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 3, v_checkDeprecated_1531_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 4, v_isRecordingDeps_1532_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1520_, v___y_1521_, v___y_1522_, v___x_1534_, v___y_1524_);
v___y_1535_ = _res.v0;
v___y_1536_ = _res.v1;
}
lean_dec_ref_known(v___x_1534_, 3);
struct lean_results_1 _res = {v___y_1535_, v___y_1536_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_ref_1537_, lean_object* v_msg_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_1537_, v_msg_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v_ref_1537_);
return v_res_1544_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1545_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1546_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0);
v___x_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
return v___x_1547_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1548_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1);
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1549_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
lean_ctor_set(v___x_1550_, 2, v___x_1549_);
lean_ctor_set(v___x_1550_, 3, v___x_1549_);
lean_ctor_set(v___x_1550_, 4, v___x_1548_);
lean_ctor_set(v___x_1550_, 5, v___x_1548_);
lean_ctor_set(v___x_1550_, 6, v___x_1548_);
lean_ctor_set(v___x_1550_, 7, v___x_1548_);
lean_ctor_set(v___x_1550_, 8, v___x_1548_);
lean_ctor_set(v___x_1550_, 9, v___x_1548_);
lean_ctor_set(v___x_1550_, 10, v___x_1548_);
return v___x_1550_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = lean_unsigned_to_nat(32u);
v___x_1552_ = lean_mk_empty_array_with_capacity(v___x_1551_);
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4(void){
_start:
{
size_t v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1554_ = ((size_t)5ULL);
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = lean_unsigned_to_nat(32u);
v___x_1557_ = lean_mk_empty_array_with_capacity(v___x_1556_);
v___x_1558_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3);
v___x_1559_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
lean_ctor_set(v___x_1559_, 1, v___x_1557_);
lean_ctor_set(v___x_1559_, 2, v___x_1555_);
lean_ctor_set(v___x_1559_, 3, v___x_1555_);
lean_ctor_set_usize(v___x_1559_, 4, v___x_1554_);
return v___x_1559_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1560_ = lean_box(1);
v___x_1561_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4);
v___x_1562_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1);
v___x_1563_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1562_);
lean_ctor_set(v___x_1563_, 1, v___x_1561_);
lean_ctor_set(v___x_1563_, 2, v___x_1560_);
return v___x_1563_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__6));
v___x_1566_ = l_Lean_stringToMessageData(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__8));
v___x_1569_ = l_Lean_stringToMessageData(v___x_1568_);
return v___x_1569_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1571_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__10));
v___x_1572_ = l_Lean_stringToMessageData(v___x_1571_);
return v___x_1572_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__12));
v___x_1575_ = l_Lean_stringToMessageData(v___x_1574_);
return v___x_1575_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15(void){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__14));
v___x_1578_ = l_Lean_stringToMessageData(v___x_1577_);
return v___x_1578_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__16));
v___x_1581_ = l_Lean_stringToMessageData(v___x_1580_);
return v___x_1581_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__18));
v___x_1584_ = l_Lean_stringToMessageData(v___x_1583_);
return v___x_1584_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21(void){
_start:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__20));
v___x_1587_ = l_Lean_stringToMessageData(v___x_1586_);
return v___x_1587_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__22));
v___x_1590_ = l_Lean_stringToMessageData(v___x_1589_);
return v___x_1590_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__24));
v___x_1593_ = l_Lean_stringToMessageData(v___x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__26));
v___x_1596_ = l_Lean_stringToMessageData(v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(lean_object* v_msg_1597_, lean_object* v_declHint_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v_env_1603_; uint8_t v___x_1604_; 
v___x_1601_ = lean_box(0);
v___x_1602_ = lean_st_ref_get(v___y_1599_);
v_env_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc_ref(v_env_1603_);
lean_dec(v___x_1602_);
v___x_1604_ = l_Lean_Name_isAnonymous(v_declHint_1598_);
if (v___x_1604_ == 0)
{
uint8_t v_isExporting_1605_; 
v_isExporting_1605_ = lean_ctor_get_uint8(v_env_1603_, sizeof(void*)*13);
if (v_isExporting_1605_ == 0)
{
uint8_t v_tag_1606_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1606_};
return _res;
}
else
{
lean_object* v___x_1607_; uint8_t v___x_1608_; 
lean_inc_ref(v_env_1603_);
v___x_1607_ = l_Lean_Environment_setExporting(v_env_1603_, v___x_1604_);
v___x_1608_ = l_Lean_Environment_contains(v___x_1607_, v_declHint_1598_, v_isExporting_1605_);
if (v___x_1608_ == 0)
{
uint8_t v_tag_1609_; 
lean_dec_ref(v___x_1607_);
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1609_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1609_};
return _res;
}
else
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v_c_1615_; lean_object* v___x_1616_; 
v___x_1610_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2);
v___x_1611_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5);
v___x_1612_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1607_);
v___x_1613_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1607_);
lean_ctor_set(v___x_1613_, 1, v___x_1610_);
lean_ctor_set(v___x_1613_, 2, v___x_1611_);
lean_ctor_set(v___x_1613_, 3, v___x_1612_);
lean_inc(v_declHint_1598_);
v___x_1614_ = l_Lean_MessageData_ofConstName(v_declHint_1598_, v___x_1604_);
v_c_1615_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1615_, 0, v___x_1613_);
lean_ctor_set(v_c_1615_, 1, v___x_1614_);
v___x_1616_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1607_, v_declHint_1598_);
lean_dec_ref(v___x_1607_);
if (!lean_is_scalar(v___x_1616_))
{
lean_object* v_val_1624_; lean_object* v___x_1625_; lean_object* v_modules_1626_; lean_object* v_moduleNames_1627_; lean_object* v_mod_1628_; uint8_t v___x_1641_; 
v_val_1624_ = lean_ctor_get(v___x_1616_, 0);
lean_inc(v_val_1624_);
lean_dec_ref_known(v___x_1616_, 1);
v___x_1625_ = l_Lean_Environment_header(v_env_1603_);
lean_dec_ref(v_env_1603_);
v_modules_1626_ = lean_ctor_get(v___x_1625_, 3);
lean_inc_ref(v_modules_1626_);
v_moduleNames_1627_ = lean_ctor_get(v___x_1625_, 4);
lean_inc_ref(v_moduleNames_1627_);
lean_dec_ref(v___x_1625_);
v_mod_1628_ = lean_array_get(v___x_1601_, v_moduleNames_1627_, v_val_1624_);
lean_dec_ref(v_moduleNames_1627_);
v___x_1641_ = l_Lean_isPrivateName(v_declHint_1598_);
lean_dec(v_declHint_1598_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = lean_array_get_size(v_modules_1626_);
v___x_1643_ = lean_nat_dec_lt(v_val_1624_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_dec_ref(v_modules_1626_);
lean_dec(v_val_1624_);
goto v___jp_1629_;
}
else
{
lean_object* v___x_1644_; lean_object* v_toImport_1645_; uint8_t v_isExported_1646_; 
v___x_1644_ = lean_array_fget(v_modules_1626_, v_val_1624_);
lean_dec(v_val_1624_);
lean_dec_ref(v_modules_1626_);
v_toImport_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc_ref(v_toImport_1645_);
lean_dec(v___x_1644_);
v_isExported_1646_ = lean_ctor_get_uint8(v_toImport_1645_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1645_);
if (v_isExported_1646_ == 0)
{
goto v___jp_1629_;
}
else
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v_tag_1660_; 
v___x_1647_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17);
v___x_1648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
lean_ctor_set(v___x_1648_, 1, v_c_1615_);
v___x_1649_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19);
v___x_1650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1648_);
lean_ctor_set(v___x_1650_, 1, v___x_1649_);
v___x_1651_ = l_Lean_MessageData_ofName(v_mod_1628_);
lean_inc_ref(v___x_1651_);
v___x_1652_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1650_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21);
v___x_1654_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1652_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
v___x_1655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1654_);
lean_ctor_set(v___x_1655_, 1, v___x_1651_);
v___x_1656_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23);
v___x_1657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1655_);
lean_ctor_set(v___x_1657_, 1, v___x_1656_);
v___x_1658_ = l_Lean_MessageData_note(v___x_1657_);
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v_msg_1597_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
v_tag_1660_ = 0;
struct lean_results_1 _res = {v___x_1659_, v_tag_1660_};
return _res;
}
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v_tag_1671_; 
lean_dec_ref(v_modules_1626_);
lean_dec(v_val_1624_);
v___x_1661_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7);
v___x_1662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
lean_ctor_set(v___x_1662_, 1, v_c_1615_);
v___x_1663_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25);
v___x_1664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1662_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = l_Lean_MessageData_ofName(v_mod_1628_);
v___x_1666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1664_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27);
v___x_1668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = l_Lean_MessageData_note(v___x_1668_);
v___x_1670_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1670_, 0, v_msg_1597_);
lean_ctor_set(v___x_1670_, 1, v___x_1669_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v___x_1670_, v_tag_1671_};
return _res;
}
v___jp_1629_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; uint8_t v_tag_1640_; 
v___x_1630_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11);
v___x_1631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
lean_ctor_set(v___x_1631_, 1, v_c_1615_);
v___x_1632_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13);
v___x_1633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1631_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
v___x_1634_ = l_Lean_MessageData_ofName(v_mod_1628_);
v___x_1635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1633_);
lean_ctor_set(v___x_1635_, 1, v___x_1634_);
v___x_1636_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15);
v___x_1637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
v___x_1638_ = l_Lean_MessageData_note(v___x_1637_);
v___x_1639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1639_, 0, v_msg_1597_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v___x_1639_, v_tag_1640_};
return _res;
}
}
else
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; uint8_t v_tag_1623_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v___x_1617_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7);
v___x_1618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1617_);
lean_ctor_set(v___x_1618_, 1, v_c_1615_);
v___x_1619_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9);
v___x_1620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v___x_1621_ = l_Lean_MessageData_note(v___x_1620_);
v___x_1622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1622_, 0, v_msg_1597_);
lean_ctor_set(v___x_1622_, 1, v___x_1621_);
v_tag_1623_ = 0;
struct lean_results_1 _res = {v___x_1622_, v_tag_1623_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1672_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1672_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1672_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___boxed(lean_object* v_msg_1673_, lean_object* v_declHint_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_res_1677_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_1673_, v_declHint_1674_, v___y_1675_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v___y_1675_);
return v_res_1677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(lean_object* v_msg_1678_, lean_object* v_declHint_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___y_1685_; uint8_t v___y_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v_tag_1689_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_1678_, v_declHint_1679_, v___y_1683_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
v___x_1687_ = l_Lean_unknownIdentifierMessageTag;
v___x_1688_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
lean_ctor_set(v___x_1688_, 1, v___y_1685_);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10___boxed(lean_object* v_msg_1690_, lean_object* v_declHint_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(v_msg_1690_, v_declHint_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
return v_res_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_ref_1698_, lean_object* v_msg_1699_, lean_object* v_declHint_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v___y_1706_; uint8_t v___y_1707_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(v_msg_1699_, v_declHint_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_1698_, v___y_1706_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_ref_1710_, lean_object* v_msg_1711_, lean_object* v_declHint_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
lean_object* v_res_1718_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_1710_, v_msg_1711_, v_declHint_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v_res_1718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1718_, 0, _res.v0);
}
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v_ref_1710_);
return v_res_1718_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1720_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0));
v___x_1721_ = l_Lean_stringToMessageData(v___x_1720_);
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1723_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2));
v___x_1724_ = l_Lean_stringToMessageData(v___x_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_ref_1725_, lean_object* v_constName_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1732_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1);
v___x_1733_ = 0;
lean_inc(v_constName_1726_);
v___x_1734_ = l_Lean_MessageData_ofConstName(v_constName_1726_, v___x_1733_);
v___x_1735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1732_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3);
v___x_1737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1735_);
lean_ctor_set(v___x_1737_, 1, v___x_1736_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_1725_, v___x_1737_, v_constName_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_ref_1740_, lean_object* v_constName_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
lean_object* v_res_1747_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1740_, v_constName_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
v_res_1747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1747_, 0, _res.v0);
}
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v_ref_1740_);
return v_res_1747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(lean_object* v_constName_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v_ref_1754_; 
v_ref_1754_ = lean_ctor_get(v___y_1751_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1754_, v_constName_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_constName_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(lean_object* v_constName_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v___x_1770_; lean_object* v_env_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; 
v___x_1770_ = lean_st_ref_get(v___y_1768_);
v_env_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc_ref(v_env_1771_);
lean_dec(v___x_1770_);
v___x_1772_ = 0;
v___x_1773_ = l_Lean_Environment_find_x3f(v_env_1771_, v_constName_1764_, v___x_1772_);
lean_dec_ref(v_env_1771_);
if (!lean_is_scalar(v___x_1773_))
{
lean_object* v_val_1776_; uint8_t v_tag_1777_; 
lean_dec(v_constName_1764_);
v_val_1776_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_val_1776_);
lean_dec_ref_known(v___x_1773_, 1);
v_tag_1777_ = 0;
struct lean_results_1 _res = {v_val_1776_, v_tag_1777_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2___boxed(lean_object* v_constName_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
lean_object* v_res_1784_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(v_constName_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_);
v_res_1784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1784_, 0, _res.v0);
}
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
return v_res_1784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(lean_object* v_declName_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v___y_1791_; uint8_t v___y_1792_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(v_declName_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
if (lean_obj_tag(v___y_1791_) == 5)
{
lean_object* v_val_1793_; uint8_t v_hasLargeElim_1794_; uint8_t v_tag_1795_; lean_object* v___x_1796_; 
v_val_1793_ = lean_ctor_get(v___y_1791_, 0);
lean_inc_ref(v_val_1793_);
lean_dec_ref_known(v___y_1791_, 1);
v_hasLargeElim_1794_ = lean_ctor_get_uint8(v_val_1793_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1793_);
v_tag_1795_ = 0;
v___x_1796_ = lean_box(v_hasLargeElim_1794_);
struct lean_results_1 _res = {v___x_1796_, v_tag_1795_};
return _res;
}
else
{
uint8_t v___x_1797_; uint8_t v_tag_1798_; lean_object* v___x_1799_; 
lean_dec(v___y_1791_);
v___x_1797_ = 0;
v_tag_1798_ = 0;
v___x_1799_ = lean_box(v___x_1797_);
struct lean_results_1 _res = {v___x_1799_, v_tag_1798_};
return _res;
}
}
else
{
uint8_t v_tag_1800_; 
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1800_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1___boxed(lean_object* v_declName_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(v_declName_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
return v_res_1807_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1(void){
_start:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1809_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0));
v___x_1810_ = l_Lean_stringToMessageData(v___x_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object* v_mvarId_1811_, lean_object* v_eqFVarId_1812_, lean_object* v_subst_1813_, lean_object* v_caseName_x3f_1814_, uint8_t v_invertBijections_1815_, lean_object* v_eqDecl_1816_, lean_object* v_00_u03b1_1817_, lean_object* v_injectionOffset_x3f_1818_, lean_object* v_a_1819_, lean_object* v_b_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v___y_1827_; lean_object* v___y_1828_; uint8_t v___y_1845_; uint8_t v_a_1876_; lean_object* v___y_1879_; uint8_t v___y_1880_; 
lean_inc_ref(v_b_1820_);
lean_inc_ref(v_a_1819_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(v_a_1819_, v_b_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1879_ = _res.v0;
v___y_1880_ = _res.v1;
}
if (v___y_1880_ == 0)
{
if (lean_obj_tag(v___y_1879_) == 1)
{
lean_object* v_val_1881_; lean_object* v___y_1882_; uint8_t v___y_1883_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_injectionOffset_x3f_1818_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
v_val_1881_ = lean_ctor_get(v___y_1879_, 0);
lean_inc(v_val_1881_);
lean_dec_ref_known(v___y_1879_, 1);
lean_inc(v_mvarId_1811_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1811_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1882_ = _res.v0;
v___y_1883_ = _res.v1;
}
if (v___y_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___y_1885_; uint8_t v___y_1886_; 
v___x_1884_ = l_Lean_mkFVar(v_eqFVarId_1812_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_1882_, v___x_1884_, v_val_1881_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1885_ = _res.v0;
v___y_1886_ = _res.v1;
}
if (v___y_1886_ == 0)
{
lean_object* v___y_1887_; uint8_t v___y_1888_; lean_object* v___x_1889_; uint8_t v_tag_1890_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1811_, v___y_1885_, v_a_1822_);
v___y_1887_ = _res.v0;
v___y_1888_ = _res.v1;
}
lean_dec(v___y_1887_);
v___x_1889_ = lean_box(0);
v_tag_1890_ = 0;
struct lean_results_1 _res = {v___x_1889_, v_tag_1890_};
return _res;
}
else
{
uint8_t v_tag_1891_; 
lean_dec(v_mvarId_1811_);
v_tag_1891_ = 1;
struct lean_results_1 _res = {v___y_1885_, v_tag_1891_};
return _res;
}
}
else
{
uint8_t v_tag_1892_; 
lean_dec(v_val_1881_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1882_, v_tag_1892_};
return _res;
}
}
else
{
lean_object* v___x_1893_; 
lean_dec(v___y_1879_);
lean_inc(v_a_1824_);
lean_inc_ref(v_a_1823_);
lean_inc(v_a_1822_);
lean_inc_ref(v_a_1821_);
lean_inc_ref(v_b_1820_);
lean_inc_ref(v_a_1819_);
v___x_1893_ = lean_apply_7(v_injectionOffset_x3f_1818_, v_a_1819_, v_b_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_, lean_box(0));
if (lean_ptr_tag(v___x_1893_) == 0)
{
lean_object* v_a_1894_; 
v_a_1894_ = lean_ctor_get(v___x_1893_, 0);
lean_inc(v_a_1894_);
lean_dec_ref_known(v___x_1893_, 1);
if (lean_obj_tag(v_a_1894_) == 1)
{
lean_object* v_val_1895_; uint8_t v_tag_1896_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_val_1895_ = lean_ctor_get(v_a_1894_, 0);
lean_inc(v_val_1895_);
lean_dec_ref_known(v_a_1894_, 1);
v_tag_1896_ = 0;
struct lean_results_1 _res = {v_val_1895_, v_tag_1896_};
return _res;
}
else
{
lean_object* v___y_1897_; uint8_t v___y_1898_; 
lean_dec(v_a_1894_);
lean_inc_ref(v_a_1819_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_a_1819_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
if (v___y_1898_ == 0)
{
if (lean_obj_tag(v___y_1897_) == 1)
{
lean_object* v_val_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1926_; 
v_val_1899_ = lean_ctor_get(v___y_1897_, 0);
v_isSharedCheck_1926_ = !lean_is_exclusive(v___y_1897_);
if (v_isSharedCheck_1926_ == 0)
{
v___x_1901_ = v___y_1897_;
v_isShared_1902_ = v_isSharedCheck_1926_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_val_1899_);
lean_dec(v___y_1897_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1926_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v_induct_1903_; lean_object* v___y_1904_; uint8_t v___y_1905_; 
v_induct_1903_ = lean_ctor_get(v_val_1899_, 1);
lean_inc(v_induct_1903_);
lean_dec(v_val_1899_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(v_induct_1903_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1904_ = _res.v0;
v___y_1905_ = _res.v1;
}
if (v___y_1905_ == 0)
{
uint8_t v___x_1906_; 
v___x_1906_ = lean_unbox(v___y_1904_);
if (v___x_1906_ == 0)
{
uint8_t v___x_1907_; 
lean_del_object(v___x_1901_);
v___x_1907_ = lean_unbox(v___y_1904_);
lean_dec(v___y_1904_);
v_a_1876_ = v___x_1907_;
goto v___jp_1875_;
}
else
{
lean_object* v___y_1908_; uint8_t v___y_1909_; 
lean_dec(v___y_1904_);
lean_inc_ref(v_b_1820_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp(v_b_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
if (v___y_1909_ == 0)
{
uint8_t v___x_1910_; 
v___x_1910_ = lean_unbox(v___y_1908_);
if (v___x_1910_ == 0)
{
uint8_t v___x_1911_; 
lean_del_object(v___x_1901_);
v___x_1911_ = lean_unbox(v___y_1908_);
lean_dec(v___y_1908_);
v_a_1876_ = v___x_1911_;
goto v___jp_1875_;
}
else
{
lean_object* v___y_1912_; uint8_t v___y_1913_; 
lean_dec(v___y_1908_);
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
{
struct lean_results_1 _res = l_Lean_Meta_injectionCore(v_mvarId_1811_, v_eqFVarId_1812_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
if (v___y_1913_ == 0)
{
if (!lean_is_scalar(v___y_1912_))
{
lean_object* v_mvarId_1916_; lean_object* v_numNewEqs_1917_; lean_object* v___x_1918_; lean_object* v___x_1920_; 
v_mvarId_1916_ = lean_ctor_get(v___y_1912_, 0);
lean_inc(v_mvarId_1916_);
v_numNewEqs_1917_ = lean_ctor_get(v___y_1912_, 1);
lean_inc(v_numNewEqs_1917_);
lean_dec_ref_known(v___y_1912_, 2);
v___x_1918_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1918_, 0, v_mvarId_1916_);
lean_ctor_set(v___x_1918_, 1, v_subst_1813_);
lean_ctor_set(v___x_1918_, 2, v_numNewEqs_1917_);
if (v_isShared_1902_ == 0)
{
lean_ctor_set(v___x_1901_, 0, v___x_1918_);
v___x_1920_ = v___x_1901_;
goto v_reusejp_1919_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1918_);
v___x_1920_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1919_;
}
v_reusejp_1919_:
{
uint8_t v_tag_1921_; 
v_tag_1921_ = 0;
struct lean_results_1 _res = {v___x_1920_, v_tag_1921_};
return _res;
}
}
else
{
lean_object* v___x_1914_; uint8_t v_tag_1915_; 
lean_del_object(v___x_1901_);
lean_dec(v_subst_1813_);
v___x_1914_ = lean_box(0);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v___x_1914_, v_tag_1915_};
return _res;
}
}
else
{
uint8_t v_tag_1923_; 
lean_del_object(v___x_1901_);
lean_dec(v_subst_1813_);
v_tag_1923_ = 1;
struct lean_results_1 _res = {v___y_1912_, v_tag_1923_};
return _res;
}
}
}
else
{
uint8_t v_tag_1924_; 
lean_del_object(v___x_1901_);
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1924_ = 1;
struct lean_results_1 _res = {v___y_1908_, v_tag_1924_};
return _res;
}
}
}
else
{
uint8_t v_tag_1925_; 
lean_del_object(v___x_1901_);
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1904_, v_tag_1925_};
return _res;
}
}
}
else
{
uint8_t v___x_1927_; 
lean_dec(v___y_1897_);
v___x_1927_ = 0;
v_a_1876_ = v___x_1927_;
goto v___jp_1875_;
}
}
else
{
uint8_t v_tag_1928_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1928_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1928_};
return _res;
}
}
}
else
{
lean_object* v_a_1929_; uint8_t v_tag_1930_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_a_1929_ = lean_ctor_get(v___x_1893_, 0);
lean_inc(v_a_1929_);
lean_dec_ref_known(v___x_1893_, 1);
v_tag_1930_ = 1;
struct lean_results_1 _res = {v_a_1929_, v_tag_1930_};
return _res;
}
}
}
else
{
uint8_t v_tag_1931_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_injectionOffset_x3f_1818_);
lean_dec_ref(v_00_u03b1_1817_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1931_ = 1;
struct lean_results_1 _res = {v___y_1879_, v_tag_1931_};
return _res;
}
v___jp_1826_:
{
lean_object* v___x_1829_; lean_object* v___y_1830_; uint8_t v___y_1831_; 
lean_inc(v_eqFVarId_1812_);
v___x_1829_ = l_Lean_mkFVar(v_eqFVarId_1812_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_1828_, v___y_1827_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
if (v___y_1831_ == 0)
{
lean_object* v___x_1832_; lean_object* v___y_1833_; uint8_t v___y_1834_; 
v___x_1832_ = l_Lean_LocalDecl_userName(v_eqDecl_1816_);
lean_dec_ref(v_eqDecl_1816_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_1811_, v___x_1832_, v___y_1830_, v___x_1829_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1833_ = _res.v0;
v___y_1834_ = _res.v1;
}
if (v___y_1834_ == 0)
{
lean_object* v___y_1835_; uint8_t v___y_1836_; 
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v___y_1833_, v_eqFVarId_1812_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
if (v___y_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v_tag_1840_; 
v___x_1837_ = lean_unsigned_to_nat(1u);
v___x_1838_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1838_, 0, v___y_1835_);
lean_ctor_set(v___x_1838_, 1, v_subst_1813_);
lean_ctor_set(v___x_1838_, 2, v___x_1837_);
v___x_1839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1838_);
v_tag_1840_ = 0;
struct lean_results_1 _res = {v___x_1839_, v_tag_1840_};
return _res;
}
else
{
uint8_t v_tag_1841_; 
lean_dec(v_subst_1813_);
v_tag_1841_ = 1;
struct lean_results_1 _res = {v___y_1835_, v_tag_1841_};
return _res;
}
}
else
{
uint8_t v_tag_1842_; 
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v___y_1833_, v_tag_1842_};
return _res;
}
}
else
{
uint8_t v_tag_1843_; 
lean_dec_ref(v___x_1829_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_tag_1843_ = 1;
struct lean_results_1 _res = {v___y_1830_, v_tag_1843_};
return _res;
}
}
v___jp_1844_:
{
lean_object* v___x_1846_; 
lean_inc_ref(v_a_1819_);
v___x_1846_ = lean_whnf(v_a_1819_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
if (lean_ptr_tag(v___x_1846_) == 0)
{
lean_object* v_a_1847_; lean_object* v___x_1848_; 
v_a_1847_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1847_);
lean_dec_ref_known(v___x_1846_, 1);
lean_inc_ref(v_b_1820_);
v___x_1848_ = lean_whnf(v_b_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
if (lean_ptr_tag(v___x_1848_) == 0)
{
lean_object* v_a_1849_; uint8_t v___x_1850_; 
v_a_1849_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___x_1848_, 1);
v___x_1850_ = lean_expr_eqv(v_a_1847_, v_a_1819_);
lean_dec_ref(v_a_1819_);
if (v___x_1850_ == 0)
{
lean_dec_ref(v_b_1820_);
lean_dec(v_caseName_x3f_1814_);
v___y_1827_ = v_a_1849_;
v___y_1828_ = v_a_1847_;
goto v___jp_1826_;
}
else
{
if (v___y_1845_ == 0)
{
uint8_t v___x_1851_; 
v___x_1851_ = lean_expr_eqv(v_a_1849_, v_b_1820_);
lean_dec_ref(v_b_1820_);
if (v___x_1851_ == 0)
{
lean_dec(v_caseName_x3f_1814_);
v___y_1827_ = v_a_1849_;
v___y_1828_ = v_a_1847_;
goto v___jp_1826_;
}
else
{
lean_dec(v_a_1849_);
lean_dec(v_a_1847_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
if (!lean_is_scalar(v_caseName_x3f_1814_))
{
lean_object* v_val_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v_val_1858_ = lean_ctor_get(v_caseName_x3f_1814_, 0);
lean_inc(v_val_1858_);
lean_dec_ref_known(v_caseName_x3f_1814_, 1);
v___x_1859_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1860_ = l_Lean_LocalDecl_type(v_eqDecl_1816_);
lean_dec_ref(v_eqDecl_1816_);
v___x_1861_ = l_Lean_indentExpr(v___x_1860_);
v___x_1862_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1862_, 0, v___x_1859_);
lean_ctor_set(v___x_1862_, 1, v___x_1861_);
v___x_1863_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1);
v___x_1864_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1862_);
lean_ctor_set(v___x_1864_, 1, v___x_1863_);
v___x_1865_ = l_Lean_MessageData_ofConstName(v_val_1858_, v___y_1845_);
v___x_1866_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1866_, 0, v___x_1864_);
lean_ctor_set(v___x_1866_, 1, v___x_1865_);
v___x_1867_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3);
v___x_1868_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1868_, 0, v___x_1866_);
lean_ctor_set(v___x_1868_, 1, v___x_1867_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1868_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
}
else
{
lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1852_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1853_ = l_Lean_LocalDecl_type(v_eqDecl_1816_);
lean_dec_ref(v_eqDecl_1816_);
v___x_1854_ = l_Lean_indentExpr(v___x_1853_);
v___x_1855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1852_);
lean_ctor_set(v___x_1855_, 1, v___x_1854_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1855_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
}
}
}
else
{
lean_dec_ref(v_b_1820_);
lean_dec(v_caseName_x3f_1814_);
v___y_1827_ = v_a_1849_;
v___y_1828_ = v_a_1847_;
goto v___jp_1826_;
}
}
}
else
{
lean_object* v_a_1871_; uint8_t v_tag_1872_; 
lean_dec(v_a_1847_);
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_a_1871_ = lean_ctor_get(v___x_1848_, 0);
lean_inc(v_a_1871_);
lean_dec_ref_known(v___x_1848_, 1);
v_tag_1872_ = 1;
struct lean_results_1 _res = {v_a_1871_, v_tag_1872_};
return _res;
}
}
else
{
lean_object* v_a_1873_; uint8_t v_tag_1874_; 
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
v_a_1873_ = lean_ctor_get(v___x_1846_, 0);
lean_inc(v_a_1873_);
lean_dec_ref_known(v___x_1846_, 1);
v_tag_1874_ = 1;
struct lean_results_1 _res = {v_a_1873_, v_tag_1874_};
return _res;
}
}
v___jp_1875_:
{
if (v_invertBijections_1815_ == 0)
{
lean_dec_ref(v_00_u03b1_1817_);
v___y_1845_ = v_a_1876_;
goto v___jp_1844_;
}
else
{
lean_object* v___y_1877_; uint8_t v___y_1878_; 
lean_inc_ref(v_b_1820_);
lean_inc_ref(v_a_1819_);
lean_inc(v_subst_1813_);
lean_inc_ref(v_eqDecl_1816_);
lean_inc(v_mvarId_1811_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(v_mvarId_1811_, v_eqDecl_1816_, v_subst_1813_, v_00_u03b1_1817_, v_a_1819_, v_b_1820_, v_a_1821_, v_a_1822_, v_a_1823_, v_a_1824_);
v___y_1877_ = _res.v0;
v___y_1878_ = _res.v1;
}
if (v___y_1878_ == 0)
{
if (lean_obj_tag(v___y_1877_) == 1)
{
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
struct lean_results_1 _res = {v___y_1877_, v___y_1878_};
return _res;
}
else
{
lean_dec(v___y_1877_);
v___y_1845_ = v_a_1876_;
goto v___jp_1844_;
}
}
else
{
lean_dec_ref(v_b_1820_);
lean_dec_ref(v_a_1819_);
lean_dec_ref(v_eqDecl_1816_);
lean_dec(v_caseName_x3f_1814_);
lean_dec(v_subst_1813_);
lean_dec(v_eqFVarId_1812_);
lean_dec(v_mvarId_1811_);
struct lean_results_1 _res = {v___y_1877_, v___y_1878_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object* v_mvarId_1932_, lean_object* v_eqFVarId_1933_, lean_object* v_subst_1934_, lean_object* v_caseName_x3f_1935_, lean_object* v_invertBijections_1936_, lean_object* v_eqDecl_1937_, lean_object* v_00_u03b1_1938_, lean_object* v_injectionOffset_x3f_1939_, lean_object* v_a_1940_, lean_object* v_b_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
uint8_t v_invertBijections_boxed_1947_; lean_object* v_res_1948_; 
v_invertBijections_boxed_1947_ = lean_unbox(v_invertBijections_1936_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_1932_, v_eqFVarId_1933_, v_subst_1934_, v_caseName_x3f_1935_, v_invertBijections_boxed_1947_, v_eqDecl_1937_, v_00_u03b1_1938_, v_injectionOffset_x3f_1939_, v_a_1940_, v_b_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_);
v_res_1948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1948_, 0, _res.v0);
}
lean_dec(v_a_1945_);
lean_dec_ref(v_a_1944_);
lean_dec(v_a_1943_);
lean_dec_ref(v_a_1942_);
return v_res_1948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object* v_mvarId_1949_, lean_object* v_val_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1949_, v_val_1950_, v___y_1952_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object* v_mvarId_1958_, lean_object* v_val_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_){
_start:
{
lean_object* v_res_1965_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(v_mvarId_1958_, v_val_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v_res_1965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1965_, 0, _res.v0);
}
lean_dec(v___y_1963_);
lean_dec_ref(v___y_1962_);
lean_dec(v___y_1961_);
lean_dec_ref(v___y_1960_);
return v_res_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object* v_00_u03b2_1966_, lean_object* v_x_1967_, lean_object* v_x_1968_, lean_object* v_x_1969_){
_start:
{
lean_object* v___x_1970_; 
v___x_1970_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_x_1967_, v_x_1968_, v_x_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1971_, lean_object* v_x_1972_, size_t v_x_1973_, size_t v_x_1974_, lean_object* v_x_1975_, lean_object* v_x_1976_){
_start:
{
lean_object* v___x_1977_; 
v___x_1977_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1972_, v_x_1973_, v_x_1974_, v_x_1975_, v_x_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1978_, lean_object* v_x_1979_, lean_object* v_x_1980_, lean_object* v_x_1981_, lean_object* v_x_1982_, lean_object* v_x_1983_){
_start:
{
size_t v_x_6656__boxed_1984_; size_t v_x_6657__boxed_1985_; lean_object* v_res_1986_; 
v_x_6656__boxed_1984_ = lean_unbox_usize(v_x_1980_);
lean_dec(v_x_1980_);
v_x_6657__boxed_1985_ = lean_unbox_usize(v_x_1981_);
lean_dec(v_x_1981_);
v_res_1986_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(v_00_u03b2_1978_, v_x_1979_, v_x_6656__boxed_1984_, v_x_6657__boxed_1985_, v_x_1982_, v_x_1983_);
return v_res_1986_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1987_, lean_object* v_constName_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1996_, lean_object* v_constName_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
lean_object* v_res_2003_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(v_00_u03b1_1996_, v_constName_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v_res_2003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2003_, 0, _res.v0);
}
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
return v_res_2003_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2004_, lean_object* v_n_2005_, lean_object* v_k_2006_, lean_object* v_v_2007_){
_start:
{
lean_object* v___x_2008_; 
v___x_2008_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v_n_2005_, v_k_2006_, v_v_2007_);
return v___x_2008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_2009_, size_t v_depth_2010_, lean_object* v_keys_2011_, lean_object* v_vals_2012_, lean_object* v_heq_2013_, lean_object* v_i_2014_, lean_object* v_entries_2015_){
_start:
{
lean_object* v___x_2016_; 
v___x_2016_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_2010_, v_keys_2011_, v_vals_2012_, v_i_2014_, v_entries_2015_);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2017_, lean_object* v_depth_2018_, lean_object* v_keys_2019_, lean_object* v_vals_2020_, lean_object* v_heq_2021_, lean_object* v_i_2022_, lean_object* v_entries_2023_){
_start:
{
size_t v_depth_boxed_2024_; lean_object* v_res_2025_; 
v_depth_boxed_2024_ = lean_unbox_usize(v_depth_2018_);
lean_dec(v_depth_2018_);
v_res_2025_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_2017_, v_depth_boxed_2024_, v_keys_2019_, v_vals_2020_, v_heq_2021_, v_i_2022_, v_entries_2023_);
lean_dec_ref(v_vals_2020_);
lean_dec_ref(v_keys_2019_);
return v_res_2025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b1_2026_, lean_object* v_ref_2027_, lean_object* v_constName_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_2027_, v_constName_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b1_2036_, lean_object* v_ref_2037_, lean_object* v_constName_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
lean_object* v_res_2044_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(v_00_u03b1_2036_, v_ref_2037_, v_constName_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_);
v_res_2044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2044_, 0, _res.v0);
}
lean_dec(v___y_2042_);
lean_dec_ref(v___y_2041_);
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
lean_dec(v_ref_2037_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2045_, lean_object* v_x_2046_, lean_object* v_x_2047_, lean_object* v_x_2048_, lean_object* v_x_2049_){
_start:
{
lean_object* v___x_2050_; 
v___x_2050_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2046_, v_x_2047_, v_x_2048_, v_x_2049_);
return v___x_2050_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_2051_, lean_object* v_ref_2052_, lean_object* v_msg_2053_, lean_object* v_declHint_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_2052_, v_msg_2053_, v_declHint_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2062_, lean_object* v_ref_2063_, lean_object* v_msg_2064_, lean_object* v_declHint_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v_res_2071_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(v_00_u03b1_2062_, v_ref_2063_, v_msg_2064_, v_declHint_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
v_res_2071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2071_, 0, _res.v0);
}
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v_ref_2063_);
return v_res_2071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(lean_object* v_msg_2072_, lean_object* v_declHint_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_2072_, v_declHint_2073_, v___y_2077_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___boxed(lean_object* v_msg_2081_, lean_object* v_declHint_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_){
_start:
{
lean_object* v_res_2088_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(v_msg_2081_, v_declHint_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_);
v_res_2088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2088_, 0, _res.v0);
}
lean_dec(v___y_2086_);
lean_dec_ref(v___y_2085_);
lean_dec(v___y_2084_);
lean_dec_ref(v___y_2083_);
return v_res_2088_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_2089_, lean_object* v_ref_2090_, lean_object* v_msg_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_2090_, v_msg_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_2099_, lean_object* v_ref_2100_, lean_object* v_msg_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_){
_start:
{
lean_object* v_res_2107_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(v_00_u03b1_2099_, v_ref_2100_, v_msg_2101_, v___y_2102_, v___y_2103_, v___y_2104_, v___y_2105_);
v_res_2107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2107_, 0, _res.v0);
}
lean_dec(v___y_2105_);
lean_dec_ref(v___y_2104_);
lean_dec(v___y_2103_);
lean_dec_ref(v___y_2102_);
lean_dec(v_ref_2100_);
return v_res_2107_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(lean_object* v_x_2108_, lean_object* v_x_2109_){
_start:
{
if (!lean_is_scalar(v_x_2108_))
{
if (!lean_is_scalar(v_x_2109_))
{
lean_object* v_val_2113_; lean_object* v_val_2114_; uint8_t v___x_2115_; 
v_val_2113_ = lean_ctor_get(v_x_2108_, 0);
v_val_2114_ = lean_ctor_get(v_x_2109_, 0);
v___x_2115_ = lean_nat_dec_eq(v_val_2113_, v_val_2114_);
return v___x_2115_;
}
else
{
uint8_t v___x_2112_; 
v___x_2112_ = 0;
return v___x_2112_;
}
}
else
{
if (!lean_is_scalar(v_x_2109_))
{
uint8_t v___x_2111_; 
v___x_2111_ = 0;
return v___x_2111_;
}
else
{
uint8_t v___x_2110_; 
v___x_2110_ = 1;
return v___x_2110_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0___boxed(lean_object* v_x_2116_, lean_object* v_x_2117_){
_start:
{
uint8_t v_res_2118_; lean_object* v_r_2119_; 
v_res_2118_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v_x_2116_, v_x_2117_);
lean_dec(v_x_2117_);
lean_dec(v_x_2116_);
v_r_2119_ = lean_box(v_res_2118_);
return v_r_2119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(lean_object* v_e_2120_, lean_object* v___y_2121_){
_start:
{
uint8_t v___x_2123_; 
v___x_2123_ = l_Lean_Expr_hasMVar(v_e_2120_);
if (v___x_2123_ == 0)
{
uint8_t v_tag_2124_; 
v_tag_2124_ = 0;
struct lean_results_1 _res = {v_e_2120_, v_tag_2124_};
return _res;
}
else
{
lean_object* v___x_2125_; lean_object* v_mctx_2126_; lean_object* v___x_2127_; lean_object* v_fst_2128_; lean_object* v_snd_2129_; lean_object* v___x_2130_; lean_object* v_cache_2131_; lean_object* v_zetaDeltaFVarIds_2132_; lean_object* v_postponed_2133_; lean_object* v_diag_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2143_; 
v___x_2125_ = lean_st_ref_get(v___y_2121_);
v_mctx_2126_ = lean_ctor_get(v___x_2125_, 0);
lean_inc_ref(v_mctx_2126_);
lean_dec(v___x_2125_);
v___x_2127_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2120_, v_mctx_2126_);
v_fst_2128_ = lean_ctor_get(v___x_2127_, 0);
lean_inc(v_fst_2128_);
v_snd_2129_ = lean_ctor_get(v___x_2127_, 1);
lean_inc(v_snd_2129_);
lean_dec_ref(v___x_2127_);
v___x_2130_ = lean_st_ref_take(v___y_2121_);
v_cache_2131_ = lean_ctor_get(v___x_2130_, 1);
v_zetaDeltaFVarIds_2132_ = lean_ctor_get(v___x_2130_, 2);
v_postponed_2133_ = lean_ctor_get(v___x_2130_, 3);
v_diag_2134_ = lean_ctor_get(v___x_2130_, 4);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_2130_);
if (v_isSharedCheck_2143_ == 0)
{
lean_object* v_unused_2144_; 
v_unused_2144_ = lean_ctor_get(v___x_2130_, 0);
lean_dec(v_unused_2144_);
v___x_2136_ = v___x_2130_;
v_isShared_2137_ = v_isSharedCheck_2143_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_diag_2134_);
lean_inc(v_postponed_2133_);
lean_inc(v_zetaDeltaFVarIds_2132_);
lean_inc(v_cache_2131_);
lean_dec(v___x_2130_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2143_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2139_; 
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 0, v_snd_2129_);
v___x_2139_ = v___x_2136_;
goto v_reusejp_2138_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_snd_2129_);
lean_ctor_set(v_reuseFailAlloc_2142_, 1, v_cache_2131_);
lean_ctor_set(v_reuseFailAlloc_2142_, 2, v_zetaDeltaFVarIds_2132_);
lean_ctor_set(v_reuseFailAlloc_2142_, 3, v_postponed_2133_);
lean_ctor_set(v_reuseFailAlloc_2142_, 4, v_diag_2134_);
v___x_2139_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2138_;
}
v_reusejp_2138_:
{
lean_object* v___x_2140_; uint8_t v_tag_2141_; 
v___x_2140_ = lean_st_ref_put(v___y_2121_, v___x_2139_);
v_tag_2141_ = 0;
struct lean_results_1 _res = {v_fst_2128_, v_tag_2141_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg___boxed(lean_object* v_e_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
lean_object* v_res_2148_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_2145_, v___y_2146_);
v_res_2148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2148_, 0, _res.v0);
}
lean_dec(v___y_2146_);
return v_res_2148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(lean_object* v_e_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_2149_, v___y_2151_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___boxed(lean_object* v_e_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_){
_start:
{
lean_object* v_res_2163_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(v_e_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_);
v_res_2163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2163_, 0, _res.v0);
}
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v___y_2159_);
lean_dec_ref(v___y_2158_);
return v_res_2163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(lean_object* v_mvarId_2164_, lean_object* v_x_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
lean_object* v___y_2171_; uint8_t v___y_2172_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2164_, v_x_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_);
v___y_2171_ = _res.v0;
v___y_2172_ = _res.v1;
}
if (v___y_2172_ == 0)
{
uint8_t v_tag_2173_; 
v_tag_2173_ = 0;
struct lean_results_1 _res = {v___y_2171_, v_tag_2173_};
return _res;
}
else
{
uint8_t v_tag_2174_; 
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___y_2171_, v_tag_2174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg___boxed(lean_object* v_mvarId_2175_, lean_object* v_x_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
lean_object* v_res_2182_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2175_, v_x_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_);
v_res_2182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2182_, 0, _res.v0);
}
lean_dec(v___y_2180_);
lean_dec_ref(v___y_2179_);
lean_dec(v___y_2178_);
lean_dec_ref(v___y_2177_);
return v_res_2182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(lean_object* v_00_u03b1_2183_, lean_object* v_mvarId_2184_, lean_object* v_x_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2184_, v_x_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___boxed(lean_object* v_00_u03b1_2193_, lean_object* v_mvarId_2194_, lean_object* v_x_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_){
_start:
{
lean_object* v_res_2201_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(v_00_u03b1_2193_, v_mvarId_2194_, v_x_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_);
v_res_2201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2201_, 0, _res.v0);
}
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
return v_res_2201_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = lean_box(0);
v___x_2221_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_2222_ = l_Lean_mkConst(v___x_2221_, v___x_2220_);
return v___x_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f___lam__0(lean_object* v_mvarId_2223_, lean_object* v_eqFVarId_2224_, uint8_t v___x_2225_, lean_object* v_a_2226_, lean_object* v_subst_2227_, lean_object* v_a_2228_, lean_object* v_b_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
lean_object* v_hne_2236_; lean_object* v___x_2254_; lean_object* v_env_2255_; lean_object* v___x_2256_; lean_object* v_fst_2258_; lean_object* v_fst_2259_; lean_object* v_snd_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2264_; uint8_t v___x_2309_; 
v___x_2254_ = lean_st_ref_get(v___y_2233_);
v_env_2255_ = lean_ctor_get(v___x_2254_, 0);
lean_inc_ref(v_env_2255_);
lean_dec(v___x_2254_);
v___x_2256_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__2));
v___x_2309_ = l_Lean_Environment_contains(v_env_2255_, v___x_2256_, v___x_2225_);
lean_dec_ref(v_env_2255_);
if (v___x_2309_ == 0)
{
lean_object* v___x_2310_; uint8_t v_tag_2311_; 
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v___x_2310_ = lean_box(0);
v_tag_2311_ = 0;
struct lean_results_1 _res = {v___x_2310_, v_tag_2311_};
return _res;
}
else
{
lean_object* v___y_2312_; uint8_t v___y_2313_; 
lean_inc_ref(v_a_2228_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_a_2228_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
if (v___y_2313_ == 0)
{
if (lean_obj_tag(v___y_2312_) == 1)
{
lean_object* v_val_2314_; lean_object* v_fst_2315_; lean_object* v_snd_2316_; lean_object* v___y_2317_; uint8_t v___y_2318_; 
v_val_2314_ = lean_ctor_get(v___y_2312_, 0);
lean_inc(v_val_2314_);
lean_dec_ref_known(v___y_2312_, 1);
v_fst_2315_ = lean_ctor_get(v_val_2314_, 0);
lean_inc(v_fst_2315_);
v_snd_2316_ = lean_ctor_get(v_val_2314_, 1);
lean_inc(v_snd_2316_);
lean_dec(v_val_2314_);
lean_inc_ref(v_b_2229_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_b_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
if (v___y_2318_ == 0)
{
if (lean_obj_tag(v___y_2317_) == 1)
{
lean_object* v_val_2319_; lean_object* v_fst_2320_; lean_object* v_snd_2321_; lean_object* v___x_2322_; lean_object* v___y_2324_; lean_object* v___y_2325_; lean_object* v___y_2326_; uint8_t v___x_2370_; 
v_val_2319_ = lean_ctor_get(v___y_2317_, 0);
lean_inc(v_val_2319_);
lean_dec_ref_known(v___y_2317_, 1);
v_fst_2320_ = lean_ctor_get(v_val_2319_, 0);
lean_inc(v_fst_2320_);
v_snd_2321_ = lean_ctor_get(v_val_2319_, 1);
lean_inc(v_snd_2321_);
lean_dec(v_val_2319_);
v___x_2322_ = lean_unsigned_to_nat(0u);
v___x_2370_ = lean_nat_dec_eq(v_snd_2316_, v___x_2322_);
if (v___x_2370_ == 0)
{
uint8_t v___x_2371_; 
v___x_2371_ = lean_nat_dec_eq(v_snd_2321_, v___x_2322_);
if (v___x_2371_ == 0)
{
uint8_t v___x_2372_; 
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_eqFVarId_2224_);
v___x_2372_ = lean_nat_dec_lt(v_snd_2316_, v_snd_2321_);
if (v___x_2372_ == 0)
{
uint8_t v___x_2373_; 
v___x_2373_ = lean_nat_dec_eq(v_snd_2316_, v_snd_2321_);
if (v___x_2373_ == 0)
{
lean_object* v___x_2374_; lean_object* v___x_2375_; lean_object* v___y_2376_; uint8_t v___y_2377_; 
v___x_2374_ = lean_nat_sub(v_snd_2316_, v_snd_2321_);
lean_dec(v_snd_2316_);
v___x_2375_ = l_Lean_mkNatLit(v___x_2374_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAdd(v_fst_2315_, v___x_2375_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2376_ = _res.v0;
v___y_2377_ = _res.v1;
}
if (v___y_2377_ == 0)
{
v_fst_2258_ = v___y_2376_;
v_fst_2259_ = v_fst_2320_;
v_snd_2260_ = v_snd_2321_;
v___y_2261_ = v___y_2230_;
v___y_2262_ = v___y_2231_;
v___y_2263_ = v___y_2232_;
v___y_2264_ = v___y_2233_;
goto v___jp_2257_;
}
else
{
uint8_t v_tag_2378_; 
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2378_ = 1;
struct lean_results_1 _res = {v___y_2376_, v_tag_2378_};
return _res;
}
}
else
{
lean_dec(v_snd_2321_);
v_fst_2258_ = v_fst_2315_;
v_fst_2259_ = v_fst_2320_;
v_snd_2260_ = v_snd_2316_;
v___y_2261_ = v___y_2230_;
v___y_2262_ = v___y_2231_;
v___y_2263_ = v___y_2232_;
v___y_2264_ = v___y_2233_;
goto v___jp_2257_;
}
}
else
{
lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___y_2381_; uint8_t v___y_2382_; 
v___x_2379_ = lean_nat_sub(v_snd_2321_, v_snd_2316_);
lean_dec(v_snd_2321_);
v___x_2380_ = l_Lean_mkNatLit(v___x_2379_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAdd(v_fst_2320_, v___x_2380_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
if (v___y_2382_ == 0)
{
v_fst_2258_ = v_fst_2315_;
v_fst_2259_ = v___y_2381_;
v_snd_2260_ = v_snd_2316_;
v___y_2261_ = v___y_2230_;
v___y_2262_ = v___y_2231_;
v___y_2263_ = v___y_2232_;
v___y_2264_ = v___y_2233_;
goto v___jp_2257_;
}
else
{
uint8_t v_tag_2383_; 
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2383_ = 1;
struct lean_results_1 _res = {v___y_2381_, v_tag_2383_};
return _res;
}
}
}
else
{
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
goto v___jp_2344_;
}
}
else
{
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
goto v___jp_2344_;
}
v___jp_2323_:
{
uint8_t v___x_2327_; 
v___x_2327_ = lean_nat_dec_lt(v___x_2322_, v_snd_2321_);
if (v___x_2327_ == 0)
{
lean_dec(v___y_2325_);
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
goto v___jp_2251_;
}
else
{
lean_object* v___x_2328_; uint8_t v___x_2329_; 
v___x_2328_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_2329_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v___y_2325_, v___x_2328_);
lean_dec(v___y_2325_);
if (v___x_2329_ == 0)
{
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
goto v___jp_2251_;
}
else
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___y_2333_; uint8_t v___y_2334_; 
v___x_2330_ = lean_unsigned_to_nat(1u);
v___x_2331_ = lean_nat_sub(v_snd_2321_, v___x_2330_);
lean_dec(v_snd_2321_);
v___x_2332_ = l_Lean_mkNatLit(v___x_2331_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAdd(v_fst_2320_, v___x_2332_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2333_ = _res.v0;
v___y_2334_ = _res.v1;
}
if (v___y_2334_ == 0)
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___y_2340_; uint8_t v___y_2341_; 
v___x_2335_ = lean_box(0);
lean_inc(v___y_2326_);
v___x_2336_ = l_Lean_mkConst(v___y_2326_, v___x_2335_);
v___x_2337_ = l_Lean_Expr_app___override(v___x_2336_, v___y_2333_);
v___x_2338_ = lean_mk_empty_array_with_capacity(v___x_2330_);
v___x_2339_ = lean_array_push(v___x_2338_, v___x_2337_);
lean_inc(v___y_2324_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___y_2324_, v___x_2339_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2340_ = _res.v0;
v___y_2341_ = _res.v1;
}
if (v___y_2341_ == 0)
{
v_hne_2236_ = v___y_2340_;
goto v___jp_2235_;
}
else
{
uint8_t v_tag_2342_; 
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2342_ = 1;
struct lean_results_1 _res = {v___y_2340_, v_tag_2342_};
return _res;
}
}
else
{
uint8_t v_tag_2343_; 
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2343_ = 1;
struct lean_results_1 _res = {v___y_2333_, v_tag_2343_};
return _res;
}
}
}
}
v___jp_2344_:
{
lean_object* v___x_2345_; lean_object* v_env_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; uint8_t v___x_2349_; 
v___x_2345_ = lean_st_ref_get(v___y_2233_);
v_env_2346_ = lean_ctor_get(v___x_2345_, 0);
lean_inc_ref(v_env_2346_);
lean_dec(v___x_2345_);
v___x_2347_ = lean_st_ref_get(v___y_2233_);
v___x_2348_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_2349_ = l_Lean_Environment_contains(v_env_2346_, v___x_2348_, v___x_2225_);
lean_dec_ref(v_env_2346_);
if (v___x_2349_ == 0)
{
lean_dec(v___x_2347_);
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
goto v___jp_2248_;
}
else
{
lean_object* v_env_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; 
v_env_2350_ = lean_ctor_get(v___x_2347_, 0);
lean_inc_ref(v_env_2350_);
lean_dec(v___x_2347_);
v___x_2351_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__8));
v___x_2352_ = l_Lean_Environment_contains(v_env_2350_, v___x_2351_, v___x_2225_);
lean_dec_ref(v_env_2350_);
if (v___x_2352_ == 0)
{
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
goto v___jp_2248_;
}
else
{
lean_object* v___y_2353_; uint8_t v___y_2354_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_b_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
lean_object* v___y_2355_; uint8_t v___y_2356_; 
{
struct lean_results_1 _res = l_Lean_Meta_evalNat(v_a_2228_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2355_ = _res.v0;
v___y_2356_ = _res.v1;
}
if (v___y_2356_ == 0)
{
uint8_t v___x_2357_; 
v___x_2357_ = lean_nat_dec_lt(v___x_2322_, v_snd_2316_);
if (v___x_2357_ == 0)
{
lean_dec(v___y_2353_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
v___y_2324_ = v___x_2351_;
v___y_2325_ = v___y_2355_;
v___y_2326_ = v___x_2348_;
goto v___jp_2323_;
}
else
{
lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2358_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_2359_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v___y_2353_, v___x_2358_);
lean_dec(v___y_2353_);
if (v___x_2359_ == 0)
{
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
v___y_2324_ = v___x_2351_;
v___y_2325_ = v___y_2355_;
v___y_2326_ = v___x_2348_;
goto v___jp_2323_;
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___y_2363_; uint8_t v___y_2364_; 
lean_dec(v___y_2355_);
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
v___x_2360_ = lean_unsigned_to_nat(1u);
v___x_2361_ = lean_nat_sub(v_snd_2316_, v___x_2360_);
lean_dec(v_snd_2316_);
v___x_2362_ = l_Lean_mkNatLit(v___x_2361_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAdd(v_fst_2315_, v___x_2362_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2363_ = _res.v0;
v___y_2364_ = _res.v1;
}
if (v___y_2364_ == 0)
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__0___closed__9, &l_Lean_Meta_unifyEq_x3f___lam__0___closed__9_once, _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9);
v___x_2366_ = l_Lean_Expr_app___override(v___x_2365_, v___y_2363_);
v_hne_2236_ = v___x_2366_;
goto v___jp_2235_;
}
else
{
uint8_t v_tag_2367_; 
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2367_ = 1;
struct lean_results_1 _res = {v___y_2363_, v_tag_2367_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2368_; 
lean_dec(v___y_2353_);
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2368_ = 1;
struct lean_results_1 _res = {v___y_2355_, v_tag_2368_};
return _res;
}
}
else
{
uint8_t v_tag_2369_; 
lean_dec(v_snd_2321_);
lean_dec(v_fst_2320_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec_ref(v_a_2228_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2369_ = 1;
struct lean_results_1 _res = {v___y_2353_, v_tag_2369_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2384_; uint8_t v_tag_2385_; 
lean_dec(v___y_2317_);
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v___x_2384_ = lean_box(0);
v_tag_2385_ = 0;
struct lean_results_1 _res = {v___x_2384_, v_tag_2385_};
return _res;
}
}
else
{
uint8_t v_tag_2386_; 
lean_dec(v_snd_2316_);
lean_dec(v_fst_2315_);
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2386_ = 1;
struct lean_results_1 _res = {v___y_2317_, v_tag_2386_};
return _res;
}
}
else
{
lean_object* v___x_2387_; uint8_t v_tag_2388_; 
lean_dec(v___y_2312_);
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v___x_2387_ = lean_box(0);
v_tag_2388_ = 0;
struct lean_results_1 _res = {v___x_2387_, v_tag_2388_};
return _res;
}
}
else
{
uint8_t v_tag_2389_; 
lean_dec_ref(v_b_2229_);
lean_dec_ref(v_a_2228_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2389_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2389_};
return _res;
}
}
v___jp_2235_:
{
lean_object* v___y_2237_; uint8_t v___y_2238_; 
lean_inc(v_mvarId_2223_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2223_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2237_ = _res.v0;
v___y_2238_ = _res.v1;
}
if (v___y_2238_ == 0)
{
lean_object* v___x_2239_; lean_object* v___y_2240_; uint8_t v___y_2241_; 
v___x_2239_ = l_Lean_mkFVar(v_eqFVarId_2224_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2237_, v___x_2239_, v_hne_2236_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v___y_2240_ = _res.v0;
v___y_2241_ = _res.v1;
}
if (v___y_2241_ == 0)
{
lean_object* v___y_2242_; uint8_t v___y_2243_; lean_object* v___x_2244_; uint8_t v_tag_2245_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2223_, v___y_2240_, v___y_2231_);
v___y_2242_ = _res.v0;
v___y_2243_ = _res.v1;
}
lean_dec(v___y_2242_);
v___x_2244_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__0));
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
else
{
uint8_t v_tag_2246_; 
lean_dec(v_mvarId_2223_);
v_tag_2246_ = 1;
struct lean_results_1 _res = {v___y_2240_, v_tag_2246_};
return _res;
}
}
else
{
uint8_t v_tag_2247_; 
lean_dec_ref(v_hne_2236_);
lean_dec(v_eqFVarId_2224_);
lean_dec(v_mvarId_2223_);
v_tag_2247_ = 1;
struct lean_results_1 _res = {v___y_2237_, v_tag_2247_};
return _res;
}
}
v___jp_2248_:
{
lean_object* v___x_2249_; uint8_t v_tag_2250_; 
v___x_2249_ = lean_box(0);
v_tag_2250_ = 0;
struct lean_results_1 _res = {v___x_2249_, v_tag_2250_};
return _res;
}
v___jp_2251_:
{
lean_object* v___x_2252_; uint8_t v_tag_2253_; 
v___x_2252_ = lean_box(0);
v_tag_2253_ = 0;
struct lean_results_1 _res = {v___x_2252_, v_tag_2253_};
return _res;
}
v___jp_2257_:
{
lean_object* v___y_2265_; uint8_t v___y_2266_; 
lean_inc(v_mvarId_2223_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2223_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
if (v___y_2266_ == 0)
{
lean_object* v___y_2267_; uint8_t v___y_2268_; 
lean_inc(v___y_2265_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_2265_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2267_ = _res.v0;
v___y_2268_ = _res.v1;
}
if (v___y_2268_ == 0)
{
lean_object* v___y_2269_; uint8_t v___y_2270_; 
lean_inc_ref(v_fst_2259_);
lean_inc_ref(v_fst_2258_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_fst_2258_, v_fst_2259_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2269_ = _res.v0;
v___y_2270_ = _res.v1;
}
if (v___y_2270_ == 0)
{
lean_object* v___y_2271_; uint8_t v___y_2272_; 
lean_inc(v___y_2265_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v___y_2269_, v___y_2265_, v___y_2263_, v___y_2264_);
v___y_2271_ = _res.v0;
v___y_2272_ = _res.v1;
}
if (v___y_2272_ == 0)
{
lean_object* v___y_2273_; uint8_t v___y_2274_; 
lean_inc(v_mvarId_2223_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2223_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
if (v___y_2274_ == 0)
{
lean_object* v___y_2275_; uint8_t v___y_2276_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___y_2271_, v___y_2273_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; lean_object* v___y_2291_; uint8_t v___y_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___y_2295_; uint8_t v___y_2296_; 
v___x_2277_ = lean_box(0);
v___x_2278_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2278_, 0, v___y_2267_);
lean_ctor_set(v___x_2278_, 1, v___x_2277_);
v___x_2279_ = l_Lean_mkConst(v___x_2256_, v___x_2278_);
v___x_2280_ = l_Lean_mkNatLit(v_snd_2260_);
lean_inc_ref(v_a_2226_);
v___x_2281_ = l_Lean_LocalDecl_toExpr(v_a_2226_);
v___x_2282_ = lean_unsigned_to_nat(6u);
v___x_2283_ = lean_mk_empty_array_with_capacity(v___x_2282_);
v___x_2284_ = lean_array_push(v___x_2283_, v___y_2265_);
v___x_2285_ = lean_array_push(v___x_2284_, v_fst_2258_);
v___x_2286_ = lean_array_push(v___x_2285_, v_fst_2259_);
v___x_2287_ = lean_array_push(v___x_2286_, v___x_2280_);
v___x_2288_ = lean_array_push(v___x_2287_, v___x_2281_);
lean_inc(v___y_2275_);
v___x_2289_ = lean_array_push(v___x_2288_, v___y_2275_);
v___x_2290_ = l_Lean_mkAppN(v___x_2279_, v___x_2289_);
lean_dec_ref(v___x_2289_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2223_, v___x_2290_, v___y_2262_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
lean_dec(v___y_2291_);
v___x_2293_ = l_Lean_Expr_mvarId_x21(v___y_2275_);
lean_dec(v___y_2275_);
v___x_2294_ = l_Lean_LocalDecl_fvarId(v_a_2226_);
lean_dec_ref(v_a_2226_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClear(v___x_2293_, v___x_2294_, v___y_2261_, v___y_2262_, v___y_2263_, v___y_2264_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; uint8_t v_tag_2301_; 
v___x_2297_ = lean_unsigned_to_nat(1u);
v___x_2298_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2298_, 0, v___y_2295_);
lean_ctor_set(v___x_2298_, 1, v_subst_2227_);
lean_ctor_set(v___x_2298_, 2, v___x_2297_);
v___x_2299_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2299_, 0, v___x_2298_);
v___x_2300_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2300_, 0, v___x_2299_);
v_tag_2301_ = 0;
struct lean_results_1 _res = {v___x_2300_, v_tag_2301_};
return _res;
}
else
{
uint8_t v_tag_2302_; 
lean_dec(v_subst_2227_);
v_tag_2302_ = 1;
struct lean_results_1 _res = {v___y_2295_, v_tag_2302_};
return _res;
}
}
else
{
uint8_t v_tag_2303_; 
lean_dec(v___y_2267_);
lean_dec(v___y_2265_);
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2303_ = 1;
struct lean_results_1 _res = {v___y_2275_, v_tag_2303_};
return _res;
}
}
else
{
uint8_t v_tag_2304_; 
lean_dec(v___y_2271_);
lean_dec(v___y_2267_);
lean_dec(v___y_2265_);
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2304_ = 1;
struct lean_results_1 _res = {v___y_2273_, v_tag_2304_};
return _res;
}
}
else
{
uint8_t v_tag_2305_; 
lean_dec(v___y_2267_);
lean_dec(v___y_2265_);
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2305_ = 1;
struct lean_results_1 _res = {v___y_2271_, v_tag_2305_};
return _res;
}
}
else
{
uint8_t v_tag_2306_; 
lean_dec(v___y_2267_);
lean_dec(v___y_2265_);
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v___y_2269_, v_tag_2306_};
return _res;
}
}
else
{
uint8_t v_tag_2307_; 
lean_dec(v___y_2265_);
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2307_ = 1;
struct lean_results_1 _res = {v___y_2267_, v_tag_2307_};
return _res;
}
}
else
{
uint8_t v_tag_2308_; 
lean_dec(v_snd_2260_);
lean_dec_ref(v_fst_2259_);
lean_dec_ref(v_fst_2258_);
lean_dec(v_subst_2227_);
lean_dec_ref(v_a_2226_);
lean_dec(v_mvarId_2223_);
v_tag_2308_ = 1;
struct lean_results_1 _res = {v___y_2265_, v_tag_2308_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___boxed(lean_object* v_mvarId_2390_, lean_object* v_eqFVarId_2391_, lean_object* v___x_2392_, lean_object* v_a_2393_, lean_object* v_subst_2394_, lean_object* v_a_2395_, lean_object* v_b_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_){
_start:
{
uint8_t v___x_10178__boxed_2402_; lean_object* v_res_2403_; 
v___x_10178__boxed_2402_ = lean_unbox(v___x_2392_);
{
struct lean_results_1 _res = l_Lean_Meta_unifyEq_x3f___lam__0(v_mvarId_2390_, v_eqFVarId_2391_, v___x_10178__boxed_2402_, v_a_2393_, v_subst_2394_, v_a_2395_, v_b_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_);
v_res_2403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2403_, 0, _res.v0);
}
lean_dec(v___y_2400_);
lean_dec_ref(v___y_2399_);
lean_dec(v___y_2398_);
lean_dec_ref(v___y_2397_);
return v_res_2403_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2407_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__1));
v___x_2408_ = l_Lean_stringToMessageData(v___x_2407_);
return v___x_2408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f___lam__1(lean_object* v_eqFVarId_2409_, lean_object* v_mvarId_2410_, lean_object* v_subst_2411_, lean_object* v_acyclic_2412_, lean_object* v_caseName_x3f_2413_, uint8_t v_invertBijections_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_){
_start:
{
lean_object* v___y_2420_; uint8_t v___y_2421_; 
lean_inc(v_eqFVarId_2409_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_eqFVarId_2409_, v___y_2415_, v___y_2417_, v___y_2418_);
v___y_2420_ = _res.v0;
v___y_2421_ = _res.v1;
}
if (v___y_2421_ == 0)
{
lean_object* v___x_2422_; uint8_t v___x_2423_; 
v___x_2422_ = l_Lean_LocalDecl_type(v___y_2420_);
v___x_2423_ = l_Lean_Expr_isHEq(v___x_2422_);
if (v___x_2423_ == 0)
{
lean_object* v___x_2424_; lean_object* v___x_2425_; uint8_t v___x_2426_; 
v___x_2424_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__0));
v___x_2425_ = lean_unsigned_to_nat(3u);
v___x_2426_ = l_Lean_Expr_isAppOfArity(v___x_2422_, v___x_2424_, v___x_2425_);
if (v___x_2426_ == 0)
{
lean_object* v___x_2427_; lean_object* v___x_2428_; lean_object* v___x_2429_; 
lean_dec(v___y_2420_);
lean_dec(v_caseName_x3f_2413_);
lean_dec_ref(v_acyclic_2412_);
lean_dec(v_subst_2411_);
lean_dec(v_mvarId_2410_);
lean_dec(v_eqFVarId_2409_);
v___x_2427_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__1___closed__2, &l_Lean_Meta_unifyEq_x3f___lam__1___closed__2_once, _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2);
v___x_2428_ = l_Lean_indentExpr(v___x_2422_);
v___x_2429_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2429_, 0, v___x_2427_);
lean_ctor_set(v___x_2429_, 1, v___x_2428_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_2429_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
}
else
{
lean_object* v___x_2432_; lean_object* v___f_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; lean_object* v___y_2441_; uint8_t v___y_2442_; 
v___x_2432_ = lean_box(v___x_2426_);
lean_inc(v_subst_2411_);
lean_inc(v___y_2420_);
lean_inc(v_eqFVarId_2409_);
lean_inc(v_mvarId_2410_);
v___f_2433_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__0___boxed), 12, 5);
lean_closure_set(v___f_2433_, 0, v_mvarId_2410_);
lean_closure_set(v___f_2433_, 1, v_eqFVarId_2409_);
lean_closure_set(v___f_2433_, 2, v___x_2432_);
lean_closure_set(v___f_2433_, 3, v___y_2420_);
lean_closure_set(v___f_2433_, 4, v_subst_2411_);
v___x_2434_ = l_Lean_Expr_appFn_x21(v___x_2422_);
v___x_2435_ = l_Lean_Expr_appFn_x21(v___x_2434_);
v___x_2436_ = l_Lean_Expr_appArg_x21(v___x_2435_);
lean_dec_ref(v___x_2435_);
v___x_2437_ = l_Lean_Expr_appArg_x21(v___x_2434_);
lean_dec_ref(v___x_2434_);
v___x_2438_ = l_Lean_Expr_appArg_x21(v___x_2422_);
lean_dec_ref(v___x_2422_);
lean_inc_ref(v___x_2437_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_2437_, v___y_2416_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
lean_inc_ref(v___x_2438_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_2438_, v___y_2416_);
v___y_2441_ = _res.v0;
v___y_2442_ = _res.v1;
}
if (lean_obj_tag(v___y_2439_) == 1)
{
lean_dec_ref(v___x_2436_);
lean_dec_ref(v___f_2433_);
lean_dec(v_caseName_x3f_2413_);
if (lean_obj_tag(v___y_2441_) == 1)
{
lean_object* v_fvarId_2443_; lean_object* v_fvarId_2444_; lean_object* v___y_2445_; uint8_t v___y_2446_; 
v_fvarId_2443_ = lean_ctor_get(v___y_2439_, 0);
lean_inc(v_fvarId_2443_);
lean_dec_ref_known(v___y_2439_, 1);
v_fvarId_2444_ = lean_ctor_get(v___y_2441_, 0);
lean_inc(v_fvarId_2444_);
lean_dec_ref_known(v___y_2441_, 1);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_2443_, v___y_2415_, v___y_2417_, v___y_2418_);
v___y_2445_ = _res.v0;
v___y_2446_ = _res.v1;
}
if (v___y_2446_ == 0)
{
lean_object* v___y_2447_; uint8_t v___y_2448_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_fvarId_2444_, v___y_2415_, v___y_2417_, v___y_2418_);
v___y_2447_ = _res.v0;
v___y_2448_ = _res.v1;
}
if (v___y_2448_ == 0)
{
lean_object* v___x_2449_; lean_object* v___x_2450_; uint8_t v___x_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; 
v___x_2449_ = l_Lean_LocalDecl_index(v___y_2445_);
lean_dec(v___y_2445_);
v___x_2450_ = l_Lean_LocalDecl_index(v___y_2447_);
lean_dec(v___y_2447_);
v___x_2451_ = lean_nat_dec_lt(v___x_2449_, v___x_2450_);
lean_dec(v___x_2450_);
lean_dec(v___x_2449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2410_, v_eqFVarId_2409_, v_subst_2411_, v_acyclic_2412_, v___y_2420_, v___x_2437_, v___x_2438_, v___x_2451_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
lean_dec(v___y_2420_);
struct lean_results_1 _res = {v___y_2452_, v___y_2453_};
return _res;
}
else
{
uint8_t v_tag_2454_; 
lean_dec(v___y_2445_);
lean_dec_ref(v___x_2438_);
lean_dec_ref(v___x_2437_);
lean_dec(v___y_2420_);
lean_dec_ref(v_acyclic_2412_);
lean_dec(v_subst_2411_);
lean_dec(v_mvarId_2410_);
lean_dec(v_eqFVarId_2409_);
v_tag_2454_ = 1;
struct lean_results_1 _res = {v___y_2447_, v_tag_2454_};
return _res;
}
}
else
{
uint8_t v_tag_2455_; 
lean_dec(v_fvarId_2444_);
lean_dec_ref(v___x_2438_);
lean_dec_ref(v___x_2437_);
lean_dec(v___y_2420_);
lean_dec_ref(v_acyclic_2412_);
lean_dec(v_subst_2411_);
lean_dec(v_mvarId_2410_);
lean_dec(v_eqFVarId_2409_);
v_tag_2455_ = 1;
struct lean_results_1 _res = {v___y_2445_, v_tag_2455_};
return _res;
}
}
else
{
lean_object* v___y_2456_; uint8_t v___y_2457_; 
lean_dec_ref_known(v___y_2439_, 1);
lean_dec(v___y_2441_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2410_, v_eqFVarId_2409_, v_subst_2411_, v_acyclic_2412_, v___y_2420_, v___x_2437_, v___x_2438_, v___x_2423_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2456_ = _res.v0;
v___y_2457_ = _res.v1;
}
lean_dec(v___y_2420_);
struct lean_results_1 _res = {v___y_2456_, v___y_2457_};
return _res;
}
}
else
{
if (lean_obj_tag(v___y_2441_) == 1)
{
lean_object* v___y_2458_; uint8_t v___y_2459_; 
lean_dec_ref_known(v___y_2441_, 1);
lean_dec(v___y_2439_);
lean_dec_ref(v___x_2436_);
lean_dec_ref(v___f_2433_);
lean_dec(v_caseName_x3f_2413_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2410_, v_eqFVarId_2409_, v_subst_2411_, v_acyclic_2412_, v___y_2420_, v___x_2437_, v___x_2438_, v___x_2426_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2458_ = _res.v0;
v___y_2459_ = _res.v1;
}
lean_dec(v___y_2420_);
struct lean_results_1 _res = {v___y_2458_, v___y_2459_};
return _res;
}
else
{
lean_object* v___y_2460_; uint8_t v___y_2461_; 
lean_dec_ref(v___x_2438_);
lean_dec_ref(v___x_2437_);
lean_dec_ref(v_acyclic_2412_);
lean_inc(v___y_2441_);
lean_inc(v___y_2439_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_2439_, v___y_2441_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2460_ = _res.v0;
v___y_2461_ = _res.v1;
}
if (v___y_2461_ == 0)
{
uint8_t v___x_2462_; 
v___x_2462_ = lean_unbox(v___y_2460_);
lean_dec(v___y_2460_);
if (v___x_2462_ == 0)
{
return l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_2410_, v_eqFVarId_2409_, v_subst_2411_, v_caseName_x3f_2413_, v_invertBijections_2414_, v___y_2420_, v___x_2436_, v___f_2433_, v___y_2439_, v___y_2441_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
}
else
{
lean_object* v___y_2465_; uint8_t v___y_2466_; 
lean_dec(v___y_2441_);
lean_dec(v___y_2439_);
lean_dec_ref(v___x_2436_);
lean_dec_ref(v___f_2433_);
lean_dec(v___y_2420_);
lean_dec(v_caseName_x3f_2413_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_mvarId_2410_, v_eqFVarId_2409_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2465_ = _res.v0;
v___y_2466_ = _res.v1;
}
if (v___y_2466_ == 0)
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; uint8_t v_tag_2470_; 
v___x_2467_ = lean_unsigned_to_nat(0u);
v___x_2468_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2468_, 0, v___y_2465_);
lean_ctor_set(v___x_2468_, 1, v_subst_2411_);
lean_ctor_set(v___x_2468_, 2, v___x_2467_);
v___x_2469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2468_);
v_tag_2470_ = 0;
struct lean_results_1 _res = {v___x_2469_, v_tag_2470_};
return _res;
}
else
{
uint8_t v_tag_2471_; 
lean_dec(v_subst_2411_);
v_tag_2471_ = 1;
struct lean_results_1 _res = {v___y_2465_, v_tag_2471_};
return _res;
}
}
}
else
{
uint8_t v_tag_2472_; 
lean_dec(v___y_2441_);
lean_dec(v___y_2439_);
lean_dec_ref(v___x_2436_);
lean_dec_ref(v___f_2433_);
lean_dec(v___y_2420_);
lean_dec(v_caseName_x3f_2413_);
lean_dec(v_subst_2411_);
lean_dec(v_mvarId_2410_);
lean_dec(v_eqFVarId_2409_);
v_tag_2472_ = 1;
struct lean_results_1 _res = {v___y_2460_, v_tag_2472_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_2473_; uint8_t v___y_2474_; 
lean_dec_ref(v___x_2422_);
lean_dec(v_caseName_x3f_2413_);
lean_dec_ref(v_acyclic_2412_);
lean_dec(v_eqFVarId_2409_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(v_mvarId_2410_, v___y_2420_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v___y_2473_ = _res.v0;
v___y_2474_ = _res.v1;
}
lean_dec(v___y_2420_);
if (v___y_2474_ == 0)
{
lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; uint8_t v_tag_2478_; 
v___x_2475_ = lean_unsigned_to_nat(1u);
v___x_2476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2476_, 0, v___y_2473_);
lean_ctor_set(v___x_2476_, 1, v_subst_2411_);
lean_ctor_set(v___x_2476_, 2, v___x_2475_);
v___x_2477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2476_);
v_tag_2478_ = 0;
struct lean_results_1 _res = {v___x_2477_, v_tag_2478_};
return _res;
}
else
{
uint8_t v_tag_2479_; 
lean_dec(v_subst_2411_);
v_tag_2479_ = 1;
struct lean_results_1 _res = {v___y_2473_, v_tag_2479_};
return _res;
}
}
}
else
{
uint8_t v_tag_2480_; 
lean_dec(v_caseName_x3f_2413_);
lean_dec_ref(v_acyclic_2412_);
lean_dec(v_subst_2411_);
lean_dec(v_mvarId_2410_);
lean_dec(v_eqFVarId_2409_);
v_tag_2480_ = 1;
struct lean_results_1 _res = {v___y_2420_, v_tag_2480_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object* v_eqFVarId_2481_, lean_object* v_mvarId_2482_, lean_object* v_subst_2483_, lean_object* v_acyclic_2484_, lean_object* v_caseName_x3f_2485_, lean_object* v_invertBijections_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_){
_start:
{
uint8_t v_invertBijections_boxed_2492_; lean_object* v_res_2493_; 
v_invertBijections_boxed_2492_ = lean_unbox(v_invertBijections_2486_);
{
struct lean_results_1 _res = l_Lean_Meta_unifyEq_x3f___lam__1(v_eqFVarId_2481_, v_mvarId_2482_, v_subst_2483_, v_acyclic_2484_, v_caseName_x3f_2485_, v_invertBijections_boxed_2492_, v___y_2487_, v___y_2488_, v___y_2489_, v___y_2490_);
v_res_2493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2493_, 0, _res.v0);
}
lean_dec(v___y_2490_);
lean_dec_ref(v___y_2489_);
lean_dec(v___y_2488_);
lean_dec_ref(v___y_2487_);
return v_res_2493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unifyEq_x3f(lean_object* v_mvarId_2494_, lean_object* v_eqFVarId_2495_, lean_object* v_subst_2496_, lean_object* v_acyclic_2497_, lean_object* v_caseName_x3f_2498_, uint8_t v_invertBijections_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_){
_start:
{
lean_object* v___x_2505_; lean_object* v___f_2506_; 
v___x_2505_ = lean_box(v_invertBijections_2499_);
lean_inc(v_mvarId_2494_);
v___f_2506_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__1___boxed), 11, 6);
lean_closure_set(v___f_2506_, 0, v_eqFVarId_2495_);
lean_closure_set(v___f_2506_, 1, v_mvarId_2494_);
lean_closure_set(v___f_2506_, 2, v_subst_2496_);
lean_closure_set(v___f_2506_, 3, v_acyclic_2497_);
lean_closure_set(v___f_2506_, 4, v_caseName_x3f_2498_);
lean_closure_set(v___f_2506_, 5, v___x_2505_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2494_, v___f_2506_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object* v_mvarId_2509_, lean_object* v_eqFVarId_2510_, lean_object* v_subst_2511_, lean_object* v_acyclic_2512_, lean_object* v_caseName_x3f_2513_, lean_object* v_invertBijections_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_){
_start:
{
uint8_t v_invertBijections_boxed_2520_; lean_object* v_res_2521_; 
v_invertBijections_boxed_2520_ = lean_unbox(v_invertBijections_2514_);
{
struct lean_results_1 _res = l_Lean_Meta_unifyEq_x3f(v_mvarId_2509_, v_eqFVarId_2510_, v_subst_2511_, v_acyclic_2512_, v_caseName_x3f_2513_, v_invertBijections_boxed_2520_, v_a_2515_, v_a_2516_, v_a_2517_, v_a_2518_);
v_res_2521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2521_, 0, _res.v0);
}
lean_dec(v_a_2518_);
lean_dec_ref(v_a_2517_);
lean_dec(v_a_2516_);
lean_dec_ref(v_a_2515_);
return v_res_2521_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Injection(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_StringLitProof(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_OneFieldStructure(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_UnifyEq(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Injection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_OneFieldStructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_UnifyEq(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Injection(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_StringLitProof(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_OneFieldStructure(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_UnifyEq(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Injection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_StringLitProof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Internal_Linear(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Char_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_OneFieldStructure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_UnifyEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_UnifyEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_UnifyEq(builtin);
}
#ifdef __cplusplus
}
#endif
