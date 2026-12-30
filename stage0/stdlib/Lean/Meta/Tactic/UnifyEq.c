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
lean_object* l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_evalNat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_substCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_Meta_getCharValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Meta_getFinValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_getUInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Meta_getUInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getUInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* l_Lean_Meta_getInt8Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int8_dec_eq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_getInt16Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int16_dec_eq(uint16_t, uint16_t);
lean_object* l_Lean_Meta_getInt32Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Meta_getInt64Value_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int64_dec_eq(uint64_t, uint64_t);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isLet(lean_object*, uint8_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_collectForwardDeps(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t lean_sarray_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkByteArrayLitNeProof(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkStringLitNeProof___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isConstructorApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_injectionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "z"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__1_value),LEAN_SCALAR_PTR_LITERAL(6, 196, 150, 181, 147, 170, 254, 79)}};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Dependent elimination failed: Failed to solve equation"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nat case `"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_unifyEq_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_unifyEq_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Expected an equality, but found"};
static const lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_unifyEq_x3f___lam__1___closed__1_value;
static lean_once_cell_t l_Lean_Meta_unifyEq_x3f___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(lean_object* v_mvarId_1_, lean_object* v_eqDecl_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v___x_10_; lean_object* v___x_11_; 
v___x_8_ = l_Lean_LocalDecl_fvarId(v_eqDecl_2_);
lean_inc(v___x_8_);
v___x_9_ = l_Lean_mkFVar(v___x_8_);
v___x_10_ = 1;
v___x_11_ = l_Lean_Meta_mkEqOfHEq(v___x_9_, v___x_10_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v_a_12_; lean_object* v___x_13_; 
v_a_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc_n(v_a_12_, 2);
lean_dec_ref_known(v___x_11_, 1);
v___x_13_ = lean_infer_type(v_a_12_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_15_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_13_, 1);
v___x_15_ = lean_whnf(v_a_14_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_15_, 1);
v___x_17_ = l_Lean_LocalDecl_userName(v_eqDecl_2_);
v___x_18_ = l_Lean_MVarId_assert(v_mvarId_1_, v___x_17_, v_a_16_, v_a_12_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_18_) == 0)
{
lean_object* v_a_19_; lean_object* v___x_20_; 
v_a_19_ = lean_ctor_get(v___x_18_, 0);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_18_, 1);
v___x_20_ = l_Lean_MVarId_clear(v_a_19_, v___x_8_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
return v___x_20_;
}
else
{
lean_dec(v___x_8_);
return v___x_18_;
}
}
else
{
lean_object* v_a_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_28_; 
lean_dec(v_a_12_);
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_a_21_ = lean_ctor_get(v___x_15_, 0);
v_isSharedCheck_28_ = !lean_is_exclusive(v___x_15_);
if (v_isSharedCheck_28_ == 0)
{
v___x_23_ = v___x_15_;
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_a_21_);
lean_dec(v___x_15_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_28_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_26_; 
if (v_isShared_24_ == 0)
{
v___x_26_ = v___x_23_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_a_21_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
else
{
lean_object* v_a_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_36_; 
lean_dec(v_a_12_);
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_a_29_ = lean_ctor_get(v___x_13_, 0);
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_13_);
if (v_isSharedCheck_36_ == 0)
{
v___x_31_ = v___x_13_;
v_isShared_32_ = v_isSharedCheck_36_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_a_29_);
lean_dec(v___x_13_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_36_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_34_; 
if (v_isShared_32_ == 0)
{
v___x_34_ = v___x_31_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v_a_29_);
v___x_34_ = v_reuseFailAlloc_35_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
return v___x_34_;
}
}
}
}
else
{
lean_object* v_a_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_44_; 
lean_dec(v___x_8_);
lean_dec(v_mvarId_1_);
v_a_37_ = lean_ctor_get(v___x_11_, 0);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_11_);
if (v_isSharedCheck_44_ == 0)
{
v___x_39_ = v___x_11_;
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_a_37_);
lean_dec(v___x_11_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_42_; 
if (v_isShared_40_ == 0)
{
v___x_42_ = v___x_39_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v_a_37_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27___boxed(lean_object* v_mvarId_45_, lean_object* v_eqDecl_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(v_mvarId_45_, v_eqDecl_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec_ref(v_eqDecl_46_);
return v_res_52_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_unsigned_to_nat(0u);
v___x_54_ = l_Lean_mkNatLit(v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(lean_object* v_e_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_61_; 
lean_inc_ref(v_e_55_);
v___x_61_ = l_Lean_Meta_evalNat(v_e_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
if (lean_ptr_tag(v___x_61_) == 0)
{
lean_object* v_a_62_; lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_80_; 
v_a_62_ = lean_ctor_get(v___x_61_, 0);
v_isSharedCheck_80_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_80_ == 0)
{
v___x_64_ = v___x_61_;
v_isShared_65_ = v_isSharedCheck_80_;
goto v_resetjp_63_;
}
else
{
lean_inc(v_a_62_);
lean_dec(v___x_61_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_80_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
if (!lean_is_scalar(v_a_62_))
{
lean_object* v_val_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_79_; 
lean_dec_ref(v_e_55_);
v_val_67_ = lean_ctor_get(v_a_62_, 0);
v_isSharedCheck_79_ = !lean_is_exclusive(v_a_62_);
if (v_isSharedCheck_79_ == 0)
{
v___x_69_ = v_a_62_;
v_isShared_70_ = v_isSharedCheck_79_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_val_67_);
lean_dec(v_a_62_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_79_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_74_; 
v___x_71_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___closed__0);
v___x_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
lean_ctor_set(v___x_72_, 1, v_val_67_);
if (v_isShared_70_ == 0)
{
lean_ctor_set(v___x_69_, 0, v___x_72_);
v___x_74_ = v___x_69_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_78_; 
v_reuseFailAlloc_78_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_78_, 0, v___x_72_);
v___x_74_ = v_reuseFailAlloc_78_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
lean_object* v___x_76_; 
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 0, v___x_74_);
v___x_76_ = v___x_64_;
goto v_reusejp_75_;
}
else
{
lean_object* v_reuseFailAlloc_77_; 
v_reuseFailAlloc_77_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_77_, 0, v___x_74_);
v___x_76_ = v_reuseFailAlloc_77_;
goto v_reusejp_75_;
}
v_reusejp_75_:
{
return v___x_76_;
}
}
}
}
else
{
lean_object* v___x_66_; 
lean_del_object(v___x_64_);
v___x_66_ = l_Lean_Meta_isOffset_x3f(v_e_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
return v___x_66_;
}
}
}
else
{
lean_object* v_a_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_88_; 
lean_dec_ref(v_e_55_);
v_a_81_ = lean_ctor_get(v___x_61_, 0);
v_isSharedCheck_88_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_88_ == 0)
{
v___x_83_ = v___x_61_;
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_a_81_);
lean_dec(v___x_61_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_88_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_86_; 
if (v_isShared_84_ == 0)
{
v___x_86_ = v___x_83_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v_a_81_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f___boxed(lean_object* v_e_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_e_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(lean_object* v_a_183_, lean_object* v_b_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_Lean_Meta_getNatValue_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_190_) == 0)
{
lean_object* v_a_191_; 
v_a_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc(v_a_191_);
lean_dec_ref_known(v___x_190_, 1);
if (lean_obj_tag(v_a_191_) == 1)
{
lean_object* v_val_192_; lean_object* v___x_193_; 
lean_dec_ref(v_a_183_);
v_val_192_ = lean_ctor_get(v_a_191_, 0);
lean_inc(v_val_192_);
lean_dec_ref_known(v_a_191_, 1);
v___x_193_ = l_Lean_Meta_getNatValue_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
lean_dec_ref(v_b_184_);
if (lean_ptr_tag(v___x_193_) == 0)
{
lean_object* v_a_194_; lean_object* v___x_196_; uint8_t v_isShared_197_; uint8_t v_isSharedCheck_212_; 
v_a_194_ = lean_ctor_get(v___x_193_, 0);
v_isSharedCheck_212_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_212_ == 0)
{
v___x_196_ = v___x_193_;
v_isShared_197_ = v_isSharedCheck_212_;
goto v_resetjp_195_;
}
else
{
lean_inc(v_a_194_);
lean_dec(v___x_193_);
v___x_196_ = lean_box(0);
v_isShared_197_ = v_isSharedCheck_212_;
goto v_resetjp_195_;
}
v_resetjp_195_:
{
if (lean_obj_tag(v_a_194_) == 1)
{
lean_object* v_val_198_; uint8_t v___x_199_; 
v_val_198_ = lean_ctor_get(v_a_194_, 0);
lean_inc(v_val_198_);
lean_dec_ref_known(v_a_194_, 1);
v___x_199_ = lean_nat_dec_eq(v_val_192_, v_val_198_);
lean_dec(v_val_198_);
lean_dec(v_val_192_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; lean_object* v___x_202_; 
v___x_200_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__3));
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 0, v___x_200_);
v___x_202_ = v___x_196_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_200_);
v___x_202_ = v_reuseFailAlloc_203_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
return v___x_202_;
}
}
else
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 0, v___x_204_);
v___x_206_ = v___x_196_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v___x_204_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
}
else
{
lean_object* v___x_208_; lean_object* v___x_210_; 
lean_dec(v_a_194_);
lean_dec(v_val_192_);
v___x_208_ = lean_box(0);
if (v_isShared_197_ == 0)
{
lean_ctor_set(v___x_196_, 0, v___x_208_);
v___x_210_ = v___x_196_;
goto v_reusejp_209_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v___x_208_);
v___x_210_ = v_reuseFailAlloc_211_;
goto v_reusejp_209_;
}
v_reusejp_209_:
{
return v___x_210_;
}
}
}
}
else
{
lean_object* v_a_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_220_; 
lean_dec(v_val_192_);
v_a_213_ = lean_ctor_get(v___x_193_, 0);
v_isSharedCheck_220_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_220_ == 0)
{
v___x_215_ = v___x_193_;
v_isShared_216_ = v_isSharedCheck_220_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_a_213_);
lean_dec(v___x_193_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_220_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
lean_object* v___x_218_; 
if (v_isShared_216_ == 0)
{
v___x_218_ = v___x_215_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v_a_213_);
v___x_218_ = v_reuseFailAlloc_219_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
return v___x_218_;
}
}
}
}
else
{
lean_object* v___x_221_; 
lean_dec(v_a_191_);
lean_inc_ref(v_a_183_);
v___x_221_ = l_Lean_Meta_getIntValue_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_221_) == 0)
{
lean_object* v_a_222_; 
v_a_222_ = lean_ctor_get(v___x_221_, 0);
lean_inc(v_a_222_);
lean_dec_ref_known(v___x_221_, 1);
if (lean_obj_tag(v_a_222_) == 1)
{
lean_object* v_val_223_; lean_object* v___x_224_; 
lean_dec_ref(v_a_183_);
v_val_223_ = lean_ctor_get(v_a_222_, 0);
lean_inc(v_val_223_);
lean_dec_ref_known(v_a_222_, 1);
v___x_224_ = l_Lean_Meta_getIntValue_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_224_) == 0)
{
lean_object* v_a_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_250_; 
v_a_225_ = lean_ctor_get(v___x_224_, 0);
v_isSharedCheck_250_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_250_ == 0)
{
v___x_227_ = v___x_224_;
v_isShared_228_ = v_isSharedCheck_250_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_a_225_);
lean_dec(v___x_224_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_250_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
if (lean_obj_tag(v_a_225_) == 1)
{
lean_object* v_val_229_; uint8_t v___x_230_; 
v_val_229_ = lean_ctor_get(v_a_225_, 0);
lean_inc(v_val_229_);
lean_dec_ref_known(v_a_225_, 1);
v___x_230_ = lean_int_dec_eq(v_val_223_, v_val_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_231_ = l_Int_toNat(v_val_223_);
lean_dec(v_val_223_);
v___x_232_ = l_Int_toNat(v_val_229_);
lean_dec(v_val_229_);
v___x_233_ = lean_nat_dec_eq(v___x_231_, v___x_232_);
lean_dec(v___x_232_);
lean_dec(v___x_231_);
if (v___x_233_ == 0)
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__7));
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_234_);
v___x_236_ = v___x_227_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_234_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
else
{
lean_object* v___x_238_; lean_object* v___x_240_; 
v___x_238_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__10));
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_238_);
v___x_240_ = v___x_227_;
goto v_reusejp_239_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_238_);
v___x_240_ = v_reuseFailAlloc_241_;
goto v_reusejp_239_;
}
v_reusejp_239_:
{
return v___x_240_;
}
}
}
else
{
lean_object* v___x_242_; lean_object* v___x_244_; 
lean_dec(v_val_229_);
lean_dec(v_val_223_);
v___x_242_ = lean_box(0);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_242_);
v___x_244_ = v___x_227_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
else
{
lean_object* v___x_246_; lean_object* v___x_248_; 
lean_dec(v_a_225_);
lean_dec(v_val_223_);
v___x_246_ = lean_box(0);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 0, v___x_246_);
v___x_248_ = v___x_227_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v___x_246_);
v___x_248_ = v_reuseFailAlloc_249_;
goto v_reusejp_247_;
}
v_reusejp_247_:
{
return v___x_248_;
}
}
}
}
else
{
lean_object* v_a_251_; lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_258_; 
lean_dec(v_val_223_);
v_a_251_ = lean_ctor_get(v___x_224_, 0);
v_isSharedCheck_258_ = !lean_is_exclusive(v___x_224_);
if (v_isSharedCheck_258_ == 0)
{
v___x_253_ = v___x_224_;
v_isShared_254_ = v_isSharedCheck_258_;
goto v_resetjp_252_;
}
else
{
lean_inc(v_a_251_);
lean_dec(v___x_224_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_258_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_256_; 
if (v_isShared_254_ == 0)
{
v___x_256_ = v___x_253_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_257_; 
v_reuseFailAlloc_257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_257_, 0, v_a_251_);
v___x_256_ = v_reuseFailAlloc_257_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
return v___x_256_;
}
}
}
}
else
{
lean_object* v___x_259_; 
lean_dec(v_a_222_);
lean_inc_ref(v_a_183_);
v___x_259_ = l_Lean_Meta_getCharValue_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_259_) == 0)
{
lean_object* v_a_260_; 
v_a_260_ = lean_ctor_get(v___x_259_, 0);
lean_inc(v_a_260_);
lean_dec_ref_known(v___x_259_, 1);
if (lean_obj_tag(v_a_260_) == 1)
{
lean_object* v_val_261_; lean_object* v___x_262_; 
lean_dec_ref(v_a_183_);
v_val_261_ = lean_ctor_get(v_a_260_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v_a_260_, 1);
v___x_262_ = l_Lean_Meta_getCharValue_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_262_) == 0)
{
lean_object* v_a_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_283_; 
v_a_263_ = lean_ctor_get(v___x_262_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_283_ == 0)
{
v___x_265_ = v___x_262_;
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_a_263_);
lean_dec(v___x_262_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_283_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
if (lean_obj_tag(v_a_263_) == 1)
{
lean_object* v_val_267_; uint32_t v___x_268_; uint32_t v___x_269_; uint8_t v___x_270_; 
v_val_267_ = lean_ctor_get(v_a_263_, 0);
lean_inc(v_val_267_);
lean_dec_ref_known(v_a_263_, 1);
v___x_268_ = lean_unbox_uint32(v_val_261_);
lean_dec(v_val_261_);
v___x_269_ = lean_unbox_uint32(v_val_267_);
lean_dec(v_val_267_);
v___x_270_ = lean_uint32_dec_eq(v___x_268_, v___x_269_);
if (v___x_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__13));
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_271_);
v___x_273_ = v___x_265_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_271_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
else
{
lean_object* v___x_275_; lean_object* v___x_277_; 
v___x_275_ = lean_box(0);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_275_);
v___x_277_ = v___x_265_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v___x_275_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
else
{
lean_object* v___x_279_; lean_object* v___x_281_; 
lean_dec(v_a_263_);
lean_dec(v_val_261_);
v___x_279_ = lean_box(0);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_279_);
v___x_281_ = v___x_265_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v___x_279_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
else
{
lean_object* v_a_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_291_; 
lean_dec(v_val_261_);
v_a_284_ = lean_ctor_get(v___x_262_, 0);
v_isSharedCheck_291_ = !lean_is_exclusive(v___x_262_);
if (v_isSharedCheck_291_ == 0)
{
v___x_286_ = v___x_262_;
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_a_284_);
lean_dec(v___x_262_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_291_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_289_; 
if (v_isShared_287_ == 0)
{
v___x_289_ = v___x_286_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v_a_284_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
}
else
{
lean_object* v___x_292_; 
lean_dec(v_a_260_);
lean_inc_ref(v_a_183_);
v___x_292_ = l_Lean_Meta_getFinValue_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_292_) == 0)
{
lean_object* v_a_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_717_; 
v_a_293_ = lean_ctor_get(v___x_292_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_717_ == 0)
{
v___x_295_ = v___x_292_;
v_isShared_296_ = v_isSharedCheck_717_;
goto v_resetjp_294_;
}
else
{
lean_inc(v_a_293_);
lean_dec(v___x_292_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_717_;
goto v_resetjp_294_;
}
v_resetjp_294_:
{
if (lean_obj_tag(v_a_293_) == 1)
{
lean_object* v_val_297_; lean_object* v_fst_298_; lean_object* v_snd_299_; lean_object* v___x_300_; 
lean_dec_ref(v_a_183_);
v_val_297_ = lean_ctor_get(v_a_293_, 0);
lean_inc(v_val_297_);
lean_dec_ref_known(v_a_293_, 1);
v_fst_298_ = lean_ctor_get(v_val_297_, 0);
lean_inc(v_fst_298_);
v_snd_299_ = lean_ctor_get(v_val_297_, 1);
lean_inc(v_snd_299_);
lean_dec(v_val_297_);
v___x_300_ = l_Lean_Meta_getFinValue_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_object* v_a_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_323_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
v_isSharedCheck_323_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_323_ == 0)
{
v___x_303_ = v___x_300_;
v_isShared_304_ = v_isSharedCheck_323_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_a_301_);
lean_dec(v___x_300_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_323_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
if (lean_obj_tag(v_a_301_) == 1)
{
lean_object* v_val_310_; lean_object* v_fst_311_; lean_object* v_snd_312_; uint8_t v___x_313_; 
v_val_310_ = lean_ctor_get(v_a_301_, 0);
lean_inc(v_val_310_);
lean_dec_ref_known(v_a_301_, 1);
v_fst_311_ = lean_ctor_get(v_val_310_, 0);
lean_inc(v_fst_311_);
v_snd_312_ = lean_ctor_get(v_val_310_, 1);
lean_inc(v_snd_312_);
lean_dec(v_val_310_);
v___x_313_ = lean_nat_dec_eq(v_fst_298_, v_fst_311_);
lean_dec(v_fst_311_);
lean_dec(v_fst_298_);
if (v___x_313_ == 0)
{
lean_dec(v_snd_312_);
lean_dec(v_snd_299_);
lean_del_object(v___x_295_);
goto v___jp_305_;
}
else
{
uint8_t v___x_314_; 
v___x_314_ = lean_nat_dec_eq(v_snd_299_, v_snd_312_);
lean_dec(v_snd_312_);
lean_dec(v_snd_299_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; lean_object* v___x_317_; 
lean_del_object(v___x_303_);
v___x_315_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__17));
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 0, v___x_315_);
v___x_317_ = v___x_295_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_315_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
else
{
lean_del_object(v___x_295_);
goto v___jp_305_;
}
}
}
else
{
lean_object* v___x_319_; lean_object* v___x_321_; 
lean_del_object(v___x_303_);
lean_dec(v_a_301_);
lean_dec(v_snd_299_);
lean_dec(v_fst_298_);
v___x_319_ = lean_box(0);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 0, v___x_319_);
v___x_321_ = v___x_295_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_319_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
v___jp_305_:
{
lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_306_ = lean_box(0);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v___x_306_);
v___x_308_ = v___x_303_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
}
}
else
{
lean_object* v_a_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_331_; 
lean_dec(v_snd_299_);
lean_dec(v_fst_298_);
lean_del_object(v___x_295_);
v_a_324_ = lean_ctor_get(v___x_300_, 0);
v_isSharedCheck_331_ = !lean_is_exclusive(v___x_300_);
if (v_isSharedCheck_331_ == 0)
{
v___x_326_ = v___x_300_;
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_a_324_);
lean_dec(v___x_300_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_331_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
lean_object* v___x_329_; 
if (v_isShared_327_ == 0)
{
v___x_329_ = v___x_326_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_a_324_);
v___x_329_ = v_reuseFailAlloc_330_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
return v___x_329_;
}
}
}
}
else
{
lean_object* v___x_332_; 
lean_del_object(v___x_295_);
lean_dec(v_a_293_);
lean_inc_ref(v_a_183_);
v___x_332_ = l_Lean_Meta_getBitVecValue_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_708_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_708_ == 0)
{
v___x_335_ = v___x_332_;
v_isShared_336_ = v_isSharedCheck_708_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_a_333_);
lean_dec(v___x_332_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_708_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
if (lean_obj_tag(v_a_333_) == 1)
{
lean_object* v_val_337_; lean_object* v_fst_338_; lean_object* v_snd_339_; lean_object* v___x_340_; 
lean_dec_ref(v_a_183_);
v_val_337_ = lean_ctor_get(v_a_333_, 0);
lean_inc(v_val_337_);
lean_dec_ref_known(v_a_333_, 1);
v_fst_338_ = lean_ctor_get(v_val_337_, 0);
lean_inc(v_fst_338_);
v_snd_339_ = lean_ctor_get(v_val_337_, 1);
lean_inc(v_snd_339_);
lean_dec(v_val_337_);
v___x_340_ = l_Lean_Meta_getBitVecValue_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_340_) == 0)
{
lean_object* v_a_341_; lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_363_; 
v_a_341_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_363_ == 0)
{
v___x_343_ = v___x_340_;
v_isShared_344_ = v_isSharedCheck_363_;
goto v_resetjp_342_;
}
else
{
lean_inc(v_a_341_);
lean_dec(v___x_340_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_363_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
if (lean_obj_tag(v_a_341_) == 1)
{
lean_object* v_val_350_; lean_object* v_fst_351_; lean_object* v_snd_352_; uint8_t v___x_353_; 
v_val_350_ = lean_ctor_get(v_a_341_, 0);
lean_inc(v_val_350_);
lean_dec_ref_known(v_a_341_, 1);
v_fst_351_ = lean_ctor_get(v_val_350_, 0);
lean_inc(v_fst_351_);
v_snd_352_ = lean_ctor_get(v_val_350_, 1);
lean_inc(v_snd_352_);
lean_dec(v_val_350_);
v___x_353_ = lean_nat_dec_eq(v_fst_338_, v_fst_351_);
lean_dec(v_fst_351_);
lean_dec(v_fst_338_);
if (v___x_353_ == 0)
{
lean_dec(v_snd_352_);
lean_dec(v_snd_339_);
lean_del_object(v___x_335_);
goto v___jp_345_;
}
else
{
uint8_t v___x_354_; 
v___x_354_ = lean_nat_dec_eq(v_snd_339_, v_snd_352_);
lean_dec(v_snd_352_);
lean_dec(v_snd_339_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; lean_object* v___x_357_; 
lean_del_object(v___x_343_);
v___x_355_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__20));
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 0, v___x_355_);
v___x_357_ = v___x_335_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
else
{
lean_del_object(v___x_335_);
goto v___jp_345_;
}
}
}
else
{
lean_object* v___x_359_; lean_object* v___x_361_; 
lean_del_object(v___x_343_);
lean_dec(v_a_341_);
lean_dec(v_snd_339_);
lean_dec(v_fst_338_);
v___x_359_ = lean_box(0);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 0, v___x_359_);
v___x_361_ = v___x_335_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
v___jp_345_:
{
lean_object* v___x_346_; lean_object* v___x_348_; 
v___x_346_ = lean_box(0);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 0, v___x_346_);
v___x_348_ = v___x_343_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
}
}
else
{
lean_object* v_a_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_371_; 
lean_dec(v_snd_339_);
lean_dec(v_fst_338_);
lean_del_object(v___x_335_);
v_a_364_ = lean_ctor_get(v___x_340_, 0);
v_isSharedCheck_371_ = !lean_is_exclusive(v___x_340_);
if (v_isSharedCheck_371_ == 0)
{
v___x_366_ = v___x_340_;
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_a_364_);
lean_dec(v___x_340_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_371_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
lean_object* v___x_369_; 
if (v_isShared_367_ == 0)
{
v___x_369_ = v___x_366_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_a_364_);
v___x_369_ = v_reuseFailAlloc_370_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
return v___x_369_;
}
}
}
}
else
{
lean_object* v___x_372_; 
lean_del_object(v___x_335_);
lean_dec(v_a_333_);
lean_inc_ref(v_a_183_);
v___x_372_ = l_Lean_Meta_getUInt8Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_372_) == 0)
{
lean_object* v_a_373_; 
v_a_373_ = lean_ctor_get(v___x_372_, 0);
lean_inc(v_a_373_);
lean_dec_ref_known(v___x_372_, 1);
if (lean_obj_tag(v_a_373_) == 1)
{
lean_object* v_val_374_; lean_object* v___x_375_; 
lean_dec_ref(v_a_183_);
v_val_374_ = lean_ctor_get(v_a_373_, 0);
lean_inc(v_val_374_);
lean_dec_ref_known(v_a_373_, 1);
v___x_375_ = l_Lean_Meta_getUInt8Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_396_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_396_ == 0)
{
v___x_378_ = v___x_375_;
v_isShared_379_ = v_isSharedCheck_396_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_a_376_);
lean_dec(v___x_375_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_396_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
if (lean_obj_tag(v_a_376_) == 1)
{
lean_object* v_val_380_; uint8_t v___x_381_; uint8_t v___x_382_; uint8_t v___x_383_; 
v_val_380_ = lean_ctor_get(v_a_376_, 0);
lean_inc(v_val_380_);
lean_dec_ref_known(v_a_376_, 1);
v___x_381_ = lean_unbox(v_val_374_);
lean_dec(v_val_374_);
v___x_382_ = lean_unbox(v_val_380_);
lean_dec(v_val_380_);
v___x_383_ = lean_uint8_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_386_; 
v___x_384_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__23));
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v___x_384_);
v___x_386_ = v___x_378_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_384_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
else
{
lean_object* v___x_388_; lean_object* v___x_390_; 
v___x_388_ = lean_box(0);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v___x_388_);
v___x_390_ = v___x_378_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_388_);
v___x_390_ = v_reuseFailAlloc_391_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
return v___x_390_;
}
}
}
else
{
lean_object* v___x_392_; lean_object* v___x_394_; 
lean_dec(v_a_376_);
lean_dec(v_val_374_);
v___x_392_ = lean_box(0);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v___x_392_);
v___x_394_ = v___x_378_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_392_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
return v___x_394_;
}
}
}
}
else
{
lean_object* v_a_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_404_; 
lean_dec(v_val_374_);
v_a_397_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_404_ == 0)
{
v___x_399_ = v___x_375_;
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_a_397_);
lean_dec(v___x_375_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_404_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_402_; 
if (v_isShared_400_ == 0)
{
v___x_402_ = v___x_399_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_a_397_);
v___x_402_ = v_reuseFailAlloc_403_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
return v___x_402_;
}
}
}
}
else
{
lean_object* v___x_405_; 
lean_dec(v_a_373_);
lean_inc_ref(v_a_183_);
v___x_405_ = l_Lean_Meta_getUInt16Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_405_) == 0)
{
lean_object* v_a_406_; 
v_a_406_ = lean_ctor_get(v___x_405_, 0);
lean_inc(v_a_406_);
lean_dec_ref_known(v___x_405_, 1);
if (lean_obj_tag(v_a_406_) == 1)
{
lean_object* v_val_407_; lean_object* v___x_408_; 
lean_dec_ref(v_a_183_);
v_val_407_ = lean_ctor_get(v_a_406_, 0);
lean_inc(v_val_407_);
lean_dec_ref_known(v_a_406_, 1);
v___x_408_ = l_Lean_Meta_getUInt16Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_408_) == 0)
{
lean_object* v_a_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_429_; 
v_a_409_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_429_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_429_ == 0)
{
v___x_411_ = v___x_408_;
v_isShared_412_ = v_isSharedCheck_429_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_a_409_);
lean_dec(v___x_408_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_429_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
if (lean_obj_tag(v_a_409_) == 1)
{
lean_object* v_val_413_; uint16_t v___x_414_; uint16_t v___x_415_; uint8_t v___x_416_; 
v_val_413_ = lean_ctor_get(v_a_409_, 0);
lean_inc(v_val_413_);
lean_dec_ref_known(v_a_409_, 1);
v___x_414_ = lean_unbox(v_val_407_);
lean_dec(v_val_407_);
v___x_415_ = lean_unbox(v_val_413_);
lean_dec(v_val_413_);
v___x_416_ = lean_uint16_dec_eq(v___x_414_, v___x_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_419_; 
v___x_417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__26));
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v___x_417_);
v___x_419_ = v___x_411_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v___x_417_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
else
{
lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_421_ = lean_box(0);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v___x_421_);
v___x_423_ = v___x_411_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
else
{
lean_object* v___x_425_; lean_object* v___x_427_; 
lean_dec(v_a_409_);
lean_dec(v_val_407_);
v___x_425_ = lean_box(0);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v___x_425_);
v___x_427_ = v___x_411_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_428_; 
v_reuseFailAlloc_428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_428_, 0, v___x_425_);
v___x_427_ = v_reuseFailAlloc_428_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
return v___x_427_;
}
}
}
}
else
{
lean_object* v_a_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_437_; 
lean_dec(v_val_407_);
v_a_430_ = lean_ctor_get(v___x_408_, 0);
v_isSharedCheck_437_ = !lean_is_exclusive(v___x_408_);
if (v_isSharedCheck_437_ == 0)
{
v___x_432_ = v___x_408_;
v_isShared_433_ = v_isSharedCheck_437_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_a_430_);
lean_dec(v___x_408_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_437_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v___x_435_; 
if (v_isShared_433_ == 0)
{
v___x_435_ = v___x_432_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_a_430_);
v___x_435_ = v_reuseFailAlloc_436_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
return v___x_435_;
}
}
}
}
else
{
lean_object* v___x_438_; 
lean_dec(v_a_406_);
lean_inc_ref(v_a_183_);
v___x_438_ = l_Lean_Meta_getUInt32Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
lean_dec_ref_known(v___x_438_, 1);
if (lean_obj_tag(v_a_439_) == 1)
{
lean_object* v_val_440_; lean_object* v___x_441_; 
lean_dec_ref(v_a_183_);
v_val_440_ = lean_ctor_get(v_a_439_, 0);
lean_inc(v_val_440_);
lean_dec_ref_known(v_a_439_, 1);
v___x_441_ = l_Lean_Meta_getUInt32Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_441_) == 0)
{
lean_object* v_a_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_462_; 
v_a_442_ = lean_ctor_get(v___x_441_, 0);
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_441_);
if (v_isSharedCheck_462_ == 0)
{
v___x_444_ = v___x_441_;
v_isShared_445_ = v_isSharedCheck_462_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_a_442_);
lean_dec(v___x_441_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_462_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
if (lean_obj_tag(v_a_442_) == 1)
{
lean_object* v_val_446_; uint32_t v___x_447_; uint32_t v___x_448_; uint8_t v___x_449_; 
v_val_446_ = lean_ctor_get(v_a_442_, 0);
lean_inc(v_val_446_);
lean_dec_ref_known(v_a_442_, 1);
v___x_447_ = lean_unbox_uint32(v_val_440_);
lean_dec(v_val_440_);
v___x_448_ = lean_unbox_uint32(v_val_446_);
lean_dec(v_val_446_);
v___x_449_ = lean_uint32_dec_eq(v___x_447_, v___x_448_);
if (v___x_449_ == 0)
{
lean_object* v___x_450_; lean_object* v___x_452_; 
v___x_450_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__29));
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___x_450_);
v___x_452_ = v___x_444_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_453_; 
v_reuseFailAlloc_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_453_, 0, v___x_450_);
v___x_452_ = v_reuseFailAlloc_453_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
return v___x_452_;
}
}
else
{
lean_object* v___x_454_; lean_object* v___x_456_; 
v___x_454_ = lean_box(0);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___x_454_);
v___x_456_ = v___x_444_;
goto v_reusejp_455_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_454_);
v___x_456_ = v_reuseFailAlloc_457_;
goto v_reusejp_455_;
}
v_reusejp_455_:
{
return v___x_456_;
}
}
}
else
{
lean_object* v___x_458_; lean_object* v___x_460_; 
lean_dec(v_a_442_);
lean_dec(v_val_440_);
v___x_458_ = lean_box(0);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___x_458_);
v___x_460_ = v___x_444_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
}
}
else
{
lean_object* v_a_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_470_; 
lean_dec(v_val_440_);
v_a_463_ = lean_ctor_get(v___x_441_, 0);
v_isSharedCheck_470_ = !lean_is_exclusive(v___x_441_);
if (v_isSharedCheck_470_ == 0)
{
v___x_465_ = v___x_441_;
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_a_463_);
lean_dec(v___x_441_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_470_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_468_; 
if (v_isShared_466_ == 0)
{
v___x_468_ = v___x_465_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_469_; 
v_reuseFailAlloc_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_469_, 0, v_a_463_);
v___x_468_ = v_reuseFailAlloc_469_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
return v___x_468_;
}
}
}
}
else
{
lean_object* v___x_471_; 
lean_dec(v_a_439_);
lean_inc_ref(v_a_183_);
v___x_471_ = l_Lean_Meta_getUInt64Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_471_) == 0)
{
lean_object* v_a_472_; 
v_a_472_ = lean_ctor_get(v___x_471_, 0);
lean_inc(v_a_472_);
lean_dec_ref_known(v___x_471_, 1);
if (lean_obj_tag(v_a_472_) == 1)
{
lean_object* v_val_473_; lean_object* v___x_474_; 
lean_dec_ref(v_a_183_);
v_val_473_ = lean_ctor_get(v_a_472_, 0);
lean_inc(v_val_473_);
lean_dec_ref_known(v_a_472_, 1);
v___x_474_ = l_Lean_Meta_getUInt64Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_495_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_495_ == 0)
{
v___x_477_ = v___x_474_;
v_isShared_478_ = v_isSharedCheck_495_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_a_475_);
lean_dec(v___x_474_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_495_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
if (lean_obj_tag(v_a_475_) == 1)
{
lean_object* v_val_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint8_t v___x_482_; 
v_val_479_ = lean_ctor_get(v_a_475_, 0);
lean_inc(v_val_479_);
lean_dec_ref_known(v_a_475_, 1);
v___x_480_ = lean_unbox_uint64(v_val_473_);
lean_dec(v_val_473_);
v___x_481_ = lean_unbox_uint64(v_val_479_);
lean_dec(v_val_479_);
v___x_482_ = lean_uint64_dec_eq(v___x_480_, v___x_481_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; lean_object* v___x_485_; 
v___x_483_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__32));
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_483_);
v___x_485_ = v___x_477_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v___x_483_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
else
{
lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_487_ = lean_box(0);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_487_);
v___x_489_ = v___x_477_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
else
{
lean_object* v___x_491_; lean_object* v___x_493_; 
lean_dec(v_a_475_);
lean_dec(v_val_473_);
v___x_491_ = lean_box(0);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_491_);
v___x_493_ = v___x_477_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_491_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
lean_dec(v_val_473_);
v_a_496_ = lean_ctor_get(v___x_474_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_474_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_474_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_474_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
else
{
lean_object* v___x_504_; 
lean_dec(v_a_472_);
lean_inc_ref(v_a_183_);
v___x_504_ = l_Lean_Meta_getInt8Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_504_) == 0)
{
lean_object* v_a_505_; 
v_a_505_ = lean_ctor_get(v___x_504_, 0);
lean_inc(v_a_505_);
lean_dec_ref_known(v___x_504_, 1);
if (lean_obj_tag(v_a_505_) == 1)
{
lean_object* v_val_506_; lean_object* v___x_507_; 
lean_dec_ref(v_a_183_);
v_val_506_ = lean_ctor_get(v_a_505_, 0);
lean_inc(v_val_506_);
lean_dec_ref_known(v_a_505_, 1);
v___x_507_ = l_Lean_Meta_getInt8Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_528_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_528_ == 0)
{
v___x_510_ = v___x_507_;
v_isShared_511_ = v_isSharedCheck_528_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_a_508_);
lean_dec(v___x_507_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_528_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
if (lean_obj_tag(v_a_508_) == 1)
{
lean_object* v_val_512_; uint8_t v___x_513_; uint8_t v___x_514_; uint8_t v___x_515_; 
v_val_512_ = lean_ctor_get(v_a_508_, 0);
lean_inc(v_val_512_);
lean_dec_ref_known(v_a_508_, 1);
v___x_513_ = lean_unbox(v_val_506_);
lean_dec(v_val_506_);
v___x_514_ = lean_unbox(v_val_512_);
lean_dec(v_val_512_);
v___x_515_ = lean_int8_dec_eq(v___x_513_, v___x_514_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; lean_object* v___x_518_; 
v___x_516_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__35));
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_516_);
v___x_518_ = v___x_510_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v___x_516_);
v___x_518_ = v_reuseFailAlloc_519_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
return v___x_518_;
}
}
else
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = lean_box(0);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_520_);
v___x_522_ = v___x_510_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v___x_520_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
return v___x_522_;
}
}
}
else
{
lean_object* v___x_524_; lean_object* v___x_526_; 
lean_dec(v_a_508_);
lean_dec(v_val_506_);
v___x_524_ = lean_box(0);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_524_);
v___x_526_ = v___x_510_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
else
{
lean_object* v_a_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_536_; 
lean_dec(v_val_506_);
v_a_529_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_536_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_536_ == 0)
{
v___x_531_ = v___x_507_;
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_a_529_);
lean_dec(v___x_507_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_536_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_534_; 
if (v_isShared_532_ == 0)
{
v___x_534_ = v___x_531_;
goto v_reusejp_533_;
}
else
{
lean_object* v_reuseFailAlloc_535_; 
v_reuseFailAlloc_535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_535_, 0, v_a_529_);
v___x_534_ = v_reuseFailAlloc_535_;
goto v_reusejp_533_;
}
v_reusejp_533_:
{
return v___x_534_;
}
}
}
}
else
{
lean_object* v___x_537_; 
lean_dec(v_a_505_);
lean_inc_ref(v_a_183_);
v___x_537_ = l_Lean_Meta_getInt16Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_537_) == 0)
{
lean_object* v_a_538_; 
v_a_538_ = lean_ctor_get(v___x_537_, 0);
lean_inc(v_a_538_);
lean_dec_ref_known(v___x_537_, 1);
if (lean_obj_tag(v_a_538_) == 1)
{
lean_object* v_val_539_; lean_object* v___x_540_; 
lean_dec_ref(v_a_183_);
v_val_539_ = lean_ctor_get(v_a_538_, 0);
lean_inc(v_val_539_);
lean_dec_ref_known(v_a_538_, 1);
v___x_540_ = l_Lean_Meta_getInt16Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_540_) == 0)
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_561_; 
v_a_541_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_561_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_561_ == 0)
{
v___x_543_ = v___x_540_;
v_isShared_544_ = v_isSharedCheck_561_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_540_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_561_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
if (lean_obj_tag(v_a_541_) == 1)
{
lean_object* v_val_545_; uint16_t v___x_546_; uint16_t v___x_547_; uint8_t v___x_548_; 
v_val_545_ = lean_ctor_get(v_a_541_, 0);
lean_inc(v_val_545_);
lean_dec_ref_known(v_a_541_, 1);
v___x_546_ = lean_unbox(v_val_539_);
lean_dec(v_val_539_);
v___x_547_ = lean_unbox(v_val_545_);
lean_dec(v_val_545_);
v___x_548_ = lean_int16_dec_eq(v___x_546_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_551_; 
v___x_549_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__38));
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_549_);
v___x_551_ = v___x_543_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v___x_549_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
else
{
lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_553_ = lean_box(0);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_553_);
v___x_555_ = v___x_543_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_553_);
v___x_555_ = v_reuseFailAlloc_556_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
return v___x_555_;
}
}
}
else
{
lean_object* v___x_557_; lean_object* v___x_559_; 
lean_dec(v_a_541_);
lean_dec(v_val_539_);
v___x_557_ = lean_box(0);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_557_);
v___x_559_ = v___x_543_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
else
{
lean_object* v_a_562_; lean_object* v___x_564_; uint8_t v_isShared_565_; uint8_t v_isSharedCheck_569_; 
lean_dec(v_val_539_);
v_a_562_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_569_ == 0)
{
v___x_564_ = v___x_540_;
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
else
{
lean_inc(v_a_562_);
lean_dec(v___x_540_);
v___x_564_ = lean_box(0);
v_isShared_565_ = v_isSharedCheck_569_;
goto v_resetjp_563_;
}
v_resetjp_563_:
{
lean_object* v___x_567_; 
if (v_isShared_565_ == 0)
{
v___x_567_ = v___x_564_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v_a_562_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
return v___x_567_;
}
}
}
}
else
{
lean_object* v___x_570_; 
lean_dec(v_a_538_);
lean_inc_ref(v_a_183_);
v___x_570_ = l_Lean_Meta_getInt32Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_570_) == 0)
{
lean_object* v_a_571_; 
v_a_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_a_571_);
lean_dec_ref_known(v___x_570_, 1);
if (lean_obj_tag(v_a_571_) == 1)
{
lean_object* v_val_572_; lean_object* v___x_573_; 
lean_dec_ref(v_a_183_);
v_val_572_ = lean_ctor_get(v_a_571_, 0);
lean_inc(v_val_572_);
lean_dec_ref_known(v_a_571_, 1);
v___x_573_ = l_Lean_Meta_getInt32Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_573_) == 0)
{
lean_object* v_a_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_594_; 
v_a_574_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_594_ == 0)
{
v___x_576_ = v___x_573_;
v_isShared_577_ = v_isSharedCheck_594_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_a_574_);
lean_dec(v___x_573_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_594_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
if (lean_obj_tag(v_a_574_) == 1)
{
lean_object* v_val_578_; uint32_t v___x_579_; uint32_t v___x_580_; uint8_t v___x_581_; 
v_val_578_ = lean_ctor_get(v_a_574_, 0);
lean_inc(v_val_578_);
lean_dec_ref_known(v_a_574_, 1);
v___x_579_ = lean_unbox_uint32(v_val_572_);
lean_dec(v_val_572_);
v___x_580_ = lean_unbox_uint32(v_val_578_);
lean_dec(v_val_578_);
v___x_581_ = lean_int32_dec_eq(v___x_579_, v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_582_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__41));
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_582_);
v___x_584_ = v___x_576_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
else
{
lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_586_ = lean_box(0);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_586_);
v___x_588_ = v___x_576_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
else
{
lean_object* v___x_590_; lean_object* v___x_592_; 
lean_dec(v_a_574_);
lean_dec(v_val_572_);
v___x_590_ = lean_box(0);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_590_);
v___x_592_ = v___x_576_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v___x_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
else
{
lean_object* v_a_595_; lean_object* v___x_597_; uint8_t v_isShared_598_; uint8_t v_isSharedCheck_602_; 
lean_dec(v_val_572_);
v_a_595_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_602_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_602_ == 0)
{
v___x_597_ = v___x_573_;
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
else
{
lean_inc(v_a_595_);
lean_dec(v___x_573_);
v___x_597_ = lean_box(0);
v_isShared_598_ = v_isSharedCheck_602_;
goto v_resetjp_596_;
}
v_resetjp_596_:
{
lean_object* v___x_600_; 
if (v_isShared_598_ == 0)
{
v___x_600_ = v___x_597_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v_a_595_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
}
}
else
{
lean_object* v___x_603_; 
lean_dec(v_a_571_);
v___x_603_ = l_Lean_Meta_getInt64Value_x3f(v_a_183_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_603_) == 0)
{
lean_object* v_a_604_; lean_object* v___x_606_; uint8_t v_isShared_607_; uint8_t v_isSharedCheck_643_; 
v_a_604_ = lean_ctor_get(v___x_603_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_643_ == 0)
{
v___x_606_ = v___x_603_;
v_isShared_607_ = v_isSharedCheck_643_;
goto v_resetjp_605_;
}
else
{
lean_inc(v_a_604_);
lean_dec(v___x_603_);
v___x_606_ = lean_box(0);
v_isShared_607_ = v_isSharedCheck_643_;
goto v_resetjp_605_;
}
v_resetjp_605_:
{
if (lean_obj_tag(v_a_604_) == 1)
{
lean_object* v_val_608_; lean_object* v___x_609_; 
lean_del_object(v___x_606_);
v_val_608_ = lean_ctor_get(v_a_604_, 0);
lean_inc(v_val_608_);
lean_dec_ref_known(v_a_604_, 1);
v___x_609_ = l_Lean_Meta_getInt64Value_x3f(v_b_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_);
if (lean_ptr_tag(v___x_609_) == 0)
{
lean_object* v_a_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_630_; 
v_a_610_ = lean_ctor_get(v___x_609_, 0);
v_isSharedCheck_630_ = !lean_is_exclusive(v___x_609_);
if (v_isSharedCheck_630_ == 0)
{
v___x_612_ = v___x_609_;
v_isShared_613_ = v_isSharedCheck_630_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_a_610_);
lean_dec(v___x_609_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_630_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
if (lean_obj_tag(v_a_610_) == 1)
{
lean_object* v_val_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint8_t v___x_617_; 
v_val_614_ = lean_ctor_get(v_a_610_, 0);
lean_inc(v_val_614_);
lean_dec_ref_known(v_a_610_, 1);
v___x_615_ = lean_unbox_uint64(v_val_608_);
lean_dec(v_val_608_);
v___x_616_ = lean_unbox_uint64(v_val_614_);
lean_dec(v_val_614_);
v___x_617_ = lean_int64_dec_eq(v___x_615_, v___x_616_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_620_; 
v___x_618_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___closed__44));
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 0, v___x_618_);
v___x_620_ = v___x_612_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_618_);
v___x_620_ = v_reuseFailAlloc_621_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
return v___x_620_;
}
}
else
{
lean_object* v___x_622_; lean_object* v___x_624_; 
v___x_622_ = lean_box(0);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 0, v___x_622_);
v___x_624_ = v___x_612_;
goto v_reusejp_623_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_622_);
v___x_624_ = v_reuseFailAlloc_625_;
goto v_reusejp_623_;
}
v_reusejp_623_:
{
return v___x_624_;
}
}
}
else
{
lean_object* v___x_626_; lean_object* v___x_628_; 
lean_dec(v_a_610_);
lean_dec(v_val_608_);
v___x_626_ = lean_box(0);
if (v_isShared_613_ == 0)
{
lean_ctor_set(v___x_612_, 0, v___x_626_);
v___x_628_ = v___x_612_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v___x_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
}
}
else
{
lean_object* v_a_631_; lean_object* v___x_633_; uint8_t v_isShared_634_; uint8_t v_isSharedCheck_638_; 
lean_dec(v_val_608_);
v_a_631_ = lean_ctor_get(v___x_609_, 0);
v_isSharedCheck_638_ = !lean_is_exclusive(v___x_609_);
if (v_isSharedCheck_638_ == 0)
{
v___x_633_ = v___x_609_;
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
else
{
lean_inc(v_a_631_);
lean_dec(v___x_609_);
v___x_633_ = lean_box(0);
v_isShared_634_ = v_isSharedCheck_638_;
goto v_resetjp_632_;
}
v_resetjp_632_:
{
lean_object* v___x_636_; 
if (v_isShared_634_ == 0)
{
v___x_636_ = v___x_633_;
goto v_reusejp_635_;
}
else
{
lean_object* v_reuseFailAlloc_637_; 
v_reuseFailAlloc_637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_637_, 0, v_a_631_);
v___x_636_ = v_reuseFailAlloc_637_;
goto v_reusejp_635_;
}
v_reusejp_635_:
{
return v___x_636_;
}
}
}
}
else
{
lean_object* v___x_639_; lean_object* v___x_641_; 
lean_dec(v_a_604_);
lean_dec_ref(v_b_184_);
v___x_639_ = lean_box(0);
if (v_isShared_607_ == 0)
{
lean_ctor_set(v___x_606_, 0, v___x_639_);
v___x_641_ = v___x_606_;
goto v_reusejp_640_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v___x_639_);
v___x_641_ = v_reuseFailAlloc_642_;
goto v_reusejp_640_;
}
v_reusejp_640_:
{
return v___x_641_;
}
}
}
}
else
{
lean_object* v_a_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_651_; 
lean_dec_ref(v_b_184_);
v_a_644_ = lean_ctor_get(v___x_603_, 0);
v_isSharedCheck_651_ = !lean_is_exclusive(v___x_603_);
if (v_isSharedCheck_651_ == 0)
{
v___x_646_ = v___x_603_;
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_a_644_);
lean_dec(v___x_603_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_651_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_649_; 
if (v_isShared_647_ == 0)
{
v___x_649_ = v___x_646_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_a_644_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
}
else
{
lean_object* v_a_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_659_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_652_ = lean_ctor_get(v___x_570_, 0);
v_isSharedCheck_659_ = !lean_is_exclusive(v___x_570_);
if (v_isSharedCheck_659_ == 0)
{
v___x_654_ = v___x_570_;
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_a_652_);
lean_dec(v___x_570_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_659_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_657_; 
if (v_isShared_655_ == 0)
{
v___x_657_ = v___x_654_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v_a_652_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
}
else
{
lean_object* v_a_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_667_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_660_ = lean_ctor_get(v___x_537_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v___x_537_);
if (v_isSharedCheck_667_ == 0)
{
v___x_662_ = v___x_537_;
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_a_660_);
lean_dec(v___x_537_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_667_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
lean_object* v___x_665_; 
if (v_isShared_663_ == 0)
{
v___x_665_ = v___x_662_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v_a_660_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
}
}
else
{
lean_object* v_a_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_675_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_668_ = lean_ctor_get(v___x_504_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_675_ == 0)
{
v___x_670_ = v___x_504_;
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_a_668_);
lean_dec(v___x_504_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_673_; 
if (v_isShared_671_ == 0)
{
v___x_673_ = v___x_670_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_a_668_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
}
}
else
{
lean_object* v_a_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_683_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_676_ = lean_ctor_get(v___x_471_, 0);
v_isSharedCheck_683_ = !lean_is_exclusive(v___x_471_);
if (v_isSharedCheck_683_ == 0)
{
v___x_678_ = v___x_471_;
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_a_676_);
lean_dec(v___x_471_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_683_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_681_; 
if (v_isShared_679_ == 0)
{
v___x_681_ = v___x_678_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_a_676_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
}
}
}
else
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_691_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_684_ = lean_ctor_get(v___x_438_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_691_ == 0)
{
v___x_686_ = v___x_438_;
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_438_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_691_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_689_; 
if (v_isShared_687_ == 0)
{
v___x_689_ = v___x_686_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v_a_684_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
return v___x_689_;
}
}
}
}
}
else
{
lean_object* v_a_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_699_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_692_ = lean_ctor_get(v___x_405_, 0);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_405_);
if (v_isSharedCheck_699_ == 0)
{
v___x_694_ = v___x_405_;
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_a_692_);
lean_dec(v___x_405_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_699_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_697_; 
if (v_isShared_695_ == 0)
{
v___x_697_ = v___x_694_;
goto v_reusejp_696_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_a_692_);
v___x_697_ = v_reuseFailAlloc_698_;
goto v_reusejp_696_;
}
v_reusejp_696_:
{
return v___x_697_;
}
}
}
}
}
else
{
lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_700_ = lean_ctor_get(v___x_372_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_372_);
if (v_isSharedCheck_707_ == 0)
{
v___x_702_ = v___x_372_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_dec(v___x_372_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_700_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
}
}
else
{
lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_716_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_709_ = lean_ctor_get(v___x_332_, 0);
v_isSharedCheck_716_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_716_ == 0)
{
v___x_711_ = v___x_332_;
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_dec(v___x_332_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_716_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___x_714_; 
if (v_isShared_712_ == 0)
{
v___x_714_ = v___x_711_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v_a_709_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
}
}
else
{
lean_object* v_a_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_725_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_718_ = lean_ctor_get(v___x_292_, 0);
v_isSharedCheck_725_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_725_ == 0)
{
v___x_720_ = v___x_292_;
v_isShared_721_ = v_isSharedCheck_725_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_a_718_);
lean_dec(v___x_292_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_725_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
lean_object* v___x_723_; 
if (v_isShared_721_ == 0)
{
v___x_723_ = v___x_720_;
goto v_reusejp_722_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v_a_718_);
v___x_723_ = v_reuseFailAlloc_724_;
goto v_reusejp_722_;
}
v_reusejp_722_:
{
return v___x_723_;
}
}
}
}
}
else
{
lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_726_ = lean_ctor_get(v___x_259_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_259_);
if (v_isSharedCheck_733_ == 0)
{
v___x_728_ = v___x_259_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___x_259_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_a_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
}
}
else
{
lean_object* v_a_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_741_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_734_ = lean_ctor_get(v___x_221_, 0);
v_isSharedCheck_741_ = !lean_is_exclusive(v___x_221_);
if (v_isSharedCheck_741_ == 0)
{
v___x_736_ = v___x_221_;
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_a_734_);
lean_dec(v___x_221_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_739_; 
if (v_isShared_737_ == 0)
{
v___x_739_ = v___x_736_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_a_734_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
}
}
}
}
}
else
{
lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_749_; 
lean_dec_ref(v_b_184_);
lean_dec_ref(v_a_183_);
v_a_742_ = lean_ctor_get(v___x_190_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v___x_190_);
if (v_isSharedCheck_749_ == 0)
{
v___x_744_ = v___x_190_;
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_dec(v___x_190_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_747_; 
if (v_isShared_745_ == 0)
{
v___x_747_ = v___x_744_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_a_742_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f___boxed(lean_object* v_a_750_, lean_object* v_b_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(v_a_750_, v_b_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
return v_res_757_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3(void){
_start:
{
lean_object* v___x_763_; lean_object* v___x_764_; 
v___x_763_ = lean_unsigned_to_nat(1u);
v___x_764_ = l_Lean_Level_ofNat(v___x_763_);
return v___x_764_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4(void){
_start:
{
lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_765_ = lean_box(0);
v___x_766_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__3);
v___x_767_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_767_, 0, v___x_766_);
lean_ctor_set(v___x_767_, 1, v___x_765_);
return v___x_767_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5(void){
_start:
{
lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_768_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__4);
v___x_769_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__2));
v___x_770_ = l_Lean_mkConst(v___x_769_, v___x_768_);
return v___x_770_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8(void){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_774_ = lean_box(0);
v___x_775_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__7));
v___x_776_ = l_Lean_mkConst(v___x_775_, v___x_774_);
return v___x_776_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v___x_781_ = lean_box(0);
v___x_782_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__10));
v___x_783_ = l_Lean_mkConst(v___x_782_, v___x_781_);
return v___x_783_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12(void){
_start:
{
lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_784_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__11);
v___x_785_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__8);
v___x_786_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__5);
v___x_787_ = l_Lean_mkAppB(v___x_786_, v___x_785_, v___x_784_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(lean_object* v_a_801_, lean_object* v_b_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_){
_start:
{
lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_818_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; 
if (lean_ptr_tag(v_a_801_) == 9)
{
lean_object* v_a_941_; 
v_a_941_ = lean_ctor_get(v_a_801_, 0);
if (lean_ptr_tag(v_a_941_) == 1)
{
lean_inc_ref(v_a_941_);
lean_dec_ref_known(v_a_801_, 1);
if (lean_ptr_tag(v_b_802_) == 9)
{
lean_object* v_a_942_; 
v_a_942_ = lean_ctor_get(v_b_802_, 0);
lean_inc_ref(v_a_942_);
lean_dec_ref_known(v_b_802_, 1);
if (lean_ptr_tag(v_a_942_) == 1)
{
lean_object* v_val_943_; lean_object* v_val_944_; lean_object* v___x_946_; uint8_t v_isShared_947_; uint8_t v_isSharedCheck_982_; 
v_val_943_ = lean_ctor_get(v_a_941_, 0);
lean_inc_ref(v_val_943_);
lean_dec_ref_known(v_a_941_, 1);
v_val_944_ = lean_ctor_get(v_a_942_, 0);
v_isSharedCheck_982_ = !lean_is_exclusive(v_a_942_);
if (v_isSharedCheck_982_ == 0)
{
v___x_946_ = v_a_942_;
v_isShared_947_ = v_isSharedCheck_982_;
goto v_resetjp_945_;
}
else
{
lean_inc(v_val_944_);
lean_dec(v_a_942_);
v___x_946_ = lean_box(0);
v_isShared_947_ = v_isSharedCheck_982_;
goto v_resetjp_945_;
}
v_resetjp_945_:
{
uint8_t v___x_948_; 
v___x_948_ = lean_string_dec_eq(v_val_943_, v_val_944_);
if (v___x_948_ == 0)
{
uint8_t v___x_949_; lean_object* v___x_950_; lean_object* v_env_951_; lean_object* v___x_952_; uint8_t v___x_953_; 
v___x_949_ = 1;
v___x_950_ = lean_st_ref_get(v_a_806_);
v_env_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc_ref(v_env_951_);
lean_dec(v___x_950_);
v___x_952_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__19));
v___x_953_ = l_Lean_Environment_contains(v_env_951_, v___x_952_, v___x_949_);
lean_dec_ref(v_env_951_);
if (v___x_953_ == 0)
{
lean_object* v___x_954_; lean_object* v___x_956_; 
lean_dec_ref(v_val_944_);
lean_dec_ref(v_val_943_);
v___x_954_ = lean_box(0);
if (v_isShared_947_ == 0)
{
lean_ctor_set_tag(v___x_946_, 0);
lean_ctor_set(v___x_946_, 0, v___x_954_);
v___x_956_ = v___x_946_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v___x_954_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
else
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_Meta_mkStringLitNeProof___redArg(v_val_943_, v_val_944_);
if (lean_ptr_tag(v___x_958_) == 0)
{
lean_object* v_a_959_; lean_object* v___x_961_; uint8_t v_isShared_962_; uint8_t v_isSharedCheck_969_; 
v_a_959_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_969_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_969_ == 0)
{
v___x_961_ = v___x_958_;
v_isShared_962_ = v_isSharedCheck_969_;
goto v_resetjp_960_;
}
else
{
lean_inc(v_a_959_);
lean_dec(v___x_958_);
v___x_961_ = lean_box(0);
v_isShared_962_ = v_isSharedCheck_969_;
goto v_resetjp_960_;
}
v_resetjp_960_:
{
lean_object* v___x_964_; 
if (v_isShared_947_ == 0)
{
lean_ctor_set(v___x_946_, 0, v_a_959_);
v___x_964_ = v___x_946_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_a_959_);
v___x_964_ = v_reuseFailAlloc_968_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_966_; 
if (v_isShared_962_ == 0)
{
lean_ctor_set(v___x_961_, 0, v___x_964_);
v___x_966_ = v___x_961_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_964_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_object* v_a_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_977_; 
lean_del_object(v___x_946_);
v_a_970_ = lean_ctor_get(v___x_958_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_958_);
if (v_isSharedCheck_977_ == 0)
{
v___x_972_ = v___x_958_;
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_a_970_);
lean_dec(v___x_958_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_977_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_975_; 
if (v_isShared_973_ == 0)
{
v___x_975_ = v___x_972_;
goto v_reusejp_974_;
}
else
{
lean_object* v_reuseFailAlloc_976_; 
v_reuseFailAlloc_976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_976_, 0, v_a_970_);
v___x_975_ = v_reuseFailAlloc_976_;
goto v_reusejp_974_;
}
v_reusejp_974_:
{
return v___x_975_;
}
}
}
}
}
else
{
lean_object* v___x_978_; lean_object* v___x_980_; 
lean_dec_ref(v_val_944_);
lean_dec_ref(v_val_943_);
v___x_978_ = lean_box(0);
if (v_isShared_947_ == 0)
{
lean_ctor_set_tag(v___x_946_, 0);
lean_ctor_set(v___x_946_, 0, v___x_978_);
v___x_980_ = v___x_946_;
goto v_reusejp_979_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_978_);
v___x_980_ = v_reuseFailAlloc_981_;
goto v_reusejp_979_;
}
v_reusejp_979_:
{
return v___x_980_;
}
}
}
}
else
{
lean_dec_ref(v_a_942_);
lean_dec_ref_known(v_a_941_, 1);
goto v___jp_938_;
}
}
else
{
lean_dec_ref_known(v_a_941_, 1);
lean_dec_ref(v_b_802_);
goto v___jp_938_;
}
}
else
{
v___y_901_ = v_a_803_;
v___y_902_ = v_a_804_;
v___y_903_ = v_a_805_;
v___y_904_ = v_a_806_;
goto v___jp_900_;
}
}
else
{
v___y_901_ = v_a_803_;
v___y_902_ = v_a_804_;
v___y_903_ = v_a_805_;
v___y_904_ = v_a_806_;
goto v___jp_900_;
}
v___jp_808_:
{
lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_809_ = lean_box(0);
v___x_810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_810_, 0, v___x_809_);
return v___x_810_;
}
v___jp_811_:
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
lean_inc_ref(v___y_812_);
v___x_814_ = l_Lean_mkApp3(v___y_813_, v_a_801_, v_b_802_, v___y_812_);
v___x_815_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
v___x_816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
return v___x_816_;
}
v___jp_817_:
{
lean_object* v___x_822_; 
lean_inc_ref(v_a_801_);
v___x_822_ = l_Lean_Meta_normLitValue(v_a_801_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_822_) == 0)
{
lean_object* v_a_823_; lean_object* v___x_824_; 
v_a_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_a_823_);
lean_dec_ref_known(v___x_822_, 1);
lean_inc_ref(v_b_802_);
v___x_824_ = l_Lean_Meta_normLitValue(v_b_802_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_824_) == 0)
{
lean_object* v_a_825_; uint8_t v___x_826_; 
v_a_825_ = lean_ctor_get(v___x_824_, 0);
lean_inc(v_a_825_);
lean_dec_ref_known(v___x_824_, 1);
v___x_826_ = lean_expr_eqv(v_a_823_, v_a_801_);
lean_dec(v_a_823_);
if (v___x_826_ == 0)
{
lean_dec(v_a_825_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
goto v___jp_808_;
}
else
{
uint8_t v___x_827_; 
v___x_827_ = lean_expr_eqv(v_a_825_, v_b_802_);
lean_dec(v_a_825_);
if (v___x_827_ == 0)
{
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
goto v___jp_808_;
}
else
{
lean_object* v___x_828_; 
lean_inc_ref(v_b_802_);
lean_inc_ref(v_a_801_);
v___x_828_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f_neThm_x3f(v_a_801_, v_b_802_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_828_) == 0)
{
lean_object* v_a_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_872_; 
v_a_829_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_872_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_872_ == 0)
{
v___x_831_ = v___x_828_;
v_isShared_832_ = v_isSharedCheck_872_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_a_829_);
lean_dec(v___x_828_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_872_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
if (lean_obj_tag(v_a_829_) == 1)
{
lean_object* v_val_833_; lean_object* v___x_834_; lean_object* v_env_835_; uint8_t v___x_836_; 
v_val_833_ = lean_ctor_get(v_a_829_, 0);
lean_inc(v_val_833_);
lean_dec_ref_known(v_a_829_, 1);
v___x_834_ = lean_st_ref_get(v___y_821_);
v_env_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc_ref(v_env_835_);
lean_dec(v___x_834_);
v___x_836_ = l_Lean_Environment_contains(v_env_835_, v_val_833_, v___x_826_);
lean_dec_ref(v_env_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_837_; lean_object* v___x_839_; 
lean_dec(v_val_833_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v___x_837_ = lean_box(0);
if (v_isShared_832_ == 0)
{
lean_ctor_set(v___x_831_, 0, v___x_837_);
v___x_839_ = v___x_831_;
goto v_reusejp_838_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v___x_837_);
v___x_839_ = v_reuseFailAlloc_840_;
goto v_reusejp_838_;
}
v_reusejp_838_:
{
return v___x_839_;
}
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
lean_del_object(v___x_831_);
v___x_841_ = lean_box(0);
v___x_842_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__12);
lean_inc_ref(v_a_801_);
v___x_843_ = lean_infer_type(v_a_801_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___x_845_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_844_);
lean_dec_ref_known(v___x_843_, 1);
v___x_845_ = l_Lean_Meta_whnfR(v_a_844_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_ptr_tag(v___x_845_) == 0)
{
lean_object* v_a_846_; uint8_t v___x_847_; 
v_a_846_ = lean_ctor_get(v___x_845_, 0);
lean_inc(v_a_846_);
lean_dec_ref_known(v___x_845_, 1);
v___x_847_ = l_Lean_Expr_isApp(v_a_846_);
if (v___x_847_ == 0)
{
lean_object* v___x_848_; 
lean_dec(v_a_846_);
v___x_848_ = l_Lean_mkConst(v_val_833_, v___x_841_);
v___y_812_ = v___x_842_;
v___y_813_ = v___x_848_;
goto v___jp_811_;
}
else
{
lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_849_ = l_Lean_mkConst(v_val_833_, v___x_841_);
v___x_850_ = l_Lean_Expr_appArg_x21(v_a_846_);
lean_dec(v_a_846_);
v___x_851_ = l_Lean_Expr_app___override(v___x_849_, v___x_850_);
v___y_812_ = v___x_842_;
v___y_813_ = v___x_851_;
goto v___jp_811_;
}
}
else
{
lean_object* v_a_852_; lean_object* v___x_854_; uint8_t v_isShared_855_; uint8_t v_isSharedCheck_859_; 
lean_dec(v_val_833_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v_a_852_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_859_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_859_ == 0)
{
v___x_854_ = v___x_845_;
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
else
{
lean_inc(v_a_852_);
lean_dec(v___x_845_);
v___x_854_ = lean_box(0);
v_isShared_855_ = v_isSharedCheck_859_;
goto v_resetjp_853_;
}
v_resetjp_853_:
{
lean_object* v___x_857_; 
if (v_isShared_855_ == 0)
{
v___x_857_ = v___x_854_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_a_852_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
}
else
{
lean_object* v_a_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_867_; 
lean_dec(v_val_833_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v_a_860_ = lean_ctor_get(v___x_843_, 0);
v_isSharedCheck_867_ = !lean_is_exclusive(v___x_843_);
if (v_isSharedCheck_867_ == 0)
{
v___x_862_ = v___x_843_;
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_a_860_);
lean_dec(v___x_843_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_865_; 
if (v_isShared_863_ == 0)
{
v___x_865_ = v___x_862_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_a_860_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
}
else
{
lean_object* v___x_868_; lean_object* v___x_870_; 
lean_dec(v_a_829_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v___x_868_ = lean_box(0);
if (v_isShared_832_ == 0)
{
lean_ctor_set(v___x_831_, 0, v___x_868_);
v___x_870_ = v___x_831_;
goto v_reusejp_869_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___x_868_);
v___x_870_ = v_reuseFailAlloc_871_;
goto v_reusejp_869_;
}
v_reusejp_869_:
{
return v___x_870_;
}
}
}
}
else
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_880_; 
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v_a_873_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_880_ == 0)
{
v___x_875_ = v___x_828_;
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_828_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_878_; 
if (v_isShared_876_ == 0)
{
v___x_878_ = v___x_875_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_a_873_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
}
}
}
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec(v_a_823_);
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v_a_881_ = lean_ctor_get(v___x_824_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_824_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_824_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_824_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_881_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
lean_dec_ref(v_b_802_);
lean_dec_ref(v_a_801_);
v_a_889_ = lean_ctor_get(v___x_822_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_822_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_822_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_822_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
v___jp_897_:
{
lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_898_ = lean_box(0);
v___x_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_899_, 0, v___x_898_);
return v___x_899_;
}
v___jp_900_:
{
if (lean_ptr_tag(v_a_801_) == 9)
{
lean_object* v_a_905_; 
v_a_905_ = lean_ctor_get(v_a_801_, 0);
lean_inc_ref(v_a_905_);
if (lean_ptr_tag(v_a_905_) == 2)
{
lean_dec_ref_known(v_a_801_, 1);
if (lean_ptr_tag(v_b_802_) == 9)
{
lean_object* v_a_906_; 
v_a_906_ = lean_ctor_get(v_b_802_, 0);
lean_inc_ref(v_a_906_);
lean_dec_ref_known(v_b_802_, 1);
if (lean_ptr_tag(v_a_906_) == 2)
{
lean_object* v_val_907_; lean_object* v___x_909_; uint8_t v_isShared_910_; uint8_t v_isSharedCheck_937_; 
v_val_907_ = lean_ctor_get(v_a_905_, 0);
v_isSharedCheck_937_ = !lean_is_exclusive(v_a_905_);
if (v_isSharedCheck_937_ == 0)
{
v___x_909_ = v_a_905_;
v_isShared_910_ = v_isSharedCheck_937_;
goto v_resetjp_908_;
}
else
{
lean_inc(v_val_907_);
lean_dec(v_a_905_);
v___x_909_ = lean_box(0);
v_isShared_910_ = v_isSharedCheck_937_;
goto v_resetjp_908_;
}
v_resetjp_908_:
{
lean_object* v_val_911_; lean_object* v___x_913_; uint8_t v_isShared_914_; uint8_t v_isSharedCheck_936_; 
v_val_911_ = lean_ctor_get(v_a_906_, 0);
v_isSharedCheck_936_ = !lean_is_exclusive(v_a_906_);
if (v_isSharedCheck_936_ == 0)
{
v___x_913_ = v_a_906_;
v_isShared_914_ = v_isSharedCheck_936_;
goto v_resetjp_912_;
}
else
{
lean_inc(v_val_911_);
lean_dec(v_a_906_);
v___x_913_ = lean_box(0);
v_isShared_914_ = v_isSharedCheck_936_;
goto v_resetjp_912_;
}
v_resetjp_912_:
{
uint8_t v___x_915_; 
v___x_915_ = lean_sarray_dec_eq(v_val_907_, v_val_911_);
if (v___x_915_ == 0)
{
uint8_t v___x_916_; lean_object* v___x_917_; lean_object* v_env_918_; lean_object* v___x_919_; uint8_t v___x_920_; 
v___x_916_ = 1;
v___x_917_ = lean_st_ref_get(v___y_904_);
v_env_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc_ref(v_env_918_);
lean_dec(v___x_917_);
v___x_919_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___closed__16));
v___x_920_ = l_Lean_Environment_contains(v_env_918_, v___x_919_, v___x_916_);
lean_dec_ref(v_env_918_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; lean_object* v___x_923_; 
lean_dec_ref(v_val_911_);
lean_del_object(v___x_909_);
lean_dec_ref(v_val_907_);
v___x_921_ = lean_box(0);
if (v_isShared_914_ == 0)
{
lean_ctor_set_tag(v___x_913_, 0);
lean_ctor_set(v___x_913_, 0, v___x_921_);
v___x_923_ = v___x_913_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
else
{
lean_object* v___x_925_; lean_object* v___x_927_; 
v___x_925_ = l_Lean_Meta_mkByteArrayLitNeProof(v_val_907_, v_val_911_);
if (v_isShared_914_ == 0)
{
lean_ctor_set_tag(v___x_913_, 1);
lean_ctor_set(v___x_913_, 0, v___x_925_);
v___x_927_ = v___x_913_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_925_);
v___x_927_ = v_reuseFailAlloc_931_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
lean_object* v___x_929_; 
if (v_isShared_910_ == 0)
{
lean_ctor_set_tag(v___x_909_, 0);
lean_ctor_set(v___x_909_, 0, v___x_927_);
v___x_929_ = v___x_909_;
goto v_reusejp_928_;
}
else
{
lean_object* v_reuseFailAlloc_930_; 
v_reuseFailAlloc_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_930_, 0, v___x_927_);
v___x_929_ = v_reuseFailAlloc_930_;
goto v_reusejp_928_;
}
v_reusejp_928_:
{
return v___x_929_;
}
}
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_934_; 
lean_dec_ref(v_val_911_);
lean_del_object(v___x_909_);
lean_dec_ref(v_val_907_);
v___x_932_ = lean_box(0);
if (v_isShared_914_ == 0)
{
lean_ctor_set_tag(v___x_913_, 0);
lean_ctor_set(v___x_913_, 0, v___x_932_);
v___x_934_ = v___x_913_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v___x_932_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
}
}
}
else
{
lean_dec_ref(v_a_906_);
lean_dec_ref_known(v_a_905_, 1);
goto v___jp_897_;
}
}
else
{
lean_dec_ref_known(v_a_905_, 1);
lean_dec_ref(v_b_802_);
goto v___jp_897_;
}
}
else
{
lean_dec_ref(v_a_905_);
v___y_818_ = v___y_901_;
v___y_819_ = v___y_902_;
v___y_820_ = v___y_903_;
v___y_821_ = v___y_904_;
goto v___jp_817_;
}
}
else
{
v___y_818_ = v___y_901_;
v___y_819_ = v___y_902_;
v___y_820_ = v___y_903_;
v___y_821_ = v___y_904_;
goto v___jp_817_;
}
}
v___jp_938_:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_box(0);
v___x_940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_940_, 0, v___x_939_);
return v___x_940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f___boxed(lean_object* v_a_983_, lean_object* v_b_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_){
_start:
{
lean_object* v_res_990_; 
v_res_990_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(v_a_983_, v_b_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_);
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
return v_res_990_;
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(lean_object* v_x_991_, lean_object* v_x_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
if (!lean_is_scalar(v_x_992_))
{
lean_object* v_head_999_; lean_object* v_tail_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v_head_999_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_head_999_);
v_tail_1000_ = lean_ctor_get(v_x_992_, 1);
lean_inc(v_tail_1000_);
lean_dec_ref_known(v_x_992_, 2);
v___x_1001_ = l_Lean_Meta_OneFieldStructure_Bijection_inv(v_head_999_);
v___x_1002_ = l_Lean_Meta_OneFieldStructure_Bijection_mkAppAndSimplify(v___x_1001_, v_x_991_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
if (lean_ptr_tag(v___x_1002_) == 0)
{
lean_object* v_a_1003_; 
v_a_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v___x_1002_, 1);
v_x_991_ = v_a_1003_;
v_x_992_ = v_tail_1000_;
goto _start;
}
else
{
lean_dec(v_tail_1000_);
return v___x_1002_;
}
}
else
{
lean_object* v___x_998_; 
v___x_998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_998_, 0, v_x_991_);
return v___x_998_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0___boxed(lean_object* v_x_1005_, lean_object* v_x_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v_res_1012_; 
v_res_1012_ = l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(v_x_1005_, v_x_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
lean_dec(v___y_1010_);
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(lean_object* v_bijectionsInsideOut_1013_, lean_object* v_e_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = l_List_reverse___redArg(v_bijectionsInsideOut_1013_);
v___x_1021_ = l_List_foldlM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__0(v_e_1014_, v___x_1020_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed(lean_object* v_bijectionsInsideOut_1022_, lean_object* v_e_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(v_bijectionsInsideOut_1022_, v_e_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
return v_res_1029_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(uint8_t v___x_1030_, lean_object* v_x_1031_){
_start:
{
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1___boxed(lean_object* v___x_1032_, lean_object* v_x_1033_){
_start:
{
uint8_t v___x_5308__boxed_1034_; uint8_t v_res_1035_; lean_object* v_r_1036_; 
v___x_5308__boxed_1034_ = lean_unbox(v___x_1032_);
v_res_1035_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__1(v___x_5308__boxed_1034_, v_x_1033_);
lean_dec(v_x_1033_);
v_r_1036_ = lean_box(v_res_1035_);
return v_r_1036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(lean_object* v___f_1037_, uint8_t v___x_1038_, uint8_t v___x_1039_, lean_object* v_z_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
lean_object* v___x_1046_; 
lean_inc(v___y_1044_);
lean_inc_ref(v___y_1043_);
lean_inc(v___y_1042_);
lean_inc_ref(v___y_1041_);
lean_inc_ref(v_z_1040_);
v___x_1046_ = lean_apply_6(v___f_1037_, v_z_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, lean_box(0));
if (lean_ptr_tag(v___x_1046_) == 0)
{
lean_object* v_a_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; uint8_t v___x_1051_; lean_object* v___x_1052_; 
v_a_1047_ = lean_ctor_get(v___x_1046_, 0);
lean_inc(v_a_1047_);
lean_dec_ref_known(v___x_1046_, 1);
v___x_1048_ = lean_unsigned_to_nat(1u);
v___x_1049_ = lean_mk_empty_array_with_capacity(v___x_1048_);
v___x_1050_ = lean_array_push(v___x_1049_, v_z_1040_);
v___x_1051_ = 1;
v___x_1052_ = l_Lean_Meta_mkLambdaFVars(v___x_1050_, v_a_1047_, v___x_1038_, v___x_1039_, v___x_1038_, v___x_1039_, v___x_1051_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
lean_dec_ref(v___x_1050_);
return v___x_1052_;
}
else
{
lean_dec_ref(v_z_1040_);
return v___x_1046_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2___boxed(lean_object* v___f_1053_, lean_object* v___x_1054_, lean_object* v___x_1055_, lean_object* v_z_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
uint8_t v___x_5315__boxed_1062_; uint8_t v___x_5316__boxed_1063_; lean_object* v_res_1064_; 
v___x_5315__boxed_1062_ = lean_unbox(v___x_1054_);
v___x_5316__boxed_1063_ = lean_unbox(v___x_1055_);
v_res_1064_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2(v___f_1053_, v___x_5315__boxed_1062_, v___x_5316__boxed_1063_, v_z_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
return v_res_1064_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(lean_object* v_k_1065_, lean_object* v_t_1066_){
_start:
{
if (!lean_is_scalar(v_t_1066_))
{
lean_object* v_k_1067_; lean_object* v_l_1068_; lean_object* v_r_1069_; uint8_t v___x_1070_; 
v_k_1067_ = lean_ctor_get(v_t_1066_, 1);
v_l_1068_ = lean_ctor_get(v_t_1066_, 3);
v_r_1069_ = lean_ctor_get(v_t_1066_, 4);
v___x_1070_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_1065_, v_k_1067_);
switch(v___x_1070_)
{
case 0:
{
v_t_1066_ = v_l_1068_;
goto _start;
}
case 1:
{
uint8_t v___x_1072_; 
v___x_1072_ = 1;
return v___x_1072_;
}
case 2:
{
v_t_1066_ = v_r_1069_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_1074_; 
v___x_1074_ = 0;
return v___x_1074_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg___boxed(lean_object* v_k_1075_, lean_object* v_t_1076_){
_start:
{
uint8_t v_res_1077_; lean_object* v_r_1078_; 
v_res_1077_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v_k_1075_, v_t_1076_);
lean_dec(v_t_1076_);
lean_dec(v_k_1075_);
v_r_1078_ = lean_box(v_res_1077_);
return v_r_1078_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3(lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
uint8_t v___x_1081_; 
v___x_1081_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v___y_1080_, v___y_1079_);
return v___x_1081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3___boxed(lean_object* v___y_1082_, lean_object* v___y_1083_){
_start:
{
uint8_t v_res_1084_; lean_object* v_r_1085_; 
v_res_1084_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3(v___y_1082_, v___y_1083_);
lean_dec(v___y_1083_);
lean_dec(v___y_1082_);
v_r_1085_ = lean_box(v_res_1084_);
return v_r_1085_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1(uint8_t v___x_1086_, lean_object* v_x_1087_){
_start:
{
return v___x_1086_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1___boxed(lean_object* v___x_1088_, lean_object* v_x_1089_){
_start:
{
uint8_t v___x_5379__boxed_1090_; uint8_t v_res_1091_; lean_object* v_r_1092_; 
v___x_5379__boxed_1090_ = lean_unbox(v___x_1088_);
v_res_1091_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__1(v___x_5379__boxed_1090_, v_x_1089_);
lean_dec(v_x_1089_);
v_r_1092_ = lean_box(v_res_1091_);
return v_r_1092_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0(lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
uint8_t v___x_1095_; 
v___x_1095_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v___y_1094_, v___y_1093_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0___boxed(lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
uint8_t v_res_1098_; lean_object* v_r_1099_; 
v_res_1098_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0(v___y_1096_, v___y_1097_);
lean_dec(v___y_1097_);
lean_dec(v___y_1096_);
v_r_1099_ = lean_box(v_res_1098_);
return v_r_1099_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1103_ = lean_box(0);
v___x_1104_ = lean_unsigned_to_nat(16u);
v___x_1105_ = lean_mk_array(v___x_1104_, v___x_1103_);
return v___x_1105_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1106_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__1);
v___x_1107_ = lean_unsigned_to_nat(0u);
v___x_1108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v___x_1106_);
return v___x_1108_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(lean_object* v___y_1109_, lean_object* v_as_1110_, size_t v_i_1111_, size_t v_stop_1112_, lean_object* v___y_1113_){
_start:
{
uint8_t v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = 0;
v___x_1116_ = lean_usize_dec_eq(v_i_1111_, v_stop_1112_);
if (v___x_1116_ == 0)
{
lean_object* v___f_1117_; lean_object* v___f_1118_; uint8_t v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; uint8_t v_fst_1123_; lean_object* v_mctx_1124_; lean_object* v___y_1145_; lean_object* v_mctx_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
lean_inc(v___y_1109_);
v___f_1117_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1117_, 0, v___y_1109_);
v___f_1118_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__0));
v___x_1119_ = 1;
v___x_1120_ = lean_array_uget_borrowed(v_as_1110_, v_i_1111_);
v___x_1121_ = lean_st_ref_get(v___y_1113_);
v_mctx_1150_ = lean_ctor_get(v___x_1121_, 0);
lean_inc_ref_n(v_mctx_1150_, 2);
lean_dec(v___x_1121_);
v___x_1151_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2);
v___x_1152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1151_);
lean_ctor_set(v___x_1152_, 1, v_mctx_1150_);
v___x_1153_ = l_Lean_Expr_hasFVar(v___x_1120_);
if (v___x_1153_ == 0)
{
uint8_t v___x_1154_; 
v___x_1154_ = l_Lean_Expr_hasMVar(v___x_1120_);
if (v___x_1154_ == 0)
{
lean_dec_ref_known(v___x_1152_, 2);
lean_dec_ref(v___f_1117_);
v_fst_1123_ = v___x_1154_;
v_mctx_1124_ = v_mctx_1150_;
goto v___jp_1122_;
}
else
{
lean_object* v___x_1155_; 
lean_dec_ref(v_mctx_1150_);
lean_inc(v___x_1120_);
v___x_1155_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1117_, v___f_1118_, v___x_1120_, v___x_1152_);
v___y_1145_ = v___x_1155_;
goto v___jp_1144_;
}
}
else
{
lean_object* v___x_1156_; 
lean_dec_ref(v_mctx_1150_);
lean_inc(v___x_1120_);
v___x_1156_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1117_, v___f_1118_, v___x_1120_, v___x_1152_);
v___y_1145_ = v___x_1156_;
goto v___jp_1144_;
}
v___jp_1122_:
{
lean_object* v___x_1125_; lean_object* v_cache_1126_; lean_object* v_zetaDeltaFVarIds_1127_; lean_object* v_postponed_1128_; lean_object* v_diag_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1142_; 
v___x_1125_ = lean_st_ref_take(v___y_1113_);
v_cache_1126_ = lean_ctor_get(v___x_1125_, 1);
v_zetaDeltaFVarIds_1127_ = lean_ctor_get(v___x_1125_, 2);
v_postponed_1128_ = lean_ctor_get(v___x_1125_, 3);
v_diag_1129_ = lean_ctor_get(v___x_1125_, 4);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1125_);
if (v_isSharedCheck_1142_ == 0)
{
lean_object* v_unused_1143_; 
v_unused_1143_ = lean_ctor_get(v___x_1125_, 0);
lean_dec(v_unused_1143_);
v___x_1131_ = v___x_1125_;
v_isShared_1132_ = v_isSharedCheck_1142_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_diag_1129_);
lean_inc(v_postponed_1128_);
lean_inc(v_zetaDeltaFVarIds_1127_);
lean_inc(v_cache_1126_);
lean_dec(v___x_1125_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1142_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1134_; 
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 0, v_mctx_1124_);
v___x_1134_ = v___x_1131_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v_mctx_1124_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v_cache_1126_);
lean_ctor_set(v_reuseFailAlloc_1141_, 2, v_zetaDeltaFVarIds_1127_);
lean_ctor_set(v_reuseFailAlloc_1141_, 3, v_postponed_1128_);
lean_ctor_set(v_reuseFailAlloc_1141_, 4, v_diag_1129_);
v___x_1134_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; 
v___x_1135_ = lean_st_ref_put(v___y_1113_, v___x_1134_);
if (v_fst_1123_ == 0)
{
size_t v___x_1136_; size_t v___x_1137_; 
v___x_1136_ = ((size_t)1ULL);
v___x_1137_ = lean_usize_add(v_i_1111_, v___x_1136_);
v_i_1111_ = v___x_1137_;
goto _start;
}
else
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
lean_dec(v___y_1109_);
v___x_1139_ = lean_box(v___x_1119_);
v___x_1140_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
return v___x_1140_;
}
}
}
}
v___jp_1144_:
{
lean_object* v_snd_1146_; lean_object* v_fst_1147_; lean_object* v_mctx_1148_; uint8_t v___x_1149_; 
v_snd_1146_ = lean_ctor_get(v___y_1145_, 1);
lean_inc(v_snd_1146_);
v_fst_1147_ = lean_ctor_get(v___y_1145_, 0);
lean_inc(v_fst_1147_);
lean_dec_ref(v___y_1145_);
v_mctx_1148_ = lean_ctor_get(v_snd_1146_, 1);
lean_inc_ref(v_mctx_1148_);
lean_dec(v_snd_1146_);
v___x_1149_ = lean_unbox(v_fst_1147_);
lean_dec(v_fst_1147_);
v_fst_1123_ = v___x_1149_;
v_mctx_1124_ = v_mctx_1148_;
goto v___jp_1122_;
}
}
else
{
lean_object* v___x_1157_; lean_object* v___x_1158_; 
lean_dec(v___y_1109_);
v___x_1157_ = lean_box(v___x_1115_);
v___x_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1157_);
return v___x_1158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___boxed(lean_object* v___y_1159_, lean_object* v_as_1160_, lean_object* v_i_1161_, lean_object* v_stop_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
size_t v_i_boxed_1165_; size_t v_stop_boxed_1166_; lean_object* v_res_1167_; 
v_i_boxed_1165_ = lean_unbox_usize(v_i_1161_);
lean_dec(v_i_1161_);
v_stop_boxed_1166_ = lean_unbox_usize(v_stop_1162_);
lean_dec(v_stop_1162_);
v_res_1167_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_1159_, v_as_1160_, v_i_boxed_1165_, v_stop_boxed_1166_, v___y_1163_);
lean_dec(v___y_1163_);
lean_dec_ref(v_as_1160_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(lean_object* v___y_1168_, lean_object* v_x_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
if (!lean_is_scalar(v_x_1169_))
{
lean_object* v_head_1178_; lean_object* v_tail_1179_; lean_object* v_params_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; uint8_t v___x_1183_; 
v_head_1178_ = lean_ctor_get(v_x_1169_, 0);
v_tail_1179_ = lean_ctor_get(v_x_1169_, 1);
v_params_1180_ = lean_ctor_get(v_head_1178_, 2);
v___x_1181_ = lean_unsigned_to_nat(0u);
v___x_1182_ = lean_array_get_size(v_params_1180_);
v___x_1183_ = lean_nat_dec_lt(v___x_1181_, v___x_1182_);
if (v___x_1183_ == 0)
{
v_x_1169_ = v_tail_1179_;
goto _start;
}
else
{
if (v___x_1183_ == 0)
{
v_x_1169_ = v_tail_1179_;
goto _start;
}
else
{
size_t v___x_1186_; size_t v___x_1187_; lean_object* v___x_1188_; 
v___x_1186_ = ((size_t)0ULL);
v___x_1187_ = lean_usize_of_nat(v___x_1182_);
lean_inc(v___y_1168_);
v___x_1188_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_1168_, v_params_1180_, v___x_1186_, v___x_1187_, v___y_1171_);
if (lean_ptr_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; uint8_t v___x_1190_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
v___x_1190_ = lean_unbox(v_a_1189_);
if (v___x_1190_ == 0)
{
lean_dec_ref_known(v___x_1188_, 1);
v_x_1169_ = v_tail_1179_;
goto _start;
}
else
{
lean_dec(v___y_1168_);
return v___x_1188_;
}
}
else
{
lean_dec(v___y_1168_);
return v___x_1188_;
}
}
}
}
else
{
uint8_t v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
lean_dec(v___y_1168_);
v___x_1175_ = 0;
v___x_1176_ = lean_box(v___x_1175_);
v___x_1177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1176_);
return v___x_1177_;
}
}
}
LEAN_EXPORT lean_object* l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4___boxed(lean_object* v___y_1192_, lean_object* v_x_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v_res_1199_; 
v_res_1199_ = l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(v___y_1192_, v_x_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
lean_dec(v___y_1197_);
lean_dec_ref(v___y_1196_);
lean_dec(v___y_1195_);
lean_dec_ref(v___y_1194_);
lean_dec(v_x_1193_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(lean_object* v_k_1200_, lean_object* v_b_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v___x_1207_; 
lean_inc(v___y_1205_);
lean_inc_ref(v___y_1204_);
lean_inc(v___y_1203_);
lean_inc_ref(v___y_1202_);
v___x_1207_ = lean_apply_6(v_k_1200_, v_b_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, lean_box(0));
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v_k_1208_, lean_object* v_b_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0(v_k_1208_, v_b_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(lean_object* v_name_1216_, uint8_t v_bi_1217_, lean_object* v_type_1218_, lean_object* v_k_1219_, uint8_t v_kind_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v___f_1226_; lean_object* v___x_1227_; 
v___f_1226_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1226_, 0, v_k_1219_);
v___x_1227_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1216_, v_bi_1217_, v_type_1218_, v___f_1226_, v_kind_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
if (lean_ptr_tag(v___x_1227_) == 0)
{
lean_object* v_a_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1235_; 
v_a_1228_ = lean_ctor_get(v___x_1227_, 0);
v_isSharedCheck_1235_ = !lean_is_exclusive(v___x_1227_);
if (v_isSharedCheck_1235_ == 0)
{
v___x_1230_ = v___x_1227_;
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_a_1228_);
lean_dec(v___x_1227_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1235_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1233_; 
if (v_isShared_1231_ == 0)
{
v___x_1233_ = v___x_1230_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1234_; 
v_reuseFailAlloc_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1234_, 0, v_a_1228_);
v___x_1233_ = v_reuseFailAlloc_1234_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
return v___x_1233_;
}
}
}
else
{
lean_object* v_a_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1243_; 
v_a_1236_ = lean_ctor_get(v___x_1227_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v___x_1227_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1238_ = v___x_1227_;
v_isShared_1239_ = v_isSharedCheck_1243_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_a_1236_);
lean_dec(v___x_1227_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1243_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
lean_object* v___x_1241_; 
if (v_isShared_1239_ == 0)
{
v___x_1241_ = v___x_1238_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_a_1236_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
return v___x_1241_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_name_1244_, lean_object* v_bi_1245_, lean_object* v_type_1246_, lean_object* v_k_1247_, lean_object* v_kind_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
uint8_t v_bi_boxed_1254_; uint8_t v_kind_boxed_1255_; lean_object* v_res_1256_; 
v_bi_boxed_1254_ = lean_unbox(v_bi_1245_);
v_kind_boxed_1255_ = lean_unbox(v_kind_1248_);
v_res_1256_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_1244_, v_bi_boxed_1254_, v_type_1246_, v_k_1247_, v_kind_boxed_1255_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(lean_object* v_name_1257_, lean_object* v_type_1258_, lean_object* v_k_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_){
_start:
{
uint8_t v___x_1265_; uint8_t v___x_1266_; lean_object* v___x_1267_; 
v___x_1265_ = 0;
v___x_1266_ = 0;
v___x_1267_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_1257_, v___x_1265_, v_type_1258_, v_k_1259_, v___x_1266_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_);
return v___x_1267_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg___boxed(lean_object* v_name_1268_, lean_object* v_type_1269_, lean_object* v_k_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
v_res_1276_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v_name_1268_, v_type_1269_, v_k_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
return v_res_1276_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(lean_object* v_as_1277_, size_t v_i_1278_, size_t v_stop_1279_, lean_object* v_b_1280_){
_start:
{
uint8_t v___x_1281_; 
v___x_1281_ = lean_usize_dec_eq(v_i_1278_, v_stop_1279_);
if (v___x_1281_ == 0)
{
lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; size_t v___x_1285_; size_t v___x_1286_; 
v___x_1282_ = lean_array_uget_borrowed(v_as_1277_, v_i_1278_);
v___x_1283_ = l_Lean_Expr_fvarId_x21(v___x_1282_);
v___x_1284_ = l_Lean_FVarIdSet_insert(v_b_1280_, v___x_1283_);
v___x_1285_ = ((size_t)1ULL);
v___x_1286_ = lean_usize_add(v_i_1278_, v___x_1285_);
v_i_1278_ = v___x_1286_;
v_b_1280_ = v___x_1284_;
goto _start;
}
else
{
return v_b_1280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5___boxed(lean_object* v_as_1288_, lean_object* v_i_1289_, lean_object* v_stop_1290_, lean_object* v_b_1291_){
_start:
{
size_t v_i_boxed_1292_; size_t v_stop_boxed_1293_; lean_object* v_res_1294_; 
v_i_boxed_1292_ = lean_unbox_usize(v_i_1289_);
lean_dec(v_i_1289_);
v_stop_boxed_1293_ = lean_unbox_usize(v_stop_1290_);
lean_dec(v_stop_1290_);
v_res_1294_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(v_as_1288_, v_i_boxed_1292_, v_stop_boxed_1293_, v_b_1291_);
lean_dec_ref(v_as_1288_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(lean_object* v_00_u03b1_1301_, lean_object* v_eqDecl_1302_, lean_object* v_mvarId_1303_, lean_object* v_subst_1304_, lean_object* v___x_1305_, lean_object* v_bx_1306_, lean_object* v_t_1307_, uint8_t v_symm_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_){
_start:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = lean_box(0);
v___x_1318_ = l_Lean_Meta_OneFieldStructure_bijectionWrappedFVar_x3f(v_bx_1306_, v___x_1317_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1318_) == 0)
{
lean_object* v_a_1319_; lean_object* v___x_1321_; uint8_t v_isShared_1322_; uint8_t v_isSharedCheck_1528_; 
v_a_1319_ = lean_ctor_get(v___x_1318_, 0);
v_isSharedCheck_1528_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1528_ == 0)
{
v___x_1321_ = v___x_1318_;
v_isShared_1322_ = v_isSharedCheck_1528_;
goto v_resetjp_1320_;
}
else
{
lean_inc(v_a_1319_);
lean_dec(v___x_1318_);
v___x_1321_ = lean_box(0);
v_isShared_1322_ = v_isSharedCheck_1528_;
goto v_resetjp_1320_;
}
v_resetjp_1320_:
{
if (lean_obj_tag(v_a_1319_) == 1)
{
lean_object* v_val_1323_; lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1523_; 
lean_del_object(v___x_1321_);
v_val_1323_ = lean_ctor_get(v_a_1319_, 0);
v_isSharedCheck_1523_ = !lean_is_exclusive(v_a_1319_);
if (v_isSharedCheck_1523_ == 0)
{
v___x_1325_ = v_a_1319_;
v_isShared_1326_ = v_isSharedCheck_1523_;
goto v_resetjp_1324_;
}
else
{
lean_inc(v_val_1323_);
lean_dec(v_a_1319_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1523_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v_fvarId_1327_; lean_object* v_bijectionsInsideOut_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1522_; 
v_fvarId_1327_ = lean_ctor_get(v_val_1323_, 0);
v_bijectionsInsideOut_1328_ = lean_ctor_get(v_val_1323_, 1);
v_isSharedCheck_1522_ = !lean_is_exclusive(v_val_1323_);
if (v_isSharedCheck_1522_ == 0)
{
v___x_1330_ = v_val_1323_;
v_isShared_1331_ = v_isSharedCheck_1522_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_bijectionsInsideOut_1328_);
lean_inc(v_fvarId_1327_);
lean_dec(v_val_1323_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1522_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
lean_object* v___f_1332_; lean_object* v___x_1333_; 
lean_inc(v_bijectionsInsideOut_1328_);
v___f_1332_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1332_, 0, v_bijectionsInsideOut_1328_);
lean_inc(v_fvarId_1327_);
v___x_1333_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_1327_, v___y_1309_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1513_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1336_ = v___x_1333_;
v_isShared_1337_ = v_isSharedCheck_1513_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_a_1334_);
lean_dec(v___x_1333_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1513_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
uint8_t v___x_1343_; uint8_t v___x_1344_; 
v___x_1343_ = 0;
v___x_1344_ = l_Lean_LocalDecl_isLet(v_a_1334_, v___x_1343_);
if (v___x_1344_ == 0)
{
uint8_t v___x_1345_; 
v___x_1345_ = l_Lean_LocalDecl_isImplementationDetail(v_a_1334_);
lean_dec(v_a_1334_);
if (v___x_1345_ == 0)
{
lean_object* v___f_1346_; uint8_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___f_1350_; lean_object* v___x_1351_; lean_object* v_prf_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v___y_1356_; lean_object* v___y_1357_; lean_object* v___y_1434_; uint8_t v_fst_1435_; lean_object* v_mctx_1436_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; 
lean_del_object(v___x_1336_);
v___f_1346_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__0));
v___x_1347_ = 1;
v___x_1348_ = lean_box(v___x_1343_);
v___x_1349_ = lean_box(v___x_1347_);
v___f_1350_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__2___boxed), 9, 3);
lean_closure_set(v___f_1350_, 0, v___f_1332_);
lean_closure_set(v___f_1350_, 1, v___x_1348_);
lean_closure_set(v___f_1350_, 2, v___x_1349_);
lean_inc(v_fvarId_1327_);
v___x_1351_ = l_Lean_mkFVar(v_fvarId_1327_);
v___x_1480_ = lean_unsigned_to_nat(1u);
v___x_1481_ = lean_mk_empty_array_with_capacity(v___x_1480_);
lean_inc_ref(v___x_1351_);
v___x_1482_ = lean_array_push(v___x_1481_, v___x_1351_);
v___x_1483_ = l_Lean_Meta_collectForwardDeps(v___x_1482_, v___x_1343_, v___x_1347_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1483_) == 0)
{
lean_object* v_a_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___y_1488_; lean_object* v___x_1500_; uint8_t v___x_1501_; 
v_a_1484_ = lean_ctor_get(v___x_1483_, 0);
lean_inc(v_a_1484_);
lean_dec_ref_known(v___x_1483_, 1);
v___x_1485_ = l_Lean_FVarIdSet_insert(v___x_1305_, v_fvarId_1327_);
v___x_1486_ = lean_unsigned_to_nat(0u);
v___x_1500_ = lean_array_get_size(v_a_1484_);
v___x_1501_ = lean_nat_dec_lt(v___x_1486_, v___x_1500_);
if (v___x_1501_ == 0)
{
lean_dec(v_a_1484_);
v___y_1488_ = v___x_1485_;
goto v___jp_1487_;
}
else
{
size_t v___x_1502_; size_t v___x_1503_; lean_object* v___x_1504_; 
v___x_1502_ = ((size_t)0ULL);
v___x_1503_ = lean_usize_of_nat(v___x_1500_);
v___x_1504_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__5(v_a_1484_, v___x_1502_, v___x_1503_, v___x_1485_);
lean_dec(v_a_1484_);
v___y_1488_ = v___x_1504_;
goto v___jp_1487_;
}
v___jp_1487_:
{
lean_object* v___f_1489_; lean_object* v___x_1490_; lean_object* v_mctx_1491_; lean_object* v___x_1492_; lean_object* v___x_1494_; 
lean_inc(v___y_1488_);
v___f_1489_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__3___boxed), 2, 1);
lean_closure_set(v___f_1489_, 0, v___y_1488_);
v___x_1490_ = lean_st_ref_get(v___y_1310_);
v_mctx_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc_ref_n(v_mctx_1491_, 2);
lean_dec(v___x_1490_);
v___x_1492_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2, &l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg___closed__2);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 1, v_mctx_1491_);
lean_ctor_set(v___x_1330_, 0, v___x_1492_);
v___x_1494_ = v___x_1330_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v___x_1492_);
lean_ctor_set(v_reuseFailAlloc_1499_, 1, v_mctx_1491_);
v___x_1494_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
uint8_t v___x_1495_; 
v___x_1495_ = l_Lean_Expr_hasFVar(v_t_1307_);
if (v___x_1495_ == 0)
{
uint8_t v___x_1496_; 
v___x_1496_ = l_Lean_Expr_hasMVar(v_t_1307_);
if (v___x_1496_ == 0)
{
lean_dec_ref(v___x_1494_);
lean_dec_ref(v___f_1489_);
v___y_1434_ = v___y_1488_;
v_fst_1435_ = v___x_1496_;
v_mctx_1436_ = v_mctx_1491_;
goto v___jp_1433_;
}
else
{
lean_object* v___x_1497_; 
lean_dec_ref(v_mctx_1491_);
lean_inc_ref(v_t_1307_);
v___x_1497_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1489_, v___f_1346_, v_t_1307_, v___x_1494_);
v___y_1474_ = v___y_1488_;
v___y_1475_ = v___x_1497_;
goto v___jp_1473_;
}
}
else
{
lean_object* v___x_1498_; 
lean_dec_ref(v_mctx_1491_);
lean_inc_ref(v_t_1307_);
v___x_1498_ = l___private_Lean_MetavarContext_0__Lean_DependsOn_dep_visit(v___f_1489_, v___f_1346_, v_t_1307_, v___x_1494_);
v___y_1474_ = v___y_1488_;
v___y_1475_ = v___x_1498_;
goto v___jp_1473_;
}
}
}
}
else
{
lean_object* v_a_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1512_; 
lean_dec_ref(v___x_1351_);
lean_dec_ref(v___f_1350_);
lean_del_object(v___x_1330_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_dec(v_fvarId_1327_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v_a_1505_ = lean_ctor_get(v___x_1483_, 0);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1483_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1507_ = v___x_1483_;
v_isShared_1508_ = v_isSharedCheck_1512_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_a_1505_);
lean_dec(v___x_1483_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1512_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1510_; 
if (v_isShared_1508_ == 0)
{
v___x_1510_ = v___x_1507_;
goto v_reusejp_1509_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_a_1505_);
v___x_1510_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1509_;
}
v_reusejp_1509_:
{
return v___x_1510_;
}
}
}
v___jp_1352_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___closed__2));
v___x_1359_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v___x_1358_, v_00_u03b1_1301_, v___f_1350_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1359_) == 0)
{
lean_object* v_a_1360_; lean_object* v___x_1361_; 
v_a_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_a_1360_);
lean_dec_ref_known(v___x_1359_, 1);
v___x_1361_ = l_Lean_Meta_mkCongrArg(v_a_1360_, v_prf_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1361_) == 0)
{
lean_object* v_a_1362_; lean_object* v___x_1363_; 
v_a_1362_ = lean_ctor_get(v___x_1361_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v___x_1361_, 1);
v___x_1363_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__0(v_bijectionsInsideOut_1328_, v_t_1307_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1363_) == 0)
{
lean_object* v_a_1364_; lean_object* v___x_1365_; 
v_a_1364_ = lean_ctor_get(v___x_1363_, 0);
lean_inc(v_a_1364_);
lean_dec_ref_known(v___x_1363_, 1);
v___x_1365_ = l_Lean_Meta_mkEq(v___x_1351_, v_a_1364_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1365_) == 0)
{
lean_object* v_a_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; 
v_a_1366_ = lean_ctor_get(v___x_1365_, 0);
lean_inc(v_a_1366_);
lean_dec_ref_known(v___x_1365_, 1);
v___x_1367_ = l_Lean_LocalDecl_userName(v_eqDecl_1302_);
v___x_1368_ = l_Lean_MVarId_assert(v_mvarId_1303_, v___x_1367_, v_a_1366_, v_a_1362_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1368_) == 0)
{
lean_object* v_a_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v_a_1369_ = lean_ctor_get(v___x_1368_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v___x_1368_, 1);
v___x_1370_ = l_Lean_LocalDecl_fvarId(v_eqDecl_1302_);
lean_dec_ref(v_eqDecl_1302_);
v___x_1371_ = l_Lean_MVarId_clear(v_a_1369_, v___x_1370_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1371_) == 0)
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1384_; 
v_a_1372_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1384_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1374_ = v___x_1371_;
v_isShared_1375_ = v_isSharedCheck_1384_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___x_1371_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1384_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1379_; 
v___x_1376_ = lean_unsigned_to_nat(1u);
v___x_1377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1377_, 0, v_a_1372_);
lean_ctor_set(v___x_1377_, 1, v_subst_1304_);
lean_ctor_set(v___x_1377_, 2, v___x_1376_);
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v___x_1377_);
v___x_1379_ = v___x_1325_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v___x_1377_);
v___x_1379_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1381_; 
if (v_isShared_1375_ == 0)
{
lean_ctor_set(v___x_1374_, 0, v___x_1379_);
v___x_1381_ = v___x_1374_;
goto v_reusejp_1380_;
}
else
{
lean_object* v_reuseFailAlloc_1382_; 
v_reuseFailAlloc_1382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1382_, 0, v___x_1379_);
v___x_1381_ = v_reuseFailAlloc_1382_;
goto v_reusejp_1380_;
}
v_reusejp_1380_:
{
return v___x_1381_;
}
}
}
}
else
{
lean_object* v_a_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1392_; 
lean_del_object(v___x_1325_);
lean_dec(v_subst_1304_);
v_a_1385_ = lean_ctor_get(v___x_1371_, 0);
v_isSharedCheck_1392_ = !lean_is_exclusive(v___x_1371_);
if (v_isSharedCheck_1392_ == 0)
{
v___x_1387_ = v___x_1371_;
v_isShared_1388_ = v_isSharedCheck_1392_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_a_1385_);
lean_dec(v___x_1371_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1392_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v___x_1390_; 
if (v_isShared_1388_ == 0)
{
v___x_1390_ = v___x_1387_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v_a_1385_);
v___x_1390_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
return v___x_1390_;
}
}
}
}
else
{
lean_object* v_a_1393_; lean_object* v___x_1395_; uint8_t v_isShared_1396_; uint8_t v_isSharedCheck_1400_; 
lean_del_object(v___x_1325_);
lean_dec(v_subst_1304_);
lean_dec_ref(v_eqDecl_1302_);
v_a_1393_ = lean_ctor_get(v___x_1368_, 0);
v_isSharedCheck_1400_ = !lean_is_exclusive(v___x_1368_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1395_ = v___x_1368_;
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
else
{
lean_inc(v_a_1393_);
lean_dec(v___x_1368_);
v___x_1395_ = lean_box(0);
v_isShared_1396_ = v_isSharedCheck_1400_;
goto v_resetjp_1394_;
}
v_resetjp_1394_:
{
lean_object* v___x_1398_; 
if (v_isShared_1396_ == 0)
{
v___x_1398_ = v___x_1395_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v_a_1393_);
v___x_1398_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
return v___x_1398_;
}
}
}
}
else
{
lean_object* v_a_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1408_; 
lean_dec(v_a_1362_);
lean_del_object(v___x_1325_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
v_a_1401_ = lean_ctor_get(v___x_1365_, 0);
v_isSharedCheck_1408_ = !lean_is_exclusive(v___x_1365_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1403_ = v___x_1365_;
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_a_1401_);
lean_dec(v___x_1365_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1408_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
if (v_isShared_1404_ == 0)
{
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1407_; 
v_reuseFailAlloc_1407_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1407_, 0, v_a_1401_);
v___x_1406_ = v_reuseFailAlloc_1407_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
return v___x_1406_;
}
}
}
}
else
{
lean_object* v_a_1409_; lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1416_; 
lean_dec(v_a_1362_);
lean_dec_ref(v___x_1351_);
lean_del_object(v___x_1325_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
v_a_1409_ = lean_ctor_get(v___x_1363_, 0);
v_isSharedCheck_1416_ = !lean_is_exclusive(v___x_1363_);
if (v_isSharedCheck_1416_ == 0)
{
v___x_1411_ = v___x_1363_;
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
else
{
lean_inc(v_a_1409_);
lean_dec(v___x_1363_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1416_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1414_; 
if (v_isShared_1412_ == 0)
{
v___x_1414_ = v___x_1411_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_a_1409_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
}
}
else
{
lean_object* v_a_1417_; lean_object* v___x_1419_; uint8_t v_isShared_1420_; uint8_t v_isSharedCheck_1424_; 
lean_dec_ref(v___x_1351_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
v_a_1417_ = lean_ctor_get(v___x_1361_, 0);
v_isSharedCheck_1424_ = !lean_is_exclusive(v___x_1361_);
if (v_isSharedCheck_1424_ == 0)
{
v___x_1419_ = v___x_1361_;
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
else
{
lean_inc(v_a_1417_);
lean_dec(v___x_1361_);
v___x_1419_ = lean_box(0);
v_isShared_1420_ = v_isSharedCheck_1424_;
goto v_resetjp_1418_;
}
v_resetjp_1418_:
{
lean_object* v___x_1422_; 
if (v_isShared_1420_ == 0)
{
v___x_1422_ = v___x_1419_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1423_; 
v_reuseFailAlloc_1423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1423_, 0, v_a_1417_);
v___x_1422_ = v_reuseFailAlloc_1423_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
return v___x_1422_;
}
}
}
}
else
{
lean_object* v_a_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1432_; 
lean_dec_ref(v_prf_1353_);
lean_dec_ref(v___x_1351_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
v_a_1425_ = lean_ctor_get(v___x_1359_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v___x_1359_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1427_ = v___x_1359_;
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_a_1425_);
lean_dec(v___x_1359_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1430_; 
if (v_isShared_1428_ == 0)
{
v___x_1430_ = v___x_1427_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_a_1425_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
}
}
v___jp_1433_:
{
lean_object* v___x_1437_; lean_object* v_cache_1438_; lean_object* v_zetaDeltaFVarIds_1439_; lean_object* v_postponed_1440_; lean_object* v_diag_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1471_; 
v___x_1437_ = lean_st_ref_take(v___y_1310_);
v_cache_1438_ = lean_ctor_get(v___x_1437_, 1);
v_zetaDeltaFVarIds_1439_ = lean_ctor_get(v___x_1437_, 2);
v_postponed_1440_ = lean_ctor_get(v___x_1437_, 3);
v_diag_1441_ = lean_ctor_get(v___x_1437_, 4);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___x_1437_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; 
v_unused_1472_ = lean_ctor_get(v___x_1437_, 0);
lean_dec(v_unused_1472_);
v___x_1443_ = v___x_1437_;
v_isShared_1444_ = v_isSharedCheck_1471_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_diag_1441_);
lean_inc(v_postponed_1440_);
lean_inc(v_zetaDeltaFVarIds_1439_);
lean_inc(v_cache_1438_);
lean_dec(v___x_1437_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1471_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v___x_1446_; 
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 0, v_mctx_1436_);
v___x_1446_ = v___x_1443_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v_mctx_1436_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_cache_1438_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_zetaDeltaFVarIds_1439_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_postponed_1440_);
lean_ctor_set(v_reuseFailAlloc_1470_, 4, v_diag_1441_);
v___x_1446_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
lean_object* v___x_1447_; 
v___x_1447_ = lean_st_ref_put(v___y_1310_, v___x_1446_);
if (v_fst_1435_ == 0)
{
lean_object* v___x_1448_; 
v___x_1448_ = l_List_anyM___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__4(v___y_1434_, v_bijectionsInsideOut_1328_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1448_) == 0)
{
lean_object* v_a_1449_; uint8_t v___x_1450_; 
v_a_1449_ = lean_ctor_get(v___x_1448_, 0);
lean_inc(v_a_1449_);
lean_dec_ref_known(v___x_1448_, 1);
v___x_1450_ = lean_unbox(v_a_1449_);
lean_dec(v_a_1449_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1451_; 
lean_inc_ref(v_eqDecl_1302_);
v___x_1451_ = l_Lean_LocalDecl_toExpr(v_eqDecl_1302_);
if (v_symm_1308_ == 0)
{
v_prf_1353_ = v___x_1451_;
v___y_1354_ = v___y_1309_;
v___y_1355_ = v___y_1310_;
v___y_1356_ = v___y_1311_;
v___y_1357_ = v___y_1312_;
goto v___jp_1352_;
}
else
{
lean_object* v___x_1452_; 
v___x_1452_ = l_Lean_Meta_mkEqSymm(v___x_1451_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_);
if (lean_ptr_tag(v___x_1452_) == 0)
{
lean_object* v_a_1453_; 
v_a_1453_ = lean_ctor_get(v___x_1452_, 0);
lean_inc(v_a_1453_);
lean_dec_ref_known(v___x_1452_, 1);
v_prf_1353_ = v_a_1453_;
v___y_1354_ = v___y_1309_;
v___y_1355_ = v___y_1310_;
v___y_1356_ = v___y_1311_;
v___y_1357_ = v___y_1312_;
goto v___jp_1352_;
}
else
{
lean_object* v_a_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1461_; 
lean_dec_ref(v___x_1351_);
lean_dec_ref(v___f_1350_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v_a_1454_ = lean_ctor_get(v___x_1452_, 0);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1452_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1456_ = v___x_1452_;
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_a_1454_);
lean_dec(v___x_1452_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v___x_1459_; 
if (v_isShared_1457_ == 0)
{
v___x_1459_ = v___x_1456_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_a_1454_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1351_);
lean_dec_ref(v___f_1350_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
goto v___jp_1314_;
}
}
else
{
lean_object* v_a_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1469_; 
lean_dec_ref(v___x_1351_);
lean_dec_ref(v___f_1350_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v_a_1462_ = lean_ctor_get(v___x_1448_, 0);
v_isSharedCheck_1469_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1469_ == 0)
{
v___x_1464_ = v___x_1448_;
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_a_1462_);
lean_dec(v___x_1448_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1469_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1467_; 
if (v_isShared_1465_ == 0)
{
v___x_1467_ = v___x_1464_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v_a_1462_);
v___x_1467_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
return v___x_1467_;
}
}
}
}
else
{
lean_dec(v___y_1434_);
lean_dec_ref(v___x_1351_);
lean_dec_ref(v___f_1350_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
goto v___jp_1314_;
}
}
}
}
v___jp_1473_:
{
lean_object* v_snd_1476_; lean_object* v_fst_1477_; lean_object* v_mctx_1478_; uint8_t v___x_1479_; 
v_snd_1476_ = lean_ctor_get(v___y_1475_, 1);
lean_inc(v_snd_1476_);
v_fst_1477_ = lean_ctor_get(v___y_1475_, 0);
lean_inc(v_fst_1477_);
lean_dec_ref(v___y_1475_);
v_mctx_1478_ = lean_ctor_get(v_snd_1476_, 1);
lean_inc_ref(v_mctx_1478_);
lean_dec(v_snd_1476_);
v___x_1479_ = lean_unbox(v_fst_1477_);
lean_dec(v_fst_1477_);
v___y_1434_ = v___y_1474_;
v_fst_1435_ = v___x_1479_;
v_mctx_1436_ = v_mctx_1478_;
goto v___jp_1433_;
}
}
else
{
lean_dec_ref(v___f_1332_);
lean_del_object(v___x_1330_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_dec(v_fvarId_1327_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
goto v___jp_1338_;
}
}
else
{
lean_dec(v_a_1334_);
lean_dec_ref(v___f_1332_);
lean_del_object(v___x_1330_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_dec(v_fvarId_1327_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
goto v___jp_1338_;
}
v___jp_1338_:
{
lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1339_ = lean_box(0);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 0, v___x_1339_);
v___x_1341_ = v___x_1336_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1339_);
v___x_1341_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
return v___x_1341_;
}
}
}
}
else
{
lean_object* v_a_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1521_; 
lean_dec_ref(v___f_1332_);
lean_del_object(v___x_1330_);
lean_dec(v_bijectionsInsideOut_1328_);
lean_dec(v_fvarId_1327_);
lean_del_object(v___x_1325_);
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v_a_1514_ = lean_ctor_get(v___x_1333_, 0);
v_isSharedCheck_1521_ = !lean_is_exclusive(v___x_1333_);
if (v_isSharedCheck_1521_ == 0)
{
v___x_1516_ = v___x_1333_;
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_a_1514_);
lean_dec(v___x_1333_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1521_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1519_; 
if (v_isShared_1517_ == 0)
{
v___x_1519_ = v___x_1516_;
goto v_reusejp_1518_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v_a_1514_);
v___x_1519_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1518_;
}
v_reusejp_1518_:
{
return v___x_1519_;
}
}
}
}
}
}
else
{
lean_object* v___x_1524_; lean_object* v___x_1526_; 
lean_dec(v_a_1319_);
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v___x_1524_ = lean_box(0);
if (v_isShared_1322_ == 0)
{
lean_ctor_set(v___x_1321_, 0, v___x_1524_);
v___x_1526_ = v___x_1321_;
goto v_reusejp_1525_;
}
else
{
lean_object* v_reuseFailAlloc_1527_; 
v_reuseFailAlloc_1527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1527_, 0, v___x_1524_);
v___x_1526_ = v_reuseFailAlloc_1527_;
goto v_reusejp_1525_;
}
v_reusejp_1525_:
{
return v___x_1526_;
}
}
}
}
else
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1536_; 
lean_dec_ref(v_t_1307_);
lean_dec(v___x_1305_);
lean_dec(v_subst_1304_);
lean_dec(v_mvarId_1303_);
lean_dec_ref(v_eqDecl_1302_);
lean_dec_ref(v_00_u03b1_1301_);
v_a_1529_ = lean_ctor_get(v___x_1318_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1318_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1531_ = v___x_1318_;
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1318_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_a_1529_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
v___jp_1314_:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; 
v___x_1315_ = lean_box(0);
v___x_1316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1316_, 0, v___x_1315_);
return v___x_1316_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4___boxed(lean_object* v_00_u03b1_1537_, lean_object* v_eqDecl_1538_, lean_object* v_mvarId_1539_, lean_object* v_subst_1540_, lean_object* v___x_1541_, lean_object* v_bx_1542_, lean_object* v_t_1543_, lean_object* v_symm_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_){
_start:
{
uint8_t v_symm_boxed_1550_; lean_object* v_res_1551_; 
v_symm_boxed_1550_ = lean_unbox(v_symm_1544_);
v_res_1551_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1537_, v_eqDecl_1538_, v_mvarId_1539_, v_subst_1540_, v___x_1541_, v_bx_1542_, v_t_1543_, v_symm_boxed_1550_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_);
lean_dec(v___y_1548_);
lean_dec_ref(v___y_1547_);
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(lean_object* v_mvarId_1552_, lean_object* v_eqDecl_1553_, lean_object* v_subst_1554_, lean_object* v_00_u03b1_1555_, lean_object* v_a_1556_, lean_object* v_b_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_){
_start:
{
lean_object* v___x_1563_; uint8_t v___x_1564_; lean_object* v___x_1565_; 
v___x_1563_ = lean_box(1);
v___x_1564_ = 0;
lean_inc_ref(v_b_1557_);
lean_inc_ref(v_a_1556_);
lean_inc(v_subst_1554_);
lean_inc(v_mvarId_1552_);
lean_inc_ref(v_eqDecl_1553_);
lean_inc_ref(v_00_u03b1_1555_);
v___x_1565_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1555_, v_eqDecl_1553_, v_mvarId_1552_, v_subst_1554_, v___x_1563_, v_a_1556_, v_b_1557_, v___x_1564_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_);
if (lean_ptr_tag(v___x_1565_) == 0)
{
lean_object* v_a_1566_; 
v_a_1566_ = lean_ctor_get(v___x_1565_, 0);
if (lean_obj_tag(v_a_1566_) == 1)
{
lean_dec_ref(v_b_1557_);
lean_dec_ref(v_a_1556_);
lean_dec_ref(v_00_u03b1_1555_);
lean_dec(v_subst_1554_);
lean_dec_ref(v_eqDecl_1553_);
lean_dec(v_mvarId_1552_);
return v___x_1565_;
}
else
{
uint8_t v___x_1567_; lean_object* v___x_1568_; 
lean_dec_ref_known(v___x_1565_, 1);
v___x_1567_ = 1;
v___x_1568_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___lam__4(v_00_u03b1_1555_, v_eqDecl_1553_, v_mvarId_1552_, v_subst_1554_, v___x_1563_, v_b_1557_, v_a_1556_, v___x_1567_, v_a_1558_, v_a_1559_, v_a_1560_, v_a_1561_);
return v___x_1568_;
}
}
else
{
lean_dec_ref(v_b_1557_);
lean_dec_ref(v_a_1556_);
lean_dec_ref(v_00_u03b1_1555_);
lean_dec(v_subst_1554_);
lean_dec_ref(v_eqDecl_1553_);
lean_dec(v_mvarId_1552_);
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f___boxed(lean_object* v_mvarId_1569_, lean_object* v_eqDecl_1570_, lean_object* v_subst_1571_, lean_object* v_00_u03b1_1572_, lean_object* v_a_1573_, lean_object* v_b_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_){
_start:
{
lean_object* v_res_1580_; 
v_res_1580_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(v_mvarId_1569_, v_eqDecl_1570_, v_subst_1571_, v_00_u03b1_1572_, v_a_1573_, v_b_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_);
lean_dec(v_a_1578_);
lean_dec_ref(v_a_1577_);
lean_dec(v_a_1576_);
lean_dec_ref(v_a_1575_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(lean_object* v_00_u03b1_1581_, lean_object* v_name_1582_, uint8_t v_bi_1583_, lean_object* v_type_1584_, lean_object* v_k_1585_, uint8_t v_kind_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_){
_start:
{
lean_object* v___x_1592_; 
v___x_1592_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___redArg(v_name_1582_, v_bi_1583_, v_type_1584_, v_k_1585_, v_kind_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
return v___x_1592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1593_, lean_object* v_name_1594_, lean_object* v_bi_1595_, lean_object* v_type_1596_, lean_object* v_k_1597_, lean_object* v_kind_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_){
_start:
{
uint8_t v_bi_boxed_1604_; uint8_t v_kind_boxed_1605_; lean_object* v_res_1606_; 
v_bi_boxed_1604_ = lean_unbox(v_bi_1595_);
v_kind_boxed_1605_ = lean_unbox(v_kind_1598_);
v_res_1606_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1_spec__1(v_00_u03b1_1593_, v_name_1594_, v_bi_boxed_1604_, v_type_1596_, v_k_1597_, v_kind_boxed_1605_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
return v_res_1606_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(lean_object* v_00_u03b1_1607_, lean_object* v_name_1608_, lean_object* v_type_1609_, lean_object* v_k_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
lean_object* v___x_1616_; 
v___x_1616_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___redArg(v_name_1608_, v_type_1609_, v_k_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
return v___x_1616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1___boxed(lean_object* v_00_u03b1_1617_, lean_object* v_name_1618_, lean_object* v_type_1619_, lean_object* v_k_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v_res_1626_; 
v_res_1626_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__1(v_00_u03b1_1617_, v_name_1618_, v_type_1619_, v_k_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_);
lean_dec(v___y_1624_);
lean_dec_ref(v___y_1623_);
lean_dec(v___y_1622_);
lean_dec_ref(v___y_1621_);
return v_res_1626_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(lean_object* v_00_u03b2_1627_, lean_object* v_k_1628_, lean_object* v_t_1629_){
_start:
{
uint8_t v___x_1630_; 
v___x_1630_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___redArg(v_k_1628_, v_t_1629_);
return v___x_1630_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2___boxed(lean_object* v_00_u03b2_1631_, lean_object* v_k_1632_, lean_object* v_t_1633_){
_start:
{
uint8_t v_res_1634_; lean_object* v_r_1635_; 
v_res_1634_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__2(v_00_u03b2_1631_, v_k_1632_, v_t_1633_);
lean_dec(v_t_1633_);
lean_dec(v_k_1632_);
v_r_1635_ = lean_box(v_res_1634_);
return v_r_1635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(lean_object* v___y_1636_, lean_object* v_as_1637_, size_t v_i_1638_, size_t v_stop_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v___x_1645_; 
v___x_1645_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___redArg(v___y_1636_, v_as_1637_, v_i_1638_, v_stop_1639_, v___y_1641_);
return v___x_1645_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3___boxed(lean_object* v___y_1646_, lean_object* v_as_1647_, lean_object* v_i_1648_, lean_object* v_stop_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_){
_start:
{
size_t v_i_boxed_1655_; size_t v_stop_boxed_1656_; lean_object* v_res_1657_; 
v_i_boxed_1655_ = lean_unbox_usize(v_i_1648_);
lean_dec(v_i_1648_);
v_stop_boxed_1656_ = lean_unbox_usize(v_stop_1649_);
lean_dec(v_stop_1649_);
v_res_1657_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f_spec__3(v___y_1646_, v_as_1647_, v_i_boxed_1655_, v_stop_boxed_1656_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_);
lean_dec(v___y_1653_);
lean_dec_ref(v___y_1652_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
lean_dec_ref(v_as_1647_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(lean_object* v_x_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v___x_1664_; 
v___x_1664_ = l_Lean_Meta_saveState___redArg(v___y_1660_, v___y_1662_);
if (lean_ptr_tag(v___x_1664_) == 0)
{
lean_object* v_a_1665_; lean_object* v___x_1666_; 
v_a_1665_ = lean_ctor_get(v___x_1664_, 0);
lean_inc(v_a_1665_);
lean_dec_ref_known(v___x_1664_, 1);
lean_inc(v___y_1662_);
lean_inc_ref(v___y_1661_);
lean_inc(v___y_1660_);
lean_inc_ref(v___y_1659_);
v___x_1666_ = lean_apply_5(v_x_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, lean_box(0));
if (lean_ptr_tag(v___x_1666_) == 0)
{
lean_object* v_a_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1675_; 
lean_dec(v_a_1665_);
v_a_1667_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1675_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1669_ = v___x_1666_;
v_isShared_1670_ = v_isSharedCheck_1675_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_a_1667_);
lean_dec(v___x_1666_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1675_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; lean_object* v___x_1673_; 
v___x_1671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1671_, 0, v_a_1667_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 0, v___x_1671_);
v___x_1673_ = v___x_1669_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v___x_1671_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
return v___x_1673_;
}
}
}
else
{
lean_object* v_a_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1706_; 
v_a_1676_ = lean_ctor_get(v___x_1666_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v___x_1666_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1678_ = v___x_1666_;
v_isShared_1679_ = v_isSharedCheck_1706_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_a_1676_);
lean_dec(v___x_1666_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1706_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
uint8_t v___x_1680_; 
v___x_1680_ = l_Lean_Exception_isInterrupt(v_a_1676_);
if (v___x_1680_ == 0)
{
uint8_t v___x_1681_; 
lean_inc(v_a_1676_);
v___x_1681_ = l_Lean_Exception_isRuntime(v_a_1676_);
if (v___x_1681_ == 0)
{
lean_object* v___x_1682_; 
lean_del_object(v___x_1678_);
lean_dec(v_a_1676_);
v___x_1682_ = l_Lean_Meta_SavedState_restore___redArg(v_a_1665_, v___y_1660_, v___y_1662_);
if (lean_ptr_tag(v___x_1682_) == 0)
{
lean_object* v___x_1684_; uint8_t v_isShared_1685_; uint8_t v_isSharedCheck_1690_; 
v_isSharedCheck_1690_ = !lean_is_exclusive(v___x_1682_);
if (v_isSharedCheck_1690_ == 0)
{
lean_object* v_unused_1691_; 
v_unused_1691_ = lean_ctor_get(v___x_1682_, 0);
lean_dec(v_unused_1691_);
v___x_1684_ = v___x_1682_;
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
else
{
lean_dec(v___x_1682_);
v___x_1684_ = lean_box(0);
v_isShared_1685_ = v_isSharedCheck_1690_;
goto v_resetjp_1683_;
}
v_resetjp_1683_:
{
lean_object* v___x_1686_; lean_object* v___x_1688_; 
v___x_1686_ = lean_box(0);
if (v_isShared_1685_ == 0)
{
lean_ctor_set(v___x_1684_, 0, v___x_1686_);
v___x_1688_ = v___x_1684_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v___x_1686_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
else
{
lean_object* v_a_1692_; lean_object* v___x_1694_; uint8_t v_isShared_1695_; uint8_t v_isSharedCheck_1699_; 
v_a_1692_ = lean_ctor_get(v___x_1682_, 0);
v_isSharedCheck_1699_ = !lean_is_exclusive(v___x_1682_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1694_ = v___x_1682_;
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
else
{
lean_inc(v_a_1692_);
lean_dec(v___x_1682_);
v___x_1694_ = lean_box(0);
v_isShared_1695_ = v_isSharedCheck_1699_;
goto v_resetjp_1693_;
}
v_resetjp_1693_:
{
lean_object* v___x_1697_; 
if (v_isShared_1695_ == 0)
{
v___x_1697_ = v___x_1694_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_a_1692_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
return v___x_1697_;
}
}
}
}
else
{
lean_object* v___x_1701_; 
lean_dec(v_a_1665_);
if (v_isShared_1679_ == 0)
{
v___x_1701_ = v___x_1678_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_a_1676_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
else
{
lean_object* v___x_1704_; 
lean_dec(v_a_1665_);
if (v_isShared_1679_ == 0)
{
v___x_1704_ = v___x_1678_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_a_1676_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
return v___x_1704_;
}
}
}
}
}
else
{
lean_object* v_a_1707_; lean_object* v___x_1709_; uint8_t v_isShared_1710_; uint8_t v_isSharedCheck_1714_; 
lean_dec_ref(v_x_1658_);
v_a_1707_ = lean_ctor_get(v___x_1664_, 0);
v_isSharedCheck_1714_ = !lean_is_exclusive(v___x_1664_);
if (v_isSharedCheck_1714_ == 0)
{
v___x_1709_ = v___x_1664_;
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
else
{
lean_inc(v_a_1707_);
lean_dec(v___x_1664_);
v___x_1709_ = lean_box(0);
v_isShared_1710_ = v_isSharedCheck_1714_;
goto v_resetjp_1708_;
}
v_resetjp_1708_:
{
lean_object* v___x_1712_; 
if (v_isShared_1710_ == 0)
{
v___x_1712_ = v___x_1709_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1713_; 
v_reuseFailAlloc_1713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1713_, 0, v_a_1707_);
v___x_1712_ = v_reuseFailAlloc_1713_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
return v___x_1712_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg___boxed(lean_object* v_x_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(lean_object* v_00_u03b1_1722_, lean_object* v_x_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___boxed(lean_object* v_00_u03b1_1730_, lean_object* v_x_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_){
_start:
{
lean_object* v_res_1737_; 
v_res_1737_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(v_00_u03b1_1730_, v_x_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_);
lean_dec(v___y_1735_);
lean_dec_ref(v___y_1734_);
lean_dec(v___y_1733_);
lean_dec_ref(v___y_1732_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(lean_object* v_msgData_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
lean_object* v___x_1744_; lean_object* v_env_1745_; uint8_t v___x_1746_; lean_object* v_env_1747_; lean_object* v___x_1748_; lean_object* v_toCold_1749_; lean_object* v_mctx_1750_; lean_object* v_lctx_1751_; lean_object* v_options_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1744_ = lean_st_ref_get(v___y_1742_);
v_env_1745_ = lean_ctor_get(v___x_1744_, 0);
lean_inc_ref(v_env_1745_);
lean_dec(v___x_1744_);
v___x_1746_ = 0;
v_env_1747_ = l_Lean_Environment_setRecordingDeps(v_env_1745_, v___x_1746_);
v___x_1748_ = lean_st_ref_get(v___y_1740_);
v_toCold_1749_ = lean_ctor_get(v___y_1741_, 0);
v_mctx_1750_ = lean_ctor_get(v___x_1748_, 0);
lean_inc_ref(v_mctx_1750_);
lean_dec(v___x_1748_);
v_lctx_1751_ = lean_ctor_get(v___y_1739_, 2);
v_options_1752_ = lean_ctor_get(v_toCold_1749_, 2);
lean_inc_ref(v_options_1752_);
lean_inc_ref(v_lctx_1751_);
v___x_1753_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1753_, 0, v_env_1747_);
lean_ctor_set(v___x_1753_, 1, v_mctx_1750_);
lean_ctor_set(v___x_1753_, 2, v_lctx_1751_);
lean_ctor_set(v___x_1753_, 3, v_options_1752_);
v___x_1754_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
lean_ctor_set(v___x_1754_, 1, v_msgData_1738_);
v___x_1755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1755_, 0, v___x_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1___boxed(lean_object* v_msgData_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
lean_object* v_res_1762_; 
v_res_1762_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msgData_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
return v_res_1762_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(lean_object* v_msg_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
lean_object* v_ref_1769_; lean_object* v___x_1770_; lean_object* v_a_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1779_; 
v_ref_1769_ = lean_ctor_get(v___y_1766_, 2);
v___x_1770_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msg_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
v_a_1771_ = lean_ctor_get(v___x_1770_, 0);
v_isSharedCheck_1779_ = !lean_is_exclusive(v___x_1770_);
if (v_isSharedCheck_1779_ == 0)
{
v___x_1773_ = v___x_1770_;
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_a_1771_);
lean_dec(v___x_1770_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1779_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v___x_1777_; 
lean_inc(v_ref_1769_);
v___x_1775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1775_, 0, v_ref_1769_);
lean_ctor_set(v___x_1775_, 1, v_a_1771_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set_tag(v___x_1773_, 1);
lean_ctor_set(v___x_1773_, 0, v___x_1775_);
v___x_1777_ = v___x_1773_;
goto v_reusejp_1776_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v___x_1775_);
v___x_1777_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1776_;
}
v_reusejp_1776_:
{
return v___x_1777_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg___boxed(lean_object* v_msg_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1780_, v___y_1781_, v___y_1782_, v___y_1783_, v___y_1784_);
lean_dec(v___y_1784_);
lean_dec_ref(v___y_1783_);
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
return v_res_1786_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1(void){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0));
v___x_1789_ = l_Lean_stringToMessageData(v___x_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(lean_object* v_mvarId_1790_, lean_object* v_eqFVarId_1791_, lean_object* v_subst_1792_, lean_object* v_acyclic_1793_, lean_object* v_eqDecl_1794_, lean_object* v_a_1795_, lean_object* v_b_1796_, uint8_t v_symm_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_){
_start:
{
uint8_t v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; 
v___x_1803_ = 1;
v___x_1804_ = lean_box(v_symm_1797_);
v___x_1805_ = lean_box(v___x_1803_);
v___x_1806_ = lean_box(v___x_1803_);
lean_inc(v_subst_1792_);
lean_inc(v_eqFVarId_1791_);
lean_inc(v_mvarId_1790_);
v___x_1807_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___boxed), 11, 6);
lean_closure_set(v___x_1807_, 0, v_mvarId_1790_);
lean_closure_set(v___x_1807_, 1, v_eqFVarId_1791_);
lean_closure_set(v___x_1807_, 2, v___x_1804_);
lean_closure_set(v___x_1807_, 3, v_subst_1792_);
lean_closure_set(v___x_1807_, 4, v___x_1805_);
lean_closure_set(v___x_1807_, 5, v___x_1806_);
v___x_1808_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v___x_1807_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
if (lean_ptr_tag(v___x_1808_) == 0)
{
lean_object* v_a_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1884_; 
v_a_1809_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1811_ = v___x_1808_;
v_isShared_1812_ = v_isSharedCheck_1884_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_a_1809_);
lean_dec(v___x_1808_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1884_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
if (lean_obj_tag(v_a_1809_) == 1)
{
lean_object* v_val_1813_; lean_object* v___x_1815_; uint8_t v_isShared_1816_; uint8_t v_isSharedCheck_1827_; 
lean_dec_ref(v_b_1796_);
lean_dec_ref(v_a_1795_);
lean_dec_ref(v_acyclic_1793_);
lean_dec(v_subst_1792_);
lean_dec(v_eqFVarId_1791_);
lean_dec(v_mvarId_1790_);
v_val_1813_ = lean_ctor_get(v_a_1809_, 0);
v_isSharedCheck_1827_ = !lean_is_exclusive(v_a_1809_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1815_ = v_a_1809_;
v_isShared_1816_ = v_isSharedCheck_1827_;
goto v_resetjp_1814_;
}
else
{
lean_inc(v_val_1813_);
lean_dec(v_a_1809_);
v___x_1815_ = lean_box(0);
v_isShared_1816_ = v_isSharedCheck_1827_;
goto v_resetjp_1814_;
}
v_resetjp_1814_:
{
lean_object* v_fst_1817_; lean_object* v_snd_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1822_; 
v_fst_1817_ = lean_ctor_get(v_val_1813_, 0);
lean_inc(v_fst_1817_);
v_snd_1818_ = lean_ctor_get(v_val_1813_, 1);
lean_inc(v_snd_1818_);
lean_dec(v_val_1813_);
v___x_1819_ = lean_unsigned_to_nat(0u);
v___x_1820_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1820_, 0, v_snd_1818_);
lean_ctor_set(v___x_1820_, 1, v_fst_1817_);
lean_ctor_set(v___x_1820_, 2, v___x_1819_);
if (v_isShared_1816_ == 0)
{
lean_ctor_set(v___x_1815_, 0, v___x_1820_);
v___x_1822_ = v___x_1815_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1826_; 
v_reuseFailAlloc_1826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1826_, 0, v___x_1820_);
v___x_1822_ = v_reuseFailAlloc_1826_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
lean_object* v___x_1824_; 
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v___x_1822_);
v___x_1824_ = v___x_1811_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1822_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
}
else
{
lean_object* v___x_1828_; 
lean_del_object(v___x_1811_);
lean_dec(v_a_1809_);
v___x_1828_ = l_Lean_Meta_isExprDefEq(v_a_1795_, v_b_1796_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v_a_1829_; uint8_t v___x_1830_; 
v_a_1829_ = lean_ctor_get(v___x_1828_, 0);
lean_inc(v_a_1829_);
lean_dec_ref_known(v___x_1828_, 1);
v___x_1830_ = lean_unbox(v_a_1829_);
lean_dec(v_a_1829_);
if (v___x_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
lean_dec(v_subst_1792_);
v___x_1831_ = l_Lean_mkFVar(v_eqFVarId_1791_);
lean_inc(v_a_1801_);
lean_inc_ref(v_a_1800_);
lean_inc(v_a_1799_);
lean_inc_ref(v_a_1798_);
v___x_1832_ = lean_apply_7(v_acyclic_1793_, v_mvarId_1790_, v___x_1831_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, lean_box(0));
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1847_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1847_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1847_ == 0)
{
v___x_1835_ = v___x_1832_;
v_isShared_1836_ = v_isSharedCheck_1847_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_a_1833_);
lean_dec(v___x_1832_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1847_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
uint8_t v___x_1837_; 
v___x_1837_ = lean_unbox(v_a_1833_);
lean_dec(v_a_1833_);
if (v___x_1837_ == 0)
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
lean_del_object(v___x_1835_);
v___x_1838_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1839_ = l_Lean_LocalDecl_type(v_eqDecl_1794_);
v___x_1840_ = l_Lean_indentExpr(v___x_1839_);
v___x_1841_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1838_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
v___x_1842_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1841_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
return v___x_1842_;
}
else
{
lean_object* v___x_1843_; lean_object* v___x_1845_; 
v___x_1843_ = lean_box(0);
if (v_isShared_1836_ == 0)
{
lean_ctor_set(v___x_1835_, 0, v___x_1843_);
v___x_1845_ = v___x_1835_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1846_; 
v_reuseFailAlloc_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1846_, 0, v___x_1843_);
v___x_1845_ = v_reuseFailAlloc_1846_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
return v___x_1845_;
}
}
}
}
else
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1855_; 
v_a_1848_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1850_ = v___x_1832_;
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v___x_1832_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1853_; 
if (v_isShared_1851_ == 0)
{
v___x_1853_ = v___x_1850_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_a_1848_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
return v___x_1853_;
}
}
}
}
else
{
lean_object* v___x_1856_; 
lean_dec_ref(v_acyclic_1793_);
v___x_1856_ = l_Lean_MVarId_clear(v_mvarId_1790_, v_eqFVarId_1791_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
if (lean_ptr_tag(v___x_1856_) == 0)
{
lean_object* v_a_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1867_; 
v_a_1857_ = lean_ctor_get(v___x_1856_, 0);
v_isSharedCheck_1867_ = !lean_is_exclusive(v___x_1856_);
if (v_isSharedCheck_1867_ == 0)
{
v___x_1859_ = v___x_1856_;
v_isShared_1860_ = v_isSharedCheck_1867_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_a_1857_);
lean_dec(v___x_1856_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1867_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1865_; 
v___x_1861_ = lean_unsigned_to_nat(0u);
v___x_1862_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1862_, 0, v_a_1857_);
lean_ctor_set(v___x_1862_, 1, v_subst_1792_);
lean_ctor_set(v___x_1862_, 2, v___x_1861_);
v___x_1863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v___x_1863_);
v___x_1865_ = v___x_1859_;
goto v_reusejp_1864_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1863_);
v___x_1865_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1864_;
}
v_reusejp_1864_:
{
return v___x_1865_;
}
}
}
else
{
lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1875_; 
lean_dec(v_subst_1792_);
v_a_1868_ = lean_ctor_get(v___x_1856_, 0);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1856_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1870_ = v___x_1856_;
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1856_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1875_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1873_; 
if (v_isShared_1871_ == 0)
{
v___x_1873_ = v___x_1870_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_a_1868_);
v___x_1873_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
return v___x_1873_;
}
}
}
}
}
else
{
lean_object* v_a_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1883_; 
lean_dec_ref(v_acyclic_1793_);
lean_dec(v_subst_1792_);
lean_dec(v_eqFVarId_1791_);
lean_dec(v_mvarId_1790_);
v_a_1876_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1883_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1883_ == 0)
{
v___x_1878_ = v___x_1828_;
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_a_1876_);
lean_dec(v___x_1828_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1883_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1879_ == 0)
{
v___x_1881_ = v___x_1878_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_a_1876_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
}
}
}
else
{
lean_object* v_a_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1892_; 
lean_dec_ref(v_b_1796_);
lean_dec_ref(v_a_1795_);
lean_dec_ref(v_acyclic_1793_);
lean_dec(v_subst_1792_);
lean_dec(v_eqFVarId_1791_);
lean_dec(v_mvarId_1790_);
v_a_1885_ = lean_ctor_get(v___x_1808_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1808_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1887_ = v___x_1808_;
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_a_1885_);
lean_dec(v___x_1808_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1890_; 
if (v_isShared_1888_ == 0)
{
v___x_1890_ = v___x_1887_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v_a_1885_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___boxed(lean_object* v_mvarId_1893_, lean_object* v_eqFVarId_1894_, lean_object* v_subst_1895_, lean_object* v_acyclic_1896_, lean_object* v_eqDecl_1897_, lean_object* v_a_1898_, lean_object* v_b_1899_, lean_object* v_symm_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_){
_start:
{
uint8_t v_symm_boxed_1906_; lean_object* v_res_1907_; 
v_symm_boxed_1906_ = lean_unbox(v_symm_1900_);
v_res_1907_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_1893_, v_eqFVarId_1894_, v_subst_1895_, v_acyclic_1896_, v_eqDecl_1897_, v_a_1898_, v_b_1899_, v_symm_boxed_1906_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_);
lean_dec(v_a_1904_);
lean_dec_ref(v_a_1903_);
lean_dec(v_a_1902_);
lean_dec_ref(v_a_1901_);
lean_dec_ref(v_eqDecl_1897_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(lean_object* v_00_u03b1_1908_, lean_object* v_msg_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
lean_object* v___x_1915_; 
v___x_1915_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___boxed(lean_object* v_00_u03b1_1916_, lean_object* v_msg_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(v_00_u03b1_1916_, v_msg_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
lean_dec(v___y_1921_);
lean_dec_ref(v___y_1920_);
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(lean_object* v_x_1924_, lean_object* v_x_1925_, lean_object* v_x_1926_, lean_object* v_x_1927_){
_start:
{
lean_object* v_ks_1928_; lean_object* v_vs_1929_; lean_object* v___x_1931_; uint8_t v_isShared_1932_; uint8_t v_isSharedCheck_1953_; 
v_ks_1928_ = lean_ctor_get(v_x_1924_, 0);
v_vs_1929_ = lean_ctor_get(v_x_1924_, 1);
v_isSharedCheck_1953_ = !lean_is_exclusive(v_x_1924_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1931_ = v_x_1924_;
v_isShared_1932_ = v_isSharedCheck_1953_;
goto v_resetjp_1930_;
}
else
{
lean_inc(v_vs_1929_);
lean_inc(v_ks_1928_);
lean_dec(v_x_1924_);
v___x_1931_ = lean_box(0);
v_isShared_1932_ = v_isSharedCheck_1953_;
goto v_resetjp_1930_;
}
v_resetjp_1930_:
{
lean_object* v___x_1933_; uint8_t v___x_1934_; 
v___x_1933_ = lean_array_get_size(v_ks_1928_);
v___x_1934_ = lean_nat_dec_lt(v_x_1925_, v___x_1933_);
if (v___x_1934_ == 0)
{
lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1938_; 
lean_dec(v_x_1925_);
v___x_1935_ = lean_array_push(v_ks_1928_, v_x_1926_);
v___x_1936_ = lean_array_push(v_vs_1929_, v_x_1927_);
if (v_isShared_1932_ == 0)
{
lean_ctor_set(v___x_1931_, 1, v___x_1936_);
lean_ctor_set(v___x_1931_, 0, v___x_1935_);
v___x_1938_ = v___x_1931_;
goto v_reusejp_1937_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v___x_1935_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v___x_1936_);
v___x_1938_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1937_;
}
v_reusejp_1937_:
{
return v___x_1938_;
}
}
else
{
lean_object* v_k_x27_1940_; uint8_t v___x_1941_; 
v_k_x27_1940_ = lean_array_fget_borrowed(v_ks_1928_, v_x_1925_);
v___x_1941_ = l_Lean_instBEqMVarId_beq(v_x_1926_, v_k_x27_1940_);
if (v___x_1941_ == 0)
{
lean_object* v___x_1943_; 
if (v_isShared_1932_ == 0)
{
v___x_1943_ = v___x_1931_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v_ks_1928_);
lean_ctor_set(v_reuseFailAlloc_1947_, 1, v_vs_1929_);
v___x_1943_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1944_ = lean_unsigned_to_nat(1u);
v___x_1945_ = lean_nat_add(v_x_1925_, v___x_1944_);
lean_dec(v_x_1925_);
v_x_1924_ = v___x_1943_;
v_x_1925_ = v___x_1945_;
goto _start;
}
}
else
{
lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1948_ = lean_array_fset(v_ks_1928_, v_x_1925_, v_x_1926_);
v___x_1949_ = lean_array_fset(v_vs_1929_, v_x_1925_, v_x_1927_);
lean_dec(v_x_1925_);
if (v_isShared_1932_ == 0)
{
lean_ctor_set(v___x_1931_, 1, v___x_1949_);
lean_ctor_set(v___x_1931_, 0, v___x_1948_);
v___x_1951_ = v___x_1931_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_n_1954_, lean_object* v_k_1955_, lean_object* v_v_1956_){
_start:
{
lean_object* v___x_1957_; lean_object* v___x_1958_; 
v___x_1957_ = lean_unsigned_to_nat(0u);
v___x_1958_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_n_1954_, v___x_1957_, v_k_1955_, v_v_1956_);
return v___x_1958_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1960_, size_t v_x_1961_, size_t v_x_1962_, lean_object* v_x_1963_, lean_object* v_x_1964_){
_start:
{
if (lean_ptr_tag(v_x_1960_) == 0)
{
lean_object* v_es_1965_; size_t v___x_1966_; size_t v___x_1967_; lean_object* v_j_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; 
v_es_1965_ = lean_ctor_get(v_x_1960_, 0);
v___x_1966_ = ((size_t)31ULL);
v___x_1967_ = lean_usize_land(v_x_1961_, v___x_1966_);
v_j_1968_ = lean_usize_to_nat(v___x_1967_);
v___x_1969_ = lean_array_get_size(v_es_1965_);
v___x_1970_ = lean_nat_dec_lt(v_j_1968_, v___x_1969_);
if (v___x_1970_ == 0)
{
lean_dec(v_j_1968_);
lean_dec(v_x_1964_);
lean_dec(v_x_1963_);
return v_x_1960_;
}
else
{
lean_object* v___x_1972_; uint8_t v_isShared_1973_; uint8_t v_isSharedCheck_2010_; 
lean_inc_ref(v_es_1965_);
v_isSharedCheck_2010_ = !lean_is_exclusive(v_x_1960_);
if (v_isSharedCheck_2010_ == 0)
{
lean_object* v_unused_2011_; 
v_unused_2011_ = lean_ctor_get(v_x_1960_, 0);
lean_dec(v_unused_2011_);
v___x_1972_ = v_x_1960_;
v_isShared_1973_ = v_isSharedCheck_2010_;
goto v_resetjp_1971_;
}
else
{
lean_dec(v_x_1960_);
v___x_1972_ = lean_box(0);
v_isShared_1973_ = v_isSharedCheck_2010_;
goto v_resetjp_1971_;
}
v_resetjp_1971_:
{
lean_object* v_xs_1974_; lean_object* v_v_1975_; lean_object* v___x_1976_; lean_object* v_xs_x27_1977_; lean_object* v___y_1979_; 
v_xs_1974_ = lean_ensure_exclusive_array(v_es_1965_);
v_v_1975_ = lean_array_fget_borrowed(v_xs_1974_, v_j_1968_);
v___x_1976_ = lean_box(0);
v_xs_x27_1977_ = lean_array_fset_exclusive_no_dec(v_xs_1974_, v_j_1968_, v___x_1976_);
switch(lean_obj_tag(v_v_1975_))
{
case 0:
{
lean_object* v_key_1984_; lean_object* v_val_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_1995_; 
v_key_1984_ = lean_ctor_get(v_v_1975_, 0);
v_val_1985_ = lean_ctor_get(v_v_1975_, 1);
v_isSharedCheck_1995_ = !lean_is_exclusive(v_v_1975_);
if (v_isSharedCheck_1995_ == 0)
{
v___x_1987_ = v_v_1975_;
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_val_1985_);
lean_inc(v_key_1984_);
lean_dec(v_v_1975_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_1995_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
uint8_t v___x_1989_; 
v___x_1989_ = l_Lean_instBEqMVarId_beq(v_x_1963_, v_key_1984_);
if (v___x_1989_ == 0)
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
lean_del_object(v___x_1987_);
v___x_1990_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1984_, v_val_1985_, v_x_1963_, v_x_1964_);
v___x_1991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1991_, 0, v___x_1990_);
v___y_1979_ = v___x_1991_;
goto v___jp_1978_;
}
else
{
lean_object* v___x_1993_; 
lean_dec(v_val_1985_);
lean_dec(v_key_1984_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 1, v_x_1964_);
lean_ctor_set(v___x_1987_, 0, v_x_1963_);
v___x_1993_ = v___x_1987_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_x_1963_);
lean_ctor_set(v_reuseFailAlloc_1994_, 1, v_x_1964_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
v___y_1979_ = v___x_1993_;
goto v___jp_1978_;
}
}
}
}
case 1:
{
lean_object* v_node_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2008_; 
v_node_1996_ = lean_ctor_get(v_v_1975_, 0);
v_isSharedCheck_2008_ = !lean_is_exclusive(v_v_1975_);
if (v_isSharedCheck_2008_ == 0)
{
v___x_1998_ = v_v_1975_;
v_isShared_1999_ = v_isSharedCheck_2008_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_node_1996_);
lean_dec(v_v_1975_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2008_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
size_t v___x_2000_; size_t v___x_2001_; size_t v___x_2002_; size_t v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2006_; 
v___x_2000_ = ((size_t)5ULL);
v___x_2001_ = lean_usize_shift_right(v_x_1961_, v___x_2000_);
v___x_2002_ = ((size_t)1ULL);
v___x_2003_ = lean_usize_add(v_x_1962_, v___x_2002_);
v___x_2004_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_node_1996_, v___x_2001_, v___x_2003_, v_x_1963_, v_x_1964_);
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 0, v___x_2004_);
v___x_2006_ = v___x_1998_;
goto v_reusejp_2005_;
}
else
{
lean_object* v_reuseFailAlloc_2007_; 
v_reuseFailAlloc_2007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2007_, 0, v___x_2004_);
v___x_2006_ = v_reuseFailAlloc_2007_;
goto v_reusejp_2005_;
}
v_reusejp_2005_:
{
v___y_1979_ = v___x_2006_;
goto v___jp_1978_;
}
}
}
case 2:
{
lean_object* v___x_2009_; 
v___x_2009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2009_, 0, v_x_1963_);
lean_ctor_set(v___x_2009_, 1, v_x_1964_);
v___y_1979_ = v___x_2009_;
goto v___jp_1978_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1978_:
{
lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1980_ = lean_array_fset(v_xs_x27_1977_, v_j_1968_, v___y_1979_);
lean_dec(v_j_1968_);
if (v_isShared_1973_ == 0)
{
lean_ctor_set(v___x_1972_, 0, v___x_1980_);
v___x_1982_ = v___x_1972_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1983_; 
v_reuseFailAlloc_1983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1983_, 0, v___x_1980_);
v___x_1982_ = v_reuseFailAlloc_1983_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
return v___x_1982_;
}
}
}
}
}
else
{
lean_object* v_ks_2012_; lean_object* v_vs_2013_; lean_object* v___x_2015_; uint8_t v_isShared_2016_; uint8_t v_isSharedCheck_2031_; 
v_ks_2012_ = lean_ctor_get(v_x_1960_, 0);
v_vs_2013_ = lean_ctor_get(v_x_1960_, 1);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_x_1960_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2015_ = v_x_1960_;
v_isShared_2016_ = v_isSharedCheck_2031_;
goto v_resetjp_2014_;
}
else
{
lean_inc(v_vs_2013_);
lean_inc(v_ks_2012_);
lean_dec(v_x_1960_);
v___x_2015_ = lean_box(0);
v_isShared_2016_ = v_isSharedCheck_2031_;
goto v_resetjp_2014_;
}
v_resetjp_2014_:
{
lean_object* v___x_2018_; 
if (v_isShared_2016_ == 0)
{
v___x_2018_ = v___x_2015_;
goto v_reusejp_2017_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v_ks_2012_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v_vs_2013_);
v___x_2018_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2017_;
}
v_reusejp_2017_:
{
lean_object* v_newNode_2019_; size_t v___x_2020_; uint8_t v___x_2021_; 
v_newNode_2019_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v___x_2018_, v_x_1963_, v_x_1964_);
v___x_2020_ = ((size_t)7ULL);
v___x_2021_ = lean_usize_dec_le(v___x_2020_, v_x_1962_);
if (v___x_2021_ == 0)
{
lean_object* v___x_2022_; lean_object* v___x_2023_; uint8_t v___x_2024_; 
v___x_2022_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2019_);
v___x_2023_ = lean_unsigned_to_nat(4u);
v___x_2024_ = lean_nat_dec_lt(v___x_2022_, v___x_2023_);
lean_dec(v___x_2022_);
if (v___x_2024_ == 0)
{
lean_object* v_ks_2025_; lean_object* v_vs_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; 
v_ks_2025_ = lean_ctor_get(v_newNode_2019_, 0);
lean_inc_ref(v_ks_2025_);
v_vs_2026_ = lean_ctor_get(v_newNode_2019_, 1);
lean_inc_ref(v_vs_2026_);
lean_dec_ref(v_newNode_2019_);
v___x_2027_ = lean_unsigned_to_nat(0u);
v___x_2028_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_2029_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_x_1962_, v_ks_2025_, v_vs_2026_, v___x_2027_, v___x_2028_);
lean_dec_ref(v_vs_2026_);
lean_dec_ref(v_ks_2025_);
return v___x_2029_;
}
else
{
return v_newNode_2019_;
}
}
else
{
return v_newNode_2019_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(size_t v_depth_2032_, lean_object* v_keys_2033_, lean_object* v_vals_2034_, lean_object* v_i_2035_, lean_object* v_entries_2036_){
_start:
{
lean_object* v___x_2037_; uint8_t v___x_2038_; 
v___x_2037_ = lean_array_get_size(v_keys_2033_);
v___x_2038_ = lean_nat_dec_lt(v_i_2035_, v___x_2037_);
if (v___x_2038_ == 0)
{
lean_dec(v_i_2035_);
return v_entries_2036_;
}
else
{
lean_object* v_k_2039_; lean_object* v_v_2040_; uint64_t v___x_2041_; size_t v_h_2042_; size_t v___x_2043_; lean_object* v___x_2044_; size_t v___x_2045_; size_t v___x_2046_; size_t v___x_2047_; size_t v_h_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v_k_2039_ = lean_array_fget_borrowed(v_keys_2033_, v_i_2035_);
v_v_2040_ = lean_array_fget_borrowed(v_vals_2034_, v_i_2035_);
v___x_2041_ = l_Lean_instHashableMVarId_hash(v_k_2039_);
v_h_2042_ = lean_uint64_to_usize(v___x_2041_);
v___x_2043_ = ((size_t)5ULL);
v___x_2044_ = lean_unsigned_to_nat(1u);
v___x_2045_ = ((size_t)1ULL);
v___x_2046_ = lean_usize_sub(v_depth_2032_, v___x_2045_);
v___x_2047_ = lean_usize_mul(v___x_2043_, v___x_2046_);
v_h_2048_ = lean_usize_shift_right(v_h_2042_, v___x_2047_);
v___x_2049_ = lean_nat_add(v_i_2035_, v___x_2044_);
lean_dec(v_i_2035_);
lean_inc(v_v_2040_);
lean_inc(v_k_2039_);
v___x_2050_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_entries_2036_, v_h_2048_, v_depth_2032_, v_k_2039_, v_v_2040_);
v_i_2035_ = v___x_2049_;
v_entries_2036_ = v___x_2050_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_depth_2052_, lean_object* v_keys_2053_, lean_object* v_vals_2054_, lean_object* v_i_2055_, lean_object* v_entries_2056_){
_start:
{
size_t v_depth_boxed_2057_; lean_object* v_res_2058_; 
v_depth_boxed_2057_ = lean_unbox_usize(v_depth_2052_);
lean_dec(v_depth_2052_);
v_res_2058_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_boxed_2057_, v_keys_2053_, v_vals_2054_, v_i_2055_, v_entries_2056_);
lean_dec_ref(v_vals_2054_);
lean_dec_ref(v_keys_2053_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_2059_, lean_object* v_x_2060_, lean_object* v_x_2061_, lean_object* v_x_2062_, lean_object* v_x_2063_){
_start:
{
size_t v_x_5596__boxed_2064_; size_t v_x_5597__boxed_2065_; lean_object* v_res_2066_; 
v_x_5596__boxed_2064_ = lean_unbox_usize(v_x_2060_);
lean_dec(v_x_2060_);
v_x_5597__boxed_2065_ = lean_unbox_usize(v_x_2061_);
lean_dec(v_x_2061_);
v_res_2066_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_2059_, v_x_5596__boxed_2064_, v_x_5597__boxed_2065_, v_x_2062_, v_x_2063_);
return v_res_2066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(lean_object* v_x_2067_, lean_object* v_x_2068_, lean_object* v_x_2069_){
_start:
{
uint64_t v___x_2070_; size_t v___x_2071_; size_t v___x_2072_; lean_object* v___x_2073_; 
v___x_2070_ = l_Lean_instHashableMVarId_hash(v_x_2068_);
v___x_2071_ = lean_uint64_to_usize(v___x_2070_);
v___x_2072_ = ((size_t)1ULL);
v___x_2073_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_2067_, v___x_2071_, v___x_2072_, v_x_2068_, v_x_2069_);
return v___x_2073_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object* v_mvarId_2074_, lean_object* v_val_2075_, lean_object* v___y_2076_){
_start:
{
lean_object* v___x_2078_; lean_object* v_mctx_2079_; lean_object* v_cache_2080_; lean_object* v_zetaDeltaFVarIds_2081_; lean_object* v_postponed_2082_; lean_object* v_diag_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2112_; 
v___x_2078_ = lean_st_ref_take(v___y_2076_);
v_mctx_2079_ = lean_ctor_get(v___x_2078_, 0);
v_cache_2080_ = lean_ctor_get(v___x_2078_, 1);
v_zetaDeltaFVarIds_2081_ = lean_ctor_get(v___x_2078_, 2);
v_postponed_2082_ = lean_ctor_get(v___x_2078_, 3);
v_diag_2083_ = lean_ctor_get(v___x_2078_, 4);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2085_ = v___x_2078_;
v_isShared_2086_ = v_isSharedCheck_2112_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_diag_2083_);
lean_inc(v_postponed_2082_);
lean_inc(v_zetaDeltaFVarIds_2081_);
lean_inc(v_cache_2080_);
lean_inc(v_mctx_2079_);
lean_dec(v___x_2078_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2112_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v_depth_2087_; lean_object* v_levelAssignDepth_2088_; lean_object* v_lmvarCounter_2089_; lean_object* v_mvarCounter_2090_; lean_object* v_lDecls_2091_; lean_object* v_decls_2092_; lean_object* v_userNames_2093_; lean_object* v_lAssignment_2094_; lean_object* v_eAssignment_2095_; lean_object* v_dAssignment_2096_; lean_object* v_instanceTypedMVars_2097_; lean_object* v___x_2099_; uint8_t v_isShared_2100_; uint8_t v_isSharedCheck_2111_; 
v_depth_2087_ = lean_ctor_get(v_mctx_2079_, 0);
v_levelAssignDepth_2088_ = lean_ctor_get(v_mctx_2079_, 1);
v_lmvarCounter_2089_ = lean_ctor_get(v_mctx_2079_, 2);
v_mvarCounter_2090_ = lean_ctor_get(v_mctx_2079_, 3);
v_lDecls_2091_ = lean_ctor_get(v_mctx_2079_, 4);
v_decls_2092_ = lean_ctor_get(v_mctx_2079_, 5);
v_userNames_2093_ = lean_ctor_get(v_mctx_2079_, 6);
v_lAssignment_2094_ = lean_ctor_get(v_mctx_2079_, 7);
v_eAssignment_2095_ = lean_ctor_get(v_mctx_2079_, 8);
v_dAssignment_2096_ = lean_ctor_get(v_mctx_2079_, 9);
v_instanceTypedMVars_2097_ = lean_ctor_get(v_mctx_2079_, 10);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_mctx_2079_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2099_ = v_mctx_2079_;
v_isShared_2100_ = v_isSharedCheck_2111_;
goto v_resetjp_2098_;
}
else
{
lean_inc(v_instanceTypedMVars_2097_);
lean_inc(v_dAssignment_2096_);
lean_inc(v_eAssignment_2095_);
lean_inc(v_lAssignment_2094_);
lean_inc(v_userNames_2093_);
lean_inc(v_decls_2092_);
lean_inc(v_lDecls_2091_);
lean_inc(v_mvarCounter_2090_);
lean_inc(v_lmvarCounter_2089_);
lean_inc(v_levelAssignDepth_2088_);
lean_inc(v_depth_2087_);
lean_dec(v_mctx_2079_);
v___x_2099_ = lean_box(0);
v_isShared_2100_ = v_isSharedCheck_2111_;
goto v_resetjp_2098_;
}
v_resetjp_2098_:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2104_; 
v___x_2101_ = lean_box(0);
v___x_2102_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_eAssignment_2095_, v_mvarId_2074_, v_val_2075_);
if (v_isShared_2100_ == 0)
{
lean_ctor_set(v___x_2099_, 8, v___x_2102_);
v___x_2104_ = v___x_2099_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_depth_2087_);
lean_ctor_set(v_reuseFailAlloc_2110_, 1, v_levelAssignDepth_2088_);
lean_ctor_set(v_reuseFailAlloc_2110_, 2, v_lmvarCounter_2089_);
lean_ctor_set(v_reuseFailAlloc_2110_, 3, v_mvarCounter_2090_);
lean_ctor_set(v_reuseFailAlloc_2110_, 4, v_lDecls_2091_);
lean_ctor_set(v_reuseFailAlloc_2110_, 5, v_decls_2092_);
lean_ctor_set(v_reuseFailAlloc_2110_, 6, v_userNames_2093_);
lean_ctor_set(v_reuseFailAlloc_2110_, 7, v_lAssignment_2094_);
lean_ctor_set(v_reuseFailAlloc_2110_, 8, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2110_, 9, v_dAssignment_2096_);
lean_ctor_set(v_reuseFailAlloc_2110_, 10, v_instanceTypedMVars_2097_);
v___x_2104_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2106_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 0, v___x_2104_);
v___x_2106_ = v___x_2085_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v___x_2104_);
lean_ctor_set(v_reuseFailAlloc_2109_, 1, v_cache_2080_);
lean_ctor_set(v_reuseFailAlloc_2109_, 2, v_zetaDeltaFVarIds_2081_);
lean_ctor_set(v_reuseFailAlloc_2109_, 3, v_postponed_2082_);
lean_ctor_set(v_reuseFailAlloc_2109_, 4, v_diag_2083_);
v___x_2106_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2107_ = lean_st_ref_put(v___y_2076_, v___x_2106_);
v___x_2108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2101_);
return v___x_2108_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object* v_mvarId_2113_, lean_object* v_val_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
lean_object* v_res_2117_; 
v_res_2117_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2113_, v_val_2114_, v___y_2115_);
lean_dec(v___y_2115_);
return v_res_2117_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object* v_ref_2118_, lean_object* v_msg_2119_, lean_object* v___y_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_){
_start:
{
lean_object* v_toCold_2125_; lean_object* v_currRecDepth_2126_; lean_object* v_ref_2127_; uint16_t v_optionFlags_2128_; uint8_t v_suppressElabErrors_2129_; uint8_t v_checkDeprecated_2130_; uint8_t v_isRecordingDeps_2131_; lean_object* v_ref_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; 
v_toCold_2125_ = lean_ctor_get(v___y_2122_, 0);
v_currRecDepth_2126_ = lean_ctor_get(v___y_2122_, 1);
v_ref_2127_ = lean_ctor_get(v___y_2122_, 2);
v_optionFlags_2128_ = lean_ctor_get_uint16(v___y_2122_, sizeof(void*)*3);
v_suppressElabErrors_2129_ = lean_ctor_get_uint8(v___y_2122_, sizeof(void*)*3 + 2);
v_checkDeprecated_2130_ = lean_ctor_get_uint8(v___y_2122_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2131_ = lean_ctor_get_uint8(v___y_2122_, sizeof(void*)*3 + 4);
v_ref_2132_ = l_Lean_replaceRef(v_ref_2118_, v_ref_2127_);
lean_inc(v_currRecDepth_2126_);
lean_inc_ref(v_toCold_2125_);
v___x_2133_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2133_, 0, v_toCold_2125_);
lean_ctor_set(v___x_2133_, 1, v_currRecDepth_2126_);
lean_ctor_set(v___x_2133_, 2, v_ref_2132_);
lean_ctor_set_uint16(v___x_2133_, sizeof(void*)*3, v_optionFlags_2128_);
lean_ctor_set_uint8(v___x_2133_, sizeof(void*)*3 + 2, v_suppressElabErrors_2129_);
lean_ctor_set_uint8(v___x_2133_, sizeof(void*)*3 + 3, v_checkDeprecated_2130_);
lean_ctor_set_uint8(v___x_2133_, sizeof(void*)*3 + 4, v_isRecordingDeps_2131_);
v___x_2134_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_2119_, v___y_2120_, v___y_2121_, v___x_2133_, v___y_2123_);
lean_dec_ref_known(v___x_2133_, 3);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_ref_2135_, lean_object* v_msg_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v_res_2142_; 
v_res_2142_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_2135_, v_msg_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
lean_dec(v_ref_2135_);
return v_res_2142_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2143_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_2144_; lean_object* v___x_2145_; 
v___x_2144_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__0);
v___x_2145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2144_);
return v___x_2145_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v___x_2146_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1);
v___x_2147_ = lean_unsigned_to_nat(0u);
v___x_2148_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2148_, 0, v___x_2147_);
lean_ctor_set(v___x_2148_, 1, v___x_2147_);
lean_ctor_set(v___x_2148_, 2, v___x_2147_);
lean_ctor_set(v___x_2148_, 3, v___x_2147_);
lean_ctor_set(v___x_2148_, 4, v___x_2146_);
lean_ctor_set(v___x_2148_, 5, v___x_2146_);
lean_ctor_set(v___x_2148_, 6, v___x_2146_);
lean_ctor_set(v___x_2148_, 7, v___x_2146_);
lean_ctor_set(v___x_2148_, 8, v___x_2146_);
lean_ctor_set(v___x_2148_, 9, v___x_2146_);
lean_ctor_set(v___x_2148_, 10, v___x_2146_);
return v___x_2148_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; 
v___x_2149_ = lean_unsigned_to_nat(32u);
v___x_2150_ = lean_mk_empty_array_with_capacity(v___x_2149_);
v___x_2151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2150_);
return v___x_2151_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4(void){
_start:
{
size_t v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2152_ = ((size_t)5ULL);
v___x_2153_ = lean_unsigned_to_nat(0u);
v___x_2154_ = lean_unsigned_to_nat(32u);
v___x_2155_ = lean_mk_empty_array_with_capacity(v___x_2154_);
v___x_2156_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__3);
v___x_2157_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v___x_2155_);
lean_ctor_set(v___x_2157_, 2, v___x_2153_);
lean_ctor_set(v___x_2157_, 3, v___x_2153_);
lean_ctor_set_usize(v___x_2157_, 4, v___x_2152_);
return v___x_2157_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; 
v___x_2158_ = lean_box(1);
v___x_2159_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__4);
v___x_2160_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__1);
v___x_2161_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2160_);
lean_ctor_set(v___x_2161_, 1, v___x_2159_);
lean_ctor_set(v___x_2161_, 2, v___x_2158_);
return v___x_2161_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7(void){
_start:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2163_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__6));
v___x_2164_ = l_Lean_stringToMessageData(v___x_2163_);
return v___x_2164_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2166_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__8));
v___x_2167_ = l_Lean_stringToMessageData(v___x_2166_);
return v___x_2167_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11(void){
_start:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2169_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__10));
v___x_2170_ = l_Lean_stringToMessageData(v___x_2169_);
return v___x_2170_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13(void){
_start:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; 
v___x_2172_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__12));
v___x_2173_ = l_Lean_stringToMessageData(v___x_2172_);
return v___x_2173_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15(void){
_start:
{
lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2175_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__14));
v___x_2176_ = l_Lean_stringToMessageData(v___x_2175_);
return v___x_2176_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17(void){
_start:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
v___x_2178_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__16));
v___x_2179_ = l_Lean_stringToMessageData(v___x_2178_);
return v___x_2179_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2181_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__18));
v___x_2182_ = l_Lean_stringToMessageData(v___x_2181_);
return v___x_2182_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21(void){
_start:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; 
v___x_2184_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__20));
v___x_2185_ = l_Lean_stringToMessageData(v___x_2184_);
return v___x_2185_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23(void){
_start:
{
lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2187_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__22));
v___x_2188_ = l_Lean_stringToMessageData(v___x_2187_);
return v___x_2188_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25(void){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2190_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__24));
v___x_2191_ = l_Lean_stringToMessageData(v___x_2190_);
return v___x_2191_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27(void){
_start:
{
lean_object* v___x_2193_; lean_object* v___x_2194_; 
v___x_2193_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__26));
v___x_2194_ = l_Lean_stringToMessageData(v___x_2193_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(lean_object* v_msg_2195_, lean_object* v_declHint_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_env_2201_; uint8_t v___x_2202_; 
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_st_ref_get(v___y_2197_);
v_env_2201_ = lean_ctor_get(v___x_2200_, 0);
lean_inc_ref(v_env_2201_);
lean_dec(v___x_2200_);
v___x_2202_ = l_Lean_Name_isAnonymous(v_declHint_2196_);
if (v___x_2202_ == 0)
{
uint8_t v_isExporting_2203_; 
v_isExporting_2203_ = lean_ctor_get_uint8(v_env_2201_, sizeof(void*)*13);
if (v_isExporting_2203_ == 0)
{
lean_object* v___x_2204_; 
lean_dec_ref(v_env_2201_);
lean_dec(v_declHint_2196_);
v___x_2204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2204_, 0, v_msg_2195_);
return v___x_2204_;
}
else
{
lean_object* v___x_2205_; uint8_t v___x_2206_; 
lean_inc_ref(v_env_2201_);
v___x_2205_ = l_Lean_Environment_setExporting(v_env_2201_, v___x_2202_);
v___x_2206_ = l_Lean_Environment_contains(v___x_2205_, v_declHint_2196_, v_isExporting_2203_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2207_; 
lean_dec_ref(v___x_2205_);
lean_dec_ref(v_env_2201_);
lean_dec(v_declHint_2196_);
v___x_2207_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2207_, 0, v_msg_2195_);
return v___x_2207_;
}
else
{
lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v_c_2213_; lean_object* v___x_2214_; 
v___x_2208_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__2);
v___x_2209_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__5);
v___x_2210_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2205_);
v___x_2211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2205_);
lean_ctor_set(v___x_2211_, 1, v___x_2208_);
lean_ctor_set(v___x_2211_, 2, v___x_2209_);
lean_ctor_set(v___x_2211_, 3, v___x_2210_);
lean_inc(v_declHint_2196_);
v___x_2212_ = l_Lean_MessageData_ofConstName(v_declHint_2196_, v___x_2202_);
v_c_2213_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2213_, 0, v___x_2211_);
lean_ctor_set(v_c_2213_, 1, v___x_2212_);
v___x_2214_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2205_, v_declHint_2196_);
lean_dec_ref(v___x_2205_);
if (!lean_is_scalar(v___x_2214_))
{
lean_object* v_val_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2275_; 
v_val_2222_ = lean_ctor_get(v___x_2214_, 0);
v_isSharedCheck_2275_ = !lean_is_exclusive(v___x_2214_);
if (v_isSharedCheck_2275_ == 0)
{
v___x_2224_ = v___x_2214_;
v_isShared_2225_ = v_isSharedCheck_2275_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_val_2222_);
lean_dec(v___x_2214_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2275_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2226_; lean_object* v_modules_2227_; lean_object* v_moduleNames_2228_; lean_object* v_mod_2229_; uint8_t v___x_2244_; 
v___x_2226_ = l_Lean_Environment_header(v_env_2201_);
lean_dec_ref(v_env_2201_);
v_modules_2227_ = lean_ctor_get(v___x_2226_, 3);
lean_inc_ref(v_modules_2227_);
v_moduleNames_2228_ = lean_ctor_get(v___x_2226_, 4);
lean_inc_ref(v_moduleNames_2228_);
lean_dec_ref(v___x_2226_);
v_mod_2229_ = lean_array_get(v___x_2199_, v_moduleNames_2228_, v_val_2222_);
lean_dec_ref(v_moduleNames_2228_);
v___x_2244_ = l_Lean_isPrivateName(v_declHint_2196_);
lean_dec(v_declHint_2196_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2245_; uint8_t v___x_2246_; 
v___x_2245_ = lean_array_get_size(v_modules_2227_);
v___x_2246_ = lean_nat_dec_lt(v_val_2222_, v___x_2245_);
if (v___x_2246_ == 0)
{
lean_dec_ref(v_modules_2227_);
lean_dec(v_val_2222_);
goto v___jp_2230_;
}
else
{
lean_object* v___x_2247_; lean_object* v_toImport_2248_; uint8_t v_isExported_2249_; 
v___x_2247_ = lean_array_fget(v_modules_2227_, v_val_2222_);
lean_dec(v_val_2222_);
lean_dec_ref(v_modules_2227_);
v_toImport_2248_ = lean_ctor_get(v___x_2247_, 0);
lean_inc_ref(v_toImport_2248_);
lean_dec(v___x_2247_);
v_isExported_2249_ = lean_ctor_get_uint8(v_toImport_2248_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2248_);
if (v_isExported_2249_ == 0)
{
goto v___jp_2230_;
}
else
{
lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
lean_del_object(v___x_2224_);
v___x_2250_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__17);
v___x_2251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
lean_ctor_set(v___x_2251_, 1, v_c_2213_);
v___x_2252_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__19);
v___x_2253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2253_, 0, v___x_2251_);
lean_ctor_set(v___x_2253_, 1, v___x_2252_);
v___x_2254_ = l_Lean_MessageData_ofName(v_mod_2229_);
lean_inc_ref(v___x_2254_);
v___x_2255_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2253_);
lean_ctor_set(v___x_2255_, 1, v___x_2254_);
v___x_2256_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__21);
v___x_2257_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2257_, 0, v___x_2255_);
lean_ctor_set(v___x_2257_, 1, v___x_2256_);
v___x_2258_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2258_, 0, v___x_2257_);
lean_ctor_set(v___x_2258_, 1, v___x_2254_);
v___x_2259_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__23);
v___x_2260_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2258_);
lean_ctor_set(v___x_2260_, 1, v___x_2259_);
v___x_2261_ = l_Lean_MessageData_note(v___x_2260_);
v___x_2262_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2262_, 0, v_msg_2195_);
lean_ctor_set(v___x_2262_, 1, v___x_2261_);
v___x_2263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2263_, 0, v___x_2262_);
return v___x_2263_;
}
}
}
else
{
lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
lean_dec_ref(v_modules_2227_);
lean_del_object(v___x_2224_);
lean_dec(v_val_2222_);
v___x_2264_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7);
v___x_2265_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2264_);
lean_ctor_set(v___x_2265_, 1, v_c_2213_);
v___x_2266_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__25);
v___x_2267_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2267_, 0, v___x_2265_);
lean_ctor_set(v___x_2267_, 1, v___x_2266_);
v___x_2268_ = l_Lean_MessageData_ofName(v_mod_2229_);
v___x_2269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2269_, 0, v___x_2267_);
lean_ctor_set(v___x_2269_, 1, v___x_2268_);
v___x_2270_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__27);
v___x_2271_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2271_, 0, v___x_2269_);
lean_ctor_set(v___x_2271_, 1, v___x_2270_);
v___x_2272_ = l_Lean_MessageData_note(v___x_2271_);
v___x_2273_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2273_, 0, v_msg_2195_);
lean_ctor_set(v___x_2273_, 1, v___x_2272_);
v___x_2274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
return v___x_2274_;
}
v___jp_2230_:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2242_; 
v___x_2231_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__11);
v___x_2232_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2232_, 0, v___x_2231_);
lean_ctor_set(v___x_2232_, 1, v_c_2213_);
v___x_2233_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__13);
v___x_2234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2234_, 0, v___x_2232_);
lean_ctor_set(v___x_2234_, 1, v___x_2233_);
v___x_2235_ = l_Lean_MessageData_ofName(v_mod_2229_);
v___x_2236_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2234_);
lean_ctor_set(v___x_2236_, 1, v___x_2235_);
v___x_2237_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__15);
v___x_2238_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2238_, 0, v___x_2236_);
lean_ctor_set(v___x_2238_, 1, v___x_2237_);
v___x_2239_ = l_Lean_MessageData_note(v___x_2238_);
v___x_2240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2240_, 0, v_msg_2195_);
lean_ctor_set(v___x_2240_, 1, v___x_2239_);
if (v_isShared_2225_ == 0)
{
lean_ctor_set_tag(v___x_2224_, 0);
lean_ctor_set(v___x_2224_, 0, v___x_2240_);
v___x_2242_ = v___x_2224_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2243_; 
v_reuseFailAlloc_2243_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2243_, 0, v___x_2240_);
v___x_2242_ = v_reuseFailAlloc_2243_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
return v___x_2242_;
}
}
}
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
lean_dec_ref(v_env_2201_);
lean_dec(v_declHint_2196_);
v___x_2215_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__7);
v___x_2216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2215_);
lean_ctor_set(v___x_2216_, 1, v_c_2213_);
v___x_2217_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___closed__9);
v___x_2218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2216_);
lean_ctor_set(v___x_2218_, 1, v___x_2217_);
v___x_2219_ = l_Lean_MessageData_note(v___x_2218_);
v___x_2220_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2220_, 0, v_msg_2195_);
lean_ctor_set(v___x_2220_, 1, v___x_2219_);
v___x_2221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2221_, 0, v___x_2220_);
return v___x_2221_;
}
}
}
}
else
{
lean_object* v___x_2276_; 
lean_dec_ref(v_env_2201_);
lean_dec(v_declHint_2196_);
v___x_2276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2276_, 0, v_msg_2195_);
return v___x_2276_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg___boxed(lean_object* v_msg_2277_, lean_object* v_declHint_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v_res_2281_; 
v_res_2281_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_2277_, v_declHint_2278_, v___y_2279_);
lean_dec(v___y_2279_);
return v_res_2281_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(lean_object* v_msg_2282_, lean_object* v_declHint_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_){
_start:
{
lean_object* v___x_2289_; lean_object* v_a_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2299_; 
v___x_2289_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_2282_, v_declHint_2283_, v___y_2287_);
v_a_2290_ = lean_ctor_get(v___x_2289_, 0);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___x_2289_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2292_ = v___x_2289_;
v_isShared_2293_ = v_isSharedCheck_2299_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_a_2290_);
lean_dec(v___x_2289_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2299_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2297_; 
v___x_2294_ = l_Lean_unknownIdentifierMessageTag;
v___x_2295_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2295_, 0, v___x_2294_);
lean_ctor_set(v___x_2295_, 1, v_a_2290_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 0, v___x_2295_);
v___x_2297_ = v___x_2292_;
goto v_reusejp_2296_;
}
else
{
lean_object* v_reuseFailAlloc_2298_; 
v_reuseFailAlloc_2298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2298_, 0, v___x_2295_);
v___x_2297_ = v_reuseFailAlloc_2298_;
goto v_reusejp_2296_;
}
v_reusejp_2296_:
{
return v___x_2297_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10___boxed(lean_object* v_msg_2300_, lean_object* v_declHint_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
v_res_2307_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(v_msg_2300_, v_declHint_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
lean_dec(v___y_2303_);
lean_dec_ref(v___y_2302_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_ref_2308_, lean_object* v_msg_2309_, lean_object* v_declHint_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_){
_start:
{
lean_object* v___x_2316_; lean_object* v_a_2317_; lean_object* v___x_2318_; 
v___x_2316_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10(v_msg_2309_, v_declHint_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_);
v_a_2317_ = lean_ctor_get(v___x_2316_, 0);
lean_inc(v_a_2317_);
lean_dec_ref(v___x_2316_);
v___x_2318_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_2308_, v_a_2317_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_);
return v___x_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_ref_2319_, lean_object* v_msg_2320_, lean_object* v_declHint_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v_res_2327_; 
v_res_2327_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_2319_, v_msg_2320_, v_declHint_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_);
lean_dec(v___y_2325_);
lean_dec_ref(v___y_2324_);
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v_ref_2319_);
return v_res_2327_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_2329_; lean_object* v___x_2330_; 
v___x_2329_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__0));
v___x_2330_ = l_Lean_stringToMessageData(v___x_2329_);
return v___x_2330_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_2332_; lean_object* v___x_2333_; 
v___x_2332_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__2));
v___x_2333_ = l_Lean_stringToMessageData(v___x_2332_);
return v___x_2333_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_ref_2334_, lean_object* v_constName_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_){
_start:
{
lean_object* v___x_2341_; uint8_t v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2341_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__1);
v___x_2342_ = 0;
lean_inc(v_constName_2335_);
v___x_2343_ = l_Lean_MessageData_ofConstName(v_constName_2335_, v___x_2342_);
v___x_2344_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2344_, 0, v___x_2341_);
lean_ctor_set(v___x_2344_, 1, v___x_2343_);
v___x_2345_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3);
v___x_2346_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2346_, 0, v___x_2344_);
lean_ctor_set(v___x_2346_, 1, v___x_2345_);
v___x_2347_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_2334_, v___x_2346_, v_constName_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_);
return v___x_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_ref_2348_, lean_object* v_constName_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_res_2355_; 
v_res_2355_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_2348_, v_constName_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_);
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
lean_dec(v___y_2351_);
lean_dec_ref(v___y_2350_);
lean_dec(v_ref_2348_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(lean_object* v_constName_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v_ref_2362_; lean_object* v___x_2363_; 
v_ref_2362_ = lean_ctor_get(v___y_2359_, 2);
v___x_2363_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_2362_, v_constName_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_);
return v___x_2363_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_constName_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
lean_object* v_res_2370_; 
v_res_2370_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_);
lean_dec(v___y_2368_);
lean_dec_ref(v___y_2367_);
lean_dec(v___y_2366_);
lean_dec_ref(v___y_2365_);
return v_res_2370_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(lean_object* v_constName_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_){
_start:
{
lean_object* v___x_2377_; lean_object* v_env_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; 
v___x_2377_ = lean_st_ref_get(v___y_2375_);
v_env_2378_ = lean_ctor_get(v___x_2377_, 0);
lean_inc_ref(v_env_2378_);
lean_dec(v___x_2377_);
v___x_2379_ = 0;
v___x_2380_ = l_Lean_Environment_find_x3f(v_env_2378_, v_constName_2371_, v___x_2379_);
lean_dec_ref(v_env_2378_);
if (!lean_is_scalar(v___x_2380_))
{
lean_object* v_val_2382_; lean_object* v___x_2384_; uint8_t v_isShared_2385_; uint8_t v_isSharedCheck_2389_; 
lean_dec(v_constName_2371_);
v_val_2382_ = lean_ctor_get(v___x_2380_, 0);
v_isSharedCheck_2389_ = !lean_is_exclusive(v___x_2380_);
if (v_isSharedCheck_2389_ == 0)
{
v___x_2384_ = v___x_2380_;
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
else
{
lean_inc(v_val_2382_);
lean_dec(v___x_2380_);
v___x_2384_ = lean_box(0);
v_isShared_2385_ = v_isSharedCheck_2389_;
goto v_resetjp_2383_;
}
v_resetjp_2383_:
{
lean_object* v___x_2387_; 
if (v_isShared_2385_ == 0)
{
lean_ctor_set_tag(v___x_2384_, 0);
v___x_2387_ = v___x_2384_;
goto v_reusejp_2386_;
}
else
{
lean_object* v_reuseFailAlloc_2388_; 
v_reuseFailAlloc_2388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2388_, 0, v_val_2382_);
v___x_2387_ = v_reuseFailAlloc_2388_;
goto v_reusejp_2386_;
}
v_reusejp_2386_:
{
return v___x_2387_;
}
}
}
else
{
lean_object* v___x_2381_; 
v___x_2381_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_);
return v___x_2381_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2___boxed(lean_object* v_constName_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_){
_start:
{
lean_object* v_res_2396_; 
v_res_2396_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(v_constName_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_);
lean_dec(v___y_2394_);
lean_dec_ref(v___y_2393_);
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
return v_res_2396_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(lean_object* v_declName_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_){
_start:
{
lean_object* v___x_2403_; 
v___x_2403_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2(v_declName_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
if (lean_ptr_tag(v___x_2403_) == 0)
{
lean_object* v_a_2404_; lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2419_; 
v_a_2404_ = lean_ctor_get(v___x_2403_, 0);
v_isSharedCheck_2419_ = !lean_is_exclusive(v___x_2403_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2406_ = v___x_2403_;
v_isShared_2407_ = v_isSharedCheck_2419_;
goto v_resetjp_2405_;
}
else
{
lean_inc(v_a_2404_);
lean_dec(v___x_2403_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2419_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
if (lean_obj_tag(v_a_2404_) == 5)
{
lean_object* v_val_2408_; uint8_t v_hasLargeElim_2409_; lean_object* v___x_2410_; lean_object* v___x_2412_; 
v_val_2408_ = lean_ctor_get(v_a_2404_, 0);
lean_inc_ref(v_val_2408_);
lean_dec_ref_known(v_a_2404_, 1);
v_hasLargeElim_2409_ = lean_ctor_get_uint8(v_val_2408_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_2408_);
v___x_2410_ = lean_box(v_hasLargeElim_2409_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 0, v___x_2410_);
v___x_2412_ = v___x_2406_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2410_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
return v___x_2412_;
}
}
else
{
uint8_t v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2417_; 
lean_dec(v_a_2404_);
v___x_2414_ = 0;
v___x_2415_ = lean_box(v___x_2414_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set(v___x_2406_, 0, v___x_2415_);
v___x_2417_ = v___x_2406_;
goto v_reusejp_2416_;
}
else
{
lean_object* v_reuseFailAlloc_2418_; 
v_reuseFailAlloc_2418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2418_, 0, v___x_2415_);
v___x_2417_ = v_reuseFailAlloc_2418_;
goto v_reusejp_2416_;
}
v_reusejp_2416_:
{
return v___x_2417_;
}
}
}
}
else
{
lean_object* v_a_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2427_; 
v_a_2420_ = lean_ctor_get(v___x_2403_, 0);
v_isSharedCheck_2427_ = !lean_is_exclusive(v___x_2403_);
if (v_isSharedCheck_2427_ == 0)
{
v___x_2422_ = v___x_2403_;
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_a_2420_);
lean_dec(v___x_2403_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2427_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
lean_object* v___x_2425_; 
if (v_isShared_2423_ == 0)
{
v___x_2425_ = v___x_2422_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v_a_2420_);
v___x_2425_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
return v___x_2425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1___boxed(lean_object* v_declName_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_){
_start:
{
lean_object* v_res_2434_; 
v_res_2434_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(v_declName_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
lean_dec(v___y_2432_);
lean_dec_ref(v___y_2431_);
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
return v_res_2434_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1(void){
_start:
{
lean_object* v___x_2436_; lean_object* v___x_2437_; 
v___x_2436_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0));
v___x_2437_ = l_Lean_stringToMessageData(v___x_2436_);
return v___x_2437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object* v_mvarId_2438_, lean_object* v_eqFVarId_2439_, lean_object* v_subst_2440_, lean_object* v_caseName_x3f_2441_, uint8_t v_invertBijections_2442_, lean_object* v_eqDecl_2443_, lean_object* v_00_u03b1_2444_, lean_object* v_injectionOffset_x3f_2445_, lean_object* v_a_2446_, lean_object* v_b_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_){
_start:
{
lean_object* v___y_2454_; lean_object* v___y_2455_; uint8_t v___y_2499_; uint8_t v_a_2540_; lean_object* v___x_2543_; 
lean_inc_ref(v_b_2447_);
lean_inc_ref(v_a_2446_);
v___x_2543_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(v_a_2446_, v_b_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2543_) == 0)
{
lean_object* v_a_2544_; 
v_a_2544_ = lean_ctor_get(v___x_2543_, 0);
lean_inc(v_a_2544_);
lean_dec_ref_known(v___x_2543_, 1);
if (lean_obj_tag(v_a_2544_) == 1)
{
lean_object* v_val_2545_; lean_object* v___x_2546_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_injectionOffset_x3f_2445_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
v_val_2545_ = lean_ctor_get(v_a_2544_, 0);
lean_inc(v_val_2545_);
lean_dec_ref_known(v_a_2544_, 1);
lean_inc(v_mvarId_2438_);
v___x_2546_ = l_Lean_MVarId_getType(v_mvarId_2438_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2546_) == 0)
{
lean_object* v_a_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
v_a_2547_ = lean_ctor_get(v___x_2546_, 0);
lean_inc(v_a_2547_);
lean_dec_ref_known(v___x_2546_, 1);
v___x_2548_ = l_Lean_mkFVar(v_eqFVarId_2439_);
v___x_2549_ = l_Lean_Meta_mkAbsurd(v_a_2547_, v___x_2548_, v_val_2545_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2549_) == 0)
{
lean_object* v_a_2550_; lean_object* v___x_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2559_; 
v_a_2550_ = lean_ctor_get(v___x_2549_, 0);
lean_inc(v_a_2550_);
lean_dec_ref_known(v___x_2549_, 1);
v___x_2551_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2438_, v_a_2550_, v_a_2449_);
v_isSharedCheck_2559_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2559_ == 0)
{
lean_object* v_unused_2560_; 
v_unused_2560_ = lean_ctor_get(v___x_2551_, 0);
lean_dec(v_unused_2560_);
v___x_2553_ = v___x_2551_;
v_isShared_2554_ = v_isSharedCheck_2559_;
goto v_resetjp_2552_;
}
else
{
lean_dec(v___x_2551_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2559_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; lean_object* v___x_2557_; 
v___x_2555_ = lean_box(0);
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 0, v___x_2555_);
v___x_2557_ = v___x_2553_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v___x_2555_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
return v___x_2557_;
}
}
}
else
{
lean_object* v_a_2561_; lean_object* v___x_2563_; uint8_t v_isShared_2564_; uint8_t v_isSharedCheck_2568_; 
lean_dec(v_mvarId_2438_);
v_a_2561_ = lean_ctor_get(v___x_2549_, 0);
v_isSharedCheck_2568_ = !lean_is_exclusive(v___x_2549_);
if (v_isSharedCheck_2568_ == 0)
{
v___x_2563_ = v___x_2549_;
v_isShared_2564_ = v_isSharedCheck_2568_;
goto v_resetjp_2562_;
}
else
{
lean_inc(v_a_2561_);
lean_dec(v___x_2549_);
v___x_2563_ = lean_box(0);
v_isShared_2564_ = v_isSharedCheck_2568_;
goto v_resetjp_2562_;
}
v_resetjp_2562_:
{
lean_object* v___x_2566_; 
if (v_isShared_2564_ == 0)
{
v___x_2566_ = v___x_2563_;
goto v_reusejp_2565_;
}
else
{
lean_object* v_reuseFailAlloc_2567_; 
v_reuseFailAlloc_2567_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2567_, 0, v_a_2561_);
v___x_2566_ = v_reuseFailAlloc_2567_;
goto v_reusejp_2565_;
}
v_reusejp_2565_:
{
return v___x_2566_;
}
}
}
}
else
{
lean_object* v_a_2569_; lean_object* v___x_2571_; uint8_t v_isShared_2572_; uint8_t v_isSharedCheck_2576_; 
lean_dec(v_val_2545_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2569_ = lean_ctor_get(v___x_2546_, 0);
v_isSharedCheck_2576_ = !lean_is_exclusive(v___x_2546_);
if (v_isSharedCheck_2576_ == 0)
{
v___x_2571_ = v___x_2546_;
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
else
{
lean_inc(v_a_2569_);
lean_dec(v___x_2546_);
v___x_2571_ = lean_box(0);
v_isShared_2572_ = v_isSharedCheck_2576_;
goto v_resetjp_2570_;
}
v_resetjp_2570_:
{
lean_object* v___x_2574_; 
if (v_isShared_2572_ == 0)
{
v___x_2574_ = v___x_2571_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v_a_2569_);
v___x_2574_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
return v___x_2574_;
}
}
}
}
else
{
lean_object* v___x_2577_; 
lean_dec(v_a_2544_);
lean_inc(v_a_2451_);
lean_inc_ref(v_a_2450_);
lean_inc(v_a_2449_);
lean_inc_ref(v_a_2448_);
lean_inc_ref(v_b_2447_);
lean_inc_ref(v_a_2446_);
v___x_2577_ = lean_apply_7(v_injectionOffset_x3f_2445_, v_a_2446_, v_b_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, lean_box(0));
if (lean_ptr_tag(v___x_2577_) == 0)
{
lean_object* v_a_2578_; lean_object* v___x_2580_; uint8_t v_isShared_2581_; uint8_t v_isSharedCheck_2654_; 
v_a_2578_ = lean_ctor_get(v___x_2577_, 0);
v_isSharedCheck_2654_ = !lean_is_exclusive(v___x_2577_);
if (v_isSharedCheck_2654_ == 0)
{
v___x_2580_ = v___x_2577_;
v_isShared_2581_ = v_isSharedCheck_2654_;
goto v_resetjp_2579_;
}
else
{
lean_inc(v_a_2578_);
lean_dec(v___x_2577_);
v___x_2580_ = lean_box(0);
v_isShared_2581_ = v_isSharedCheck_2654_;
goto v_resetjp_2579_;
}
v_resetjp_2579_:
{
if (lean_obj_tag(v_a_2578_) == 1)
{
lean_object* v_val_2582_; lean_object* v___x_2584_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_val_2582_ = lean_ctor_get(v_a_2578_, 0);
lean_inc(v_val_2582_);
lean_dec_ref_known(v_a_2578_, 1);
if (v_isShared_2581_ == 0)
{
lean_ctor_set(v___x_2580_, 0, v_val_2582_);
v___x_2584_ = v___x_2580_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_val_2582_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
else
{
lean_object* v___x_2586_; 
lean_del_object(v___x_2580_);
lean_dec(v_a_2578_);
lean_inc_ref(v_a_2446_);
v___x_2586_ = l_Lean_Meta_isConstructorApp_x3f(v_a_2446_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2586_) == 0)
{
lean_object* v_a_2587_; 
v_a_2587_ = lean_ctor_get(v___x_2586_, 0);
lean_inc(v_a_2587_);
lean_dec_ref_known(v___x_2586_, 1);
if (lean_obj_tag(v_a_2587_) == 1)
{
lean_object* v_val_2588_; lean_object* v___x_2590_; uint8_t v_isShared_2591_; uint8_t v_isSharedCheck_2644_; 
v_val_2588_ = lean_ctor_get(v_a_2587_, 0);
v_isSharedCheck_2644_ = !lean_is_exclusive(v_a_2587_);
if (v_isSharedCheck_2644_ == 0)
{
v___x_2590_ = v_a_2587_;
v_isShared_2591_ = v_isSharedCheck_2644_;
goto v_resetjp_2589_;
}
else
{
lean_inc(v_val_2588_);
lean_dec(v_a_2587_);
v___x_2590_ = lean_box(0);
v_isShared_2591_ = v_isSharedCheck_2644_;
goto v_resetjp_2589_;
}
v_resetjp_2589_:
{
lean_object* v_induct_2592_; lean_object* v___x_2593_; 
v_induct_2592_ = lean_ctor_get(v_val_2588_, 1);
lean_inc(v_induct_2592_);
lean_dec(v_val_2588_);
v___x_2593_ = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1(v_induct_2592_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2593_) == 0)
{
lean_object* v_a_2594_; uint8_t v___x_2595_; 
v_a_2594_ = lean_ctor_get(v___x_2593_, 0);
lean_inc(v_a_2594_);
lean_dec_ref_known(v___x_2593_, 1);
v___x_2595_ = lean_unbox(v_a_2594_);
if (v___x_2595_ == 0)
{
uint8_t v___x_2596_; 
lean_del_object(v___x_2590_);
v___x_2596_ = lean_unbox(v_a_2594_);
lean_dec(v_a_2594_);
v_a_2540_ = v___x_2596_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2597_; 
lean_dec(v_a_2594_);
lean_inc_ref(v_b_2447_);
v___x_2597_ = l_Lean_Meta_isConstructorApp(v_b_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2597_) == 0)
{
lean_object* v_a_2598_; uint8_t v___x_2599_; 
v_a_2598_ = lean_ctor_get(v___x_2597_, 0);
lean_inc(v_a_2598_);
lean_dec_ref_known(v___x_2597_, 1);
v___x_2599_ = lean_unbox(v_a_2598_);
if (v___x_2599_ == 0)
{
uint8_t v___x_2600_; 
lean_del_object(v___x_2590_);
v___x_2600_ = lean_unbox(v_a_2598_);
lean_dec(v_a_2598_);
v_a_2540_ = v___x_2600_;
goto v___jp_2539_;
}
else
{
lean_object* v___x_2601_; 
lean_dec(v_a_2598_);
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
v___x_2601_ = l_Lean_Meta_injectionCore(v_mvarId_2438_, v_eqFVarId_2439_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2601_) == 0)
{
lean_object* v_a_2602_; lean_object* v___x_2604_; uint8_t v_isShared_2605_; uint8_t v_isSharedCheck_2619_; 
v_a_2602_ = lean_ctor_get(v___x_2601_, 0);
v_isSharedCheck_2619_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2604_ = v___x_2601_;
v_isShared_2605_ = v_isSharedCheck_2619_;
goto v_resetjp_2603_;
}
else
{
lean_inc(v_a_2602_);
lean_dec(v___x_2601_);
v___x_2604_ = lean_box(0);
v_isShared_2605_ = v_isSharedCheck_2619_;
goto v_resetjp_2603_;
}
v_resetjp_2603_:
{
if (!lean_is_scalar(v_a_2602_))
{
lean_object* v_mvarId_2610_; lean_object* v_numNewEqs_2611_; lean_object* v___x_2612_; lean_object* v___x_2614_; 
v_mvarId_2610_ = lean_ctor_get(v_a_2602_, 0);
lean_inc(v_mvarId_2610_);
v_numNewEqs_2611_ = lean_ctor_get(v_a_2602_, 1);
lean_inc(v_numNewEqs_2611_);
lean_dec_ref_known(v_a_2602_, 2);
v___x_2612_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2612_, 0, v_mvarId_2610_);
lean_ctor_set(v___x_2612_, 1, v_subst_2440_);
lean_ctor_set(v___x_2612_, 2, v_numNewEqs_2611_);
if (v_isShared_2591_ == 0)
{
lean_ctor_set(v___x_2590_, 0, v___x_2612_);
v___x_2614_ = v___x_2590_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v___x_2612_);
v___x_2614_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
lean_object* v___x_2616_; 
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 0, v___x_2614_);
v___x_2616_ = v___x_2604_;
goto v_reusejp_2615_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2614_);
v___x_2616_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2615_;
}
v_reusejp_2615_:
{
return v___x_2616_;
}
}
}
else
{
lean_object* v___x_2606_; lean_object* v___x_2608_; 
lean_del_object(v___x_2590_);
lean_dec(v_subst_2440_);
v___x_2606_ = lean_box(0);
if (v_isShared_2605_ == 0)
{
lean_ctor_set(v___x_2604_, 0, v___x_2606_);
v___x_2608_ = v___x_2604_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v___x_2606_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
}
else
{
lean_object* v_a_2620_; lean_object* v___x_2622_; uint8_t v_isShared_2623_; uint8_t v_isSharedCheck_2627_; 
lean_del_object(v___x_2590_);
lean_dec(v_subst_2440_);
v_a_2620_ = lean_ctor_get(v___x_2601_, 0);
v_isSharedCheck_2627_ = !lean_is_exclusive(v___x_2601_);
if (v_isSharedCheck_2627_ == 0)
{
v___x_2622_ = v___x_2601_;
v_isShared_2623_ = v_isSharedCheck_2627_;
goto v_resetjp_2621_;
}
else
{
lean_inc(v_a_2620_);
lean_dec(v___x_2601_);
v___x_2622_ = lean_box(0);
v_isShared_2623_ = v_isSharedCheck_2627_;
goto v_resetjp_2621_;
}
v_resetjp_2621_:
{
lean_object* v___x_2625_; 
if (v_isShared_2623_ == 0)
{
v___x_2625_ = v___x_2622_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2626_; 
v_reuseFailAlloc_2626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2626_, 0, v_a_2620_);
v___x_2625_ = v_reuseFailAlloc_2626_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
return v___x_2625_;
}
}
}
}
}
else
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2635_; 
lean_del_object(v___x_2590_);
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2628_ = lean_ctor_get(v___x_2597_, 0);
v_isSharedCheck_2635_ = !lean_is_exclusive(v___x_2597_);
if (v_isSharedCheck_2635_ == 0)
{
v___x_2630_ = v___x_2597_;
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2597_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2635_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___x_2633_; 
if (v_isShared_2631_ == 0)
{
v___x_2633_ = v___x_2630_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_a_2628_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
return v___x_2633_;
}
}
}
}
}
else
{
lean_object* v_a_2636_; lean_object* v___x_2638_; uint8_t v_isShared_2639_; uint8_t v_isSharedCheck_2643_; 
lean_del_object(v___x_2590_);
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2636_ = lean_ctor_get(v___x_2593_, 0);
v_isSharedCheck_2643_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2643_ == 0)
{
v___x_2638_ = v___x_2593_;
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
else
{
lean_inc(v_a_2636_);
lean_dec(v___x_2593_);
v___x_2638_ = lean_box(0);
v_isShared_2639_ = v_isSharedCheck_2643_;
goto v_resetjp_2637_;
}
v_resetjp_2637_:
{
lean_object* v___x_2641_; 
if (v_isShared_2639_ == 0)
{
v___x_2641_ = v___x_2638_;
goto v_reusejp_2640_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v_a_2636_);
v___x_2641_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2640_;
}
v_reusejp_2640_:
{
return v___x_2641_;
}
}
}
}
}
else
{
uint8_t v___x_2645_; 
lean_dec(v_a_2587_);
v___x_2645_ = 0;
v_a_2540_ = v___x_2645_;
goto v___jp_2539_;
}
}
else
{
lean_object* v_a_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2653_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2646_ = lean_ctor_get(v___x_2586_, 0);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2586_);
if (v_isSharedCheck_2653_ == 0)
{
v___x_2648_ = v___x_2586_;
v_isShared_2649_ = v_isSharedCheck_2653_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_a_2646_);
lean_dec(v___x_2586_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2653_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2651_; 
if (v_isShared_2649_ == 0)
{
v___x_2651_ = v___x_2648_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_a_2646_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
}
}
}
}
else
{
lean_object* v_a_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2662_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2655_ = lean_ctor_get(v___x_2577_, 0);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2577_);
if (v_isSharedCheck_2662_ == 0)
{
v___x_2657_ = v___x_2577_;
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_a_2655_);
lean_dec(v___x_2577_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2662_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_a_2655_);
v___x_2660_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
return v___x_2660_;
}
}
}
}
}
else
{
lean_object* v_a_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2670_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_injectionOffset_x3f_2445_);
lean_dec_ref(v_00_u03b1_2444_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2663_ = lean_ctor_get(v___x_2543_, 0);
v_isSharedCheck_2670_ = !lean_is_exclusive(v___x_2543_);
if (v_isSharedCheck_2670_ == 0)
{
v___x_2665_ = v___x_2543_;
v_isShared_2666_ = v_isSharedCheck_2670_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_a_2663_);
lean_dec(v___x_2543_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2670_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2668_; 
if (v_isShared_2666_ == 0)
{
v___x_2668_ = v___x_2665_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v_a_2663_);
v___x_2668_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
return v___x_2668_;
}
}
}
v___jp_2453_:
{
lean_object* v___x_2456_; lean_object* v___x_2457_; 
lean_inc(v_eqFVarId_2439_);
v___x_2456_ = l_Lean_mkFVar(v_eqFVarId_2439_);
v___x_2457_ = l_Lean_Meta_mkEq(v___y_2455_, v___y_2454_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2457_) == 0)
{
lean_object* v_a_2458_; lean_object* v___x_2459_; lean_object* v___x_2460_; 
v_a_2458_ = lean_ctor_get(v___x_2457_, 0);
lean_inc(v_a_2458_);
lean_dec_ref_known(v___x_2457_, 1);
v___x_2459_ = l_Lean_LocalDecl_userName(v_eqDecl_2443_);
lean_dec_ref(v_eqDecl_2443_);
v___x_2460_ = l_Lean_MVarId_assert(v_mvarId_2438_, v___x_2459_, v_a_2458_, v___x_2456_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2460_) == 0)
{
lean_object* v_a_2461_; lean_object* v___x_2462_; 
v_a_2461_ = lean_ctor_get(v___x_2460_, 0);
lean_inc(v_a_2461_);
lean_dec_ref_known(v___x_2460_, 1);
v___x_2462_ = l_Lean_MVarId_clear(v_a_2461_, v_eqFVarId_2439_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2462_) == 0)
{
lean_object* v_a_2463_; lean_object* v___x_2465_; uint8_t v_isShared_2466_; uint8_t v_isSharedCheck_2473_; 
v_a_2463_ = lean_ctor_get(v___x_2462_, 0);
v_isSharedCheck_2473_ = !lean_is_exclusive(v___x_2462_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2465_ = v___x_2462_;
v_isShared_2466_ = v_isSharedCheck_2473_;
goto v_resetjp_2464_;
}
else
{
lean_inc(v_a_2463_);
lean_dec(v___x_2462_);
v___x_2465_ = lean_box(0);
v_isShared_2466_ = v_isSharedCheck_2473_;
goto v_resetjp_2464_;
}
v_resetjp_2464_:
{
lean_object* v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v___x_2471_; 
v___x_2467_ = lean_unsigned_to_nat(1u);
v___x_2468_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2468_, 0, v_a_2463_);
lean_ctor_set(v___x_2468_, 1, v_subst_2440_);
lean_ctor_set(v___x_2468_, 2, v___x_2467_);
v___x_2469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2469_, 0, v___x_2468_);
if (v_isShared_2466_ == 0)
{
lean_ctor_set(v___x_2465_, 0, v___x_2469_);
v___x_2471_ = v___x_2465_;
goto v_reusejp_2470_;
}
else
{
lean_object* v_reuseFailAlloc_2472_; 
v_reuseFailAlloc_2472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2472_, 0, v___x_2469_);
v___x_2471_ = v_reuseFailAlloc_2472_;
goto v_reusejp_2470_;
}
v_reusejp_2470_:
{
return v___x_2471_;
}
}
}
else
{
lean_object* v_a_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2481_; 
lean_dec(v_subst_2440_);
v_a_2474_ = lean_ctor_get(v___x_2462_, 0);
v_isSharedCheck_2481_ = !lean_is_exclusive(v___x_2462_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2476_ = v___x_2462_;
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_a_2474_);
lean_dec(v___x_2462_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2481_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v___x_2479_; 
if (v_isShared_2477_ == 0)
{
v___x_2479_ = v___x_2476_;
goto v_reusejp_2478_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_a_2474_);
v___x_2479_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2478_;
}
v_reusejp_2478_:
{
return v___x_2479_;
}
}
}
}
else
{
lean_object* v_a_2482_; lean_object* v___x_2484_; uint8_t v_isShared_2485_; uint8_t v_isSharedCheck_2489_; 
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
v_a_2482_ = lean_ctor_get(v___x_2460_, 0);
v_isSharedCheck_2489_ = !lean_is_exclusive(v___x_2460_);
if (v_isSharedCheck_2489_ == 0)
{
v___x_2484_ = v___x_2460_;
v_isShared_2485_ = v_isSharedCheck_2489_;
goto v_resetjp_2483_;
}
else
{
lean_inc(v_a_2482_);
lean_dec(v___x_2460_);
v___x_2484_ = lean_box(0);
v_isShared_2485_ = v_isSharedCheck_2489_;
goto v_resetjp_2483_;
}
v_resetjp_2483_:
{
lean_object* v___x_2487_; 
if (v_isShared_2485_ == 0)
{
v___x_2487_ = v___x_2484_;
goto v_reusejp_2486_;
}
else
{
lean_object* v_reuseFailAlloc_2488_; 
v_reuseFailAlloc_2488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2488_, 0, v_a_2482_);
v___x_2487_ = v_reuseFailAlloc_2488_;
goto v_reusejp_2486_;
}
v_reusejp_2486_:
{
return v___x_2487_;
}
}
}
}
else
{
lean_object* v_a_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2497_; 
lean_dec_ref(v___x_2456_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2490_ = lean_ctor_get(v___x_2457_, 0);
v_isSharedCheck_2497_ = !lean_is_exclusive(v___x_2457_);
if (v_isSharedCheck_2497_ == 0)
{
v___x_2492_ = v___x_2457_;
v_isShared_2493_ = v_isSharedCheck_2497_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_a_2490_);
lean_dec(v___x_2457_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2497_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2495_; 
if (v_isShared_2493_ == 0)
{
v___x_2495_ = v___x_2492_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v_a_2490_);
v___x_2495_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
return v___x_2495_;
}
}
}
}
v___jp_2498_:
{
lean_object* v___x_2500_; 
lean_inc_ref(v_a_2446_);
v___x_2500_ = lean_whnf(v_a_2446_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2500_) == 0)
{
lean_object* v_a_2501_; lean_object* v___x_2502_; 
v_a_2501_ = lean_ctor_get(v___x_2500_, 0);
lean_inc(v_a_2501_);
lean_dec_ref_known(v___x_2500_, 1);
lean_inc_ref(v_b_2447_);
v___x_2502_ = lean_whnf(v_b_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2502_) == 0)
{
lean_object* v_a_2503_; uint8_t v___x_2504_; 
v_a_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2502_, 1);
v___x_2504_ = lean_expr_eqv(v_a_2501_, v_a_2446_);
lean_dec_ref(v_a_2446_);
if (v___x_2504_ == 0)
{
lean_dec_ref(v_b_2447_);
lean_dec(v_caseName_x3f_2441_);
v___y_2454_ = v_a_2503_;
v___y_2455_ = v_a_2501_;
goto v___jp_2453_;
}
else
{
if (v___y_2499_ == 0)
{
uint8_t v___x_2505_; 
v___x_2505_ = lean_expr_eqv(v_a_2503_, v_b_2447_);
lean_dec_ref(v_b_2447_);
if (v___x_2505_ == 0)
{
lean_dec(v_caseName_x3f_2441_);
v___y_2454_ = v_a_2503_;
v___y_2455_ = v_a_2501_;
goto v___jp_2453_;
}
else
{
lean_dec(v_a_2503_);
lean_dec(v_a_2501_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
if (!lean_is_scalar(v_caseName_x3f_2441_))
{
lean_object* v_val_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; 
v_val_2511_ = lean_ctor_get(v_caseName_x3f_2441_, 0);
lean_inc(v_val_2511_);
lean_dec_ref_known(v_caseName_x3f_2441_, 1);
v___x_2512_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_2513_ = l_Lean_LocalDecl_type(v_eqDecl_2443_);
lean_dec_ref(v_eqDecl_2443_);
v___x_2514_ = l_Lean_indentExpr(v___x_2513_);
v___x_2515_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2515_, 0, v___x_2512_);
lean_ctor_set(v___x_2515_, 1, v___x_2514_);
v___x_2516_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1);
v___x_2517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2515_);
lean_ctor_set(v___x_2517_, 1, v___x_2516_);
v___x_2518_ = l_Lean_MessageData_ofConstName(v_val_2511_, v___y_2499_);
v___x_2519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2519_, 0, v___x_2517_);
lean_ctor_set(v___x_2519_, 1, v___x_2518_);
v___x_2520_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg___closed__3);
v___x_2521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2521_, 0, v___x_2519_);
lean_ctor_set(v___x_2521_, 1, v___x_2520_);
v___x_2522_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_2521_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
return v___x_2522_;
}
else
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2506_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_2507_ = l_Lean_LocalDecl_type(v_eqDecl_2443_);
lean_dec_ref(v_eqDecl_2443_);
v___x_2508_ = l_Lean_indentExpr(v___x_2507_);
v___x_2509_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2509_, 0, v___x_2506_);
lean_ctor_set(v___x_2509_, 1, v___x_2508_);
v___x_2510_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_2509_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
return v___x_2510_;
}
}
}
else
{
lean_dec_ref(v_b_2447_);
lean_dec(v_caseName_x3f_2441_);
v___y_2454_ = v_a_2503_;
v___y_2455_ = v_a_2501_;
goto v___jp_2453_;
}
}
}
else
{
lean_object* v_a_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2530_; 
lean_dec(v_a_2501_);
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2523_ = lean_ctor_get(v___x_2502_, 0);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2502_);
if (v_isSharedCheck_2530_ == 0)
{
v___x_2525_ = v___x_2502_;
v_isShared_2526_ = v_isSharedCheck_2530_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_a_2523_);
lean_dec(v___x_2502_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2530_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2528_; 
if (v_isShared_2526_ == 0)
{
v___x_2528_ = v___x_2525_;
goto v_reusejp_2527_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v_a_2523_);
v___x_2528_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2527_;
}
v_reusejp_2527_:
{
return v___x_2528_;
}
}
}
}
else
{
lean_object* v_a_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2538_; 
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
v_a_2531_ = lean_ctor_get(v___x_2500_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2500_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2533_ = v___x_2500_;
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_a_2531_);
lean_dec(v___x_2500_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2538_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v___x_2536_; 
if (v_isShared_2534_ == 0)
{
v___x_2536_ = v___x_2533_;
goto v_reusejp_2535_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_a_2531_);
v___x_2536_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2535_;
}
v_reusejp_2535_:
{
return v___x_2536_;
}
}
}
}
v___jp_2539_:
{
if (v_invertBijections_2442_ == 0)
{
lean_dec_ref(v_00_u03b1_2444_);
v___y_2499_ = v_a_2540_;
goto v___jp_2498_;
}
else
{
lean_object* v___x_2541_; 
lean_inc_ref(v_b_2447_);
lean_inc_ref(v_a_2446_);
lean_inc(v_subst_2440_);
lean_inc_ref(v_eqDecl_2443_);
lean_inc(v_mvarId_2438_);
v___x_2541_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEqInvertingBijections_x3f(v_mvarId_2438_, v_eqDecl_2443_, v_subst_2440_, v_00_u03b1_2444_, v_a_2446_, v_b_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_);
if (lean_ptr_tag(v___x_2541_) == 0)
{
lean_object* v_a_2542_; 
v_a_2542_ = lean_ctor_get(v___x_2541_, 0);
if (lean_obj_tag(v_a_2542_) == 1)
{
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
return v___x_2541_;
}
else
{
lean_dec_ref_known(v___x_2541_, 1);
v___y_2499_ = v_a_2540_;
goto v___jp_2498_;
}
}
else
{
lean_dec_ref(v_b_2447_);
lean_dec_ref(v_a_2446_);
lean_dec_ref(v_eqDecl_2443_);
lean_dec(v_caseName_x3f_2441_);
lean_dec(v_subst_2440_);
lean_dec(v_eqFVarId_2439_);
lean_dec(v_mvarId_2438_);
return v___x_2541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object* v_mvarId_2671_, lean_object* v_eqFVarId_2672_, lean_object* v_subst_2673_, lean_object* v_caseName_x3f_2674_, lean_object* v_invertBijections_2675_, lean_object* v_eqDecl_2676_, lean_object* v_00_u03b1_2677_, lean_object* v_injectionOffset_x3f_2678_, lean_object* v_a_2679_, lean_object* v_b_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_, lean_object* v_a_2685_){
_start:
{
uint8_t v_invertBijections_boxed_2686_; lean_object* v_res_2687_; 
v_invertBijections_boxed_2686_ = lean_unbox(v_invertBijections_2675_);
v_res_2687_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_2671_, v_eqFVarId_2672_, v_subst_2673_, v_caseName_x3f_2674_, v_invertBijections_boxed_2686_, v_eqDecl_2676_, v_00_u03b1_2677_, v_injectionOffset_x3f_2678_, v_a_2679_, v_b_2680_, v_a_2681_, v_a_2682_, v_a_2683_, v_a_2684_);
lean_dec(v_a_2684_);
lean_dec_ref(v_a_2683_);
lean_dec(v_a_2682_);
lean_dec_ref(v_a_2681_);
return v_res_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object* v_mvarId_2688_, lean_object* v_val_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2688_, v_val_2689_, v___y_2691_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object* v_mvarId_2696_, lean_object* v_val_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_, lean_object* v___y_2702_){
_start:
{
lean_object* v_res_2703_; 
v_res_2703_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(v_mvarId_2696_, v_val_2697_, v___y_2698_, v___y_2699_, v___y_2700_, v___y_2701_);
lean_dec(v___y_2701_);
lean_dec_ref(v___y_2700_);
lean_dec(v___y_2699_);
lean_dec_ref(v___y_2698_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object* v_00_u03b2_2704_, lean_object* v_x_2705_, lean_object* v_x_2706_, lean_object* v_x_2707_){
_start:
{
lean_object* v___x_2708_; 
v___x_2708_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_x_2705_, v_x_2706_, v_x_2707_);
return v___x_2708_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2709_, lean_object* v_x_2710_, size_t v_x_2711_, size_t v_x_2712_, lean_object* v_x_2713_, lean_object* v_x_2714_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_2710_, v_x_2711_, v_x_2712_, v_x_2713_, v_x_2714_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2716_, lean_object* v_x_2717_, lean_object* v_x_2718_, lean_object* v_x_2719_, lean_object* v_x_2720_, lean_object* v_x_2721_){
_start:
{
size_t v_x_6862__boxed_2722_; size_t v_x_6863__boxed_2723_; lean_object* v_res_2724_; 
v_x_6862__boxed_2722_ = lean_unbox_usize(v_x_2718_);
lean_dec(v_x_2718_);
v_x_6863__boxed_2723_ = lean_unbox_usize(v_x_2719_);
lean_dec(v_x_2719_);
v_res_2724_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(v_00_u03b2_2716_, v_x_2717_, v_x_6862__boxed_2722_, v_x_6863__boxed_2723_, v_x_2720_, v_x_2721_);
return v_res_2724_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_2725_, lean_object* v_constName_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v___x_2732_; 
v___x_2732_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___redArg(v_constName_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_);
return v___x_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_2733_, lean_object* v_constName_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_){
_start:
{
lean_object* v_res_2740_; 
v_res_2740_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4(v_00_u03b1_2733_, v_constName_2734_, v___y_2735_, v___y_2736_, v___y_2737_, v___y_2738_);
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2741_, lean_object* v_n_2742_, lean_object* v_k_2743_, lean_object* v_v_2744_){
_start:
{
lean_object* v___x_2745_; 
v___x_2745_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v_n_2742_, v_k_2743_, v_v_2744_);
return v___x_2745_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_2746_, size_t v_depth_2747_, lean_object* v_keys_2748_, lean_object* v_vals_2749_, lean_object* v_heq_2750_, lean_object* v_i_2751_, lean_object* v_entries_2752_){
_start:
{
lean_object* v___x_2753_; 
v___x_2753_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___redArg(v_depth_2747_, v_keys_2748_, v_vals_2749_, v_i_2751_, v_entries_2752_);
return v___x_2753_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_2754_, lean_object* v_depth_2755_, lean_object* v_keys_2756_, lean_object* v_vals_2757_, lean_object* v_heq_2758_, lean_object* v_i_2759_, lean_object* v_entries_2760_){
_start:
{
size_t v_depth_boxed_2761_; lean_object* v_res_2762_; 
v_depth_boxed_2761_ = lean_unbox_usize(v_depth_2755_);
lean_dec(v_depth_2755_);
v_res_2762_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_2754_, v_depth_boxed_2761_, v_keys_2756_, v_vals_2757_, v_heq_2758_, v_i_2759_, v_entries_2760_);
lean_dec_ref(v_vals_2757_);
lean_dec_ref(v_keys_2756_);
return v_res_2762_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b1_2763_, lean_object* v_ref_2764_, lean_object* v_constName_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
lean_object* v___x_2771_; 
v___x_2771_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_2764_, v_constName_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_);
return v___x_2771_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b1_2772_, lean_object* v_ref_2773_, lean_object* v_constName_2774_, lean_object* v___y_2775_, lean_object* v___y_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_){
_start:
{
lean_object* v_res_2780_; 
v_res_2780_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7(v_00_u03b1_2772_, v_ref_2773_, v_constName_2774_, v___y_2775_, v___y_2776_, v___y_2777_, v___y_2778_);
lean_dec(v___y_2778_);
lean_dec_ref(v___y_2777_);
lean_dec(v___y_2776_);
lean_dec_ref(v___y_2775_);
lean_dec(v_ref_2773_);
return v_res_2780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_2781_, lean_object* v_x_2782_, lean_object* v_x_2783_, lean_object* v_x_2784_, lean_object* v_x_2785_){
_start:
{
lean_object* v___x_2786_; 
v___x_2786_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3_spec__5___redArg(v_x_2782_, v_x_2783_, v_x_2784_, v_x_2785_);
return v___x_2786_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_2787_, lean_object* v_ref_2788_, lean_object* v_msg_2789_, lean_object* v_declHint_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_){
_start:
{
lean_object* v___x_2796_; 
v___x_2796_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_2788_, v_msg_2789_, v_declHint_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_);
return v___x_2796_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2797_, lean_object* v_ref_2798_, lean_object* v_msg_2799_, lean_object* v_declHint_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_){
_start:
{
lean_object* v_res_2806_; 
v_res_2806_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9(v_00_u03b1_2797_, v_ref_2798_, v_msg_2799_, v_declHint_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_);
lean_dec(v___y_2804_);
lean_dec_ref(v___y_2803_);
lean_dec(v___y_2802_);
lean_dec_ref(v___y_2801_);
lean_dec(v_ref_2798_);
return v_res_2806_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(lean_object* v_msg_2807_, lean_object* v_declHint_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
lean_object* v___x_2814_; 
v___x_2814_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___redArg(v_msg_2807_, v_declHint_2808_, v___y_2812_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11___boxed(lean_object* v_msg_2815_, lean_object* v_declHint_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
lean_object* v_res_2822_; 
v_res_2822_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__10_spec__11(v_msg_2815_, v_declHint_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_);
lean_dec(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec(v___y_2818_);
lean_dec_ref(v___y_2817_);
return v_res_2822_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_2823_, lean_object* v_ref_2824_, lean_object* v_msg_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v___x_2831_; 
v___x_2831_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_ref_2824_, v_msg_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_2832_, lean_object* v_ref_2833_, lean_object* v_msg_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_){
_start:
{
lean_object* v_res_2840_; 
v_res_2840_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(v_00_u03b1_2832_, v_ref_2833_, v_msg_2834_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v_ref_2833_);
return v_res_2840_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(lean_object* v_x_2841_, lean_object* v_x_2842_){
_start:
{
if (!lean_is_scalar(v_x_2841_))
{
if (!lean_is_scalar(v_x_2842_))
{
lean_object* v_val_2846_; lean_object* v_val_2847_; uint8_t v___x_2848_; 
v_val_2846_ = lean_ctor_get(v_x_2841_, 0);
v_val_2847_ = lean_ctor_get(v_x_2842_, 0);
v___x_2848_ = lean_nat_dec_eq(v_val_2846_, v_val_2847_);
return v___x_2848_;
}
else
{
uint8_t v___x_2845_; 
v___x_2845_ = 0;
return v___x_2845_;
}
}
else
{
if (!lean_is_scalar(v_x_2842_))
{
uint8_t v___x_2844_; 
v___x_2844_ = 0;
return v___x_2844_;
}
else
{
uint8_t v___x_2843_; 
v___x_2843_ = 1;
return v___x_2843_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0___boxed(lean_object* v_x_2849_, lean_object* v_x_2850_){
_start:
{
uint8_t v_res_2851_; lean_object* v_r_2852_; 
v_res_2851_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v_x_2849_, v_x_2850_);
lean_dec(v_x_2850_);
lean_dec(v_x_2849_);
v_r_2852_ = lean_box(v_res_2851_);
return v_r_2852_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(lean_object* v_e_2853_, lean_object* v___y_2854_){
_start:
{
uint8_t v___x_2856_; 
v___x_2856_ = l_Lean_Expr_hasMVar(v_e_2853_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; 
v___x_2857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2857_, 0, v_e_2853_);
return v___x_2857_;
}
else
{
lean_object* v___x_2858_; lean_object* v_mctx_2859_; lean_object* v___x_2860_; lean_object* v_fst_2861_; lean_object* v_snd_2862_; lean_object* v___x_2863_; lean_object* v_cache_2864_; lean_object* v_zetaDeltaFVarIds_2865_; lean_object* v_postponed_2866_; lean_object* v_diag_2867_; lean_object* v___x_2869_; uint8_t v_isShared_2870_; uint8_t v_isSharedCheck_2876_; 
v___x_2858_ = lean_st_ref_get(v___y_2854_);
v_mctx_2859_ = lean_ctor_get(v___x_2858_, 0);
lean_inc_ref(v_mctx_2859_);
lean_dec(v___x_2858_);
v___x_2860_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2853_, v_mctx_2859_);
v_fst_2861_ = lean_ctor_get(v___x_2860_, 0);
lean_inc(v_fst_2861_);
v_snd_2862_ = lean_ctor_get(v___x_2860_, 1);
lean_inc(v_snd_2862_);
lean_dec_ref(v___x_2860_);
v___x_2863_ = lean_st_ref_take(v___y_2854_);
v_cache_2864_ = lean_ctor_get(v___x_2863_, 1);
v_zetaDeltaFVarIds_2865_ = lean_ctor_get(v___x_2863_, 2);
v_postponed_2866_ = lean_ctor_get(v___x_2863_, 3);
v_diag_2867_ = lean_ctor_get(v___x_2863_, 4);
v_isSharedCheck_2876_ = !lean_is_exclusive(v___x_2863_);
if (v_isSharedCheck_2876_ == 0)
{
lean_object* v_unused_2877_; 
v_unused_2877_ = lean_ctor_get(v___x_2863_, 0);
lean_dec(v_unused_2877_);
v___x_2869_ = v___x_2863_;
v_isShared_2870_ = v_isSharedCheck_2876_;
goto v_resetjp_2868_;
}
else
{
lean_inc(v_diag_2867_);
lean_inc(v_postponed_2866_);
lean_inc(v_zetaDeltaFVarIds_2865_);
lean_inc(v_cache_2864_);
lean_dec(v___x_2863_);
v___x_2869_ = lean_box(0);
v_isShared_2870_ = v_isSharedCheck_2876_;
goto v_resetjp_2868_;
}
v_resetjp_2868_:
{
lean_object* v___x_2872_; 
if (v_isShared_2870_ == 0)
{
lean_ctor_set(v___x_2869_, 0, v_snd_2862_);
v___x_2872_ = v___x_2869_;
goto v_reusejp_2871_;
}
else
{
lean_object* v_reuseFailAlloc_2875_; 
v_reuseFailAlloc_2875_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2875_, 0, v_snd_2862_);
lean_ctor_set(v_reuseFailAlloc_2875_, 1, v_cache_2864_);
lean_ctor_set(v_reuseFailAlloc_2875_, 2, v_zetaDeltaFVarIds_2865_);
lean_ctor_set(v_reuseFailAlloc_2875_, 3, v_postponed_2866_);
lean_ctor_set(v_reuseFailAlloc_2875_, 4, v_diag_2867_);
v___x_2872_ = v_reuseFailAlloc_2875_;
goto v_reusejp_2871_;
}
v_reusejp_2871_:
{
lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___x_2873_ = lean_st_ref_put(v___y_2854_, v___x_2872_);
v___x_2874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2874_, 0, v_fst_2861_);
return v___x_2874_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg___boxed(lean_object* v_e_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_){
_start:
{
lean_object* v_res_2881_; 
v_res_2881_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_2878_, v___y_2879_);
lean_dec(v___y_2879_);
return v_res_2881_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(lean_object* v_e_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
lean_object* v___x_2888_; 
v___x_2888_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_2882_, v___y_2884_);
return v___x_2888_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___boxed(lean_object* v_e_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_){
_start:
{
lean_object* v_res_2895_; 
v_res_2895_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(v_e_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_);
lean_dec(v___y_2893_);
lean_dec_ref(v___y_2892_);
lean_dec(v___y_2891_);
lean_dec_ref(v___y_2890_);
return v_res_2895_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(lean_object* v_mvarId_2896_, lean_object* v_x_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
lean_object* v___x_2903_; 
v___x_2903_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_2896_, v_x_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_);
if (lean_ptr_tag(v___x_2903_) == 0)
{
lean_object* v_a_2904_; lean_object* v___x_2906_; uint8_t v_isShared_2907_; uint8_t v_isSharedCheck_2911_; 
v_a_2904_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2911_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2911_ == 0)
{
v___x_2906_ = v___x_2903_;
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
else
{
lean_inc(v_a_2904_);
lean_dec(v___x_2903_);
v___x_2906_ = lean_box(0);
v_isShared_2907_ = v_isSharedCheck_2911_;
goto v_resetjp_2905_;
}
v_resetjp_2905_:
{
lean_object* v___x_2909_; 
if (v_isShared_2907_ == 0)
{
v___x_2909_ = v___x_2906_;
goto v_reusejp_2908_;
}
else
{
lean_object* v_reuseFailAlloc_2910_; 
v_reuseFailAlloc_2910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2910_, 0, v_a_2904_);
v___x_2909_ = v_reuseFailAlloc_2910_;
goto v_reusejp_2908_;
}
v_reusejp_2908_:
{
return v___x_2909_;
}
}
}
else
{
lean_object* v_a_2912_; lean_object* v___x_2914_; uint8_t v_isShared_2915_; uint8_t v_isSharedCheck_2919_; 
v_a_2912_ = lean_ctor_get(v___x_2903_, 0);
v_isSharedCheck_2919_ = !lean_is_exclusive(v___x_2903_);
if (v_isSharedCheck_2919_ == 0)
{
v___x_2914_ = v___x_2903_;
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
else
{
lean_inc(v_a_2912_);
lean_dec(v___x_2903_);
v___x_2914_ = lean_box(0);
v_isShared_2915_ = v_isSharedCheck_2919_;
goto v_resetjp_2913_;
}
v_resetjp_2913_:
{
lean_object* v___x_2917_; 
if (v_isShared_2915_ == 0)
{
v___x_2917_ = v___x_2914_;
goto v_reusejp_2916_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_a_2912_);
v___x_2917_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2916_;
}
v_reusejp_2916_:
{
return v___x_2917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg___boxed(lean_object* v_mvarId_2920_, lean_object* v_x_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
lean_object* v_res_2927_; 
v_res_2927_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2920_, v_x_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(lean_object* v_00_u03b1_2928_, lean_object* v_mvarId_2929_, lean_object* v_x_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
lean_object* v___x_2936_; 
v___x_2936_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2929_, v_x_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___boxed(lean_object* v_00_u03b1_2937_, lean_object* v_mvarId_2938_, lean_object* v_x_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_){
_start:
{
lean_object* v_res_2945_; 
v_res_2945_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(v_00_u03b1_2937_, v_mvarId_2938_, v_x_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_);
lean_dec(v___y_2943_);
lean_dec_ref(v___y_2942_);
lean_dec(v___y_2941_);
lean_dec_ref(v___y_2940_);
return v_res_2945_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; 
v___x_2964_ = lean_box(0);
v___x_2965_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_2966_ = l_Lean_mkConst(v___x_2965_, v___x_2964_);
return v___x_2966_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0(lean_object* v_mvarId_2967_, lean_object* v_eqFVarId_2968_, uint8_t v___x_2969_, lean_object* v_a_2970_, lean_object* v_subst_2971_, lean_object* v_a_2972_, lean_object* v_b_2973_, lean_object* v___y_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_){
_start:
{
lean_object* v_hne_2980_; lean_object* v___x_3018_; lean_object* v_env_3019_; lean_object* v___x_3020_; lean_object* v_fst_3022_; lean_object* v_fst_3023_; lean_object* v_snd_3024_; lean_object* v___y_3025_; lean_object* v___y_3026_; lean_object* v___y_3027_; lean_object* v___y_3028_; uint8_t v___x_3134_; 
v___x_3018_ = lean_st_ref_get(v___y_2977_);
v_env_3019_ = lean_ctor_get(v___x_3018_, 0);
lean_inc_ref(v_env_3019_);
lean_dec(v___x_3018_);
v___x_3020_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__2));
v___x_3134_ = l_Lean_Environment_contains(v_env_3019_, v___x_3020_, v___x_2969_);
lean_dec_ref(v_env_3019_);
if (v___x_3134_ == 0)
{
lean_object* v___x_3135_; lean_object* v___x_3136_; 
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v___x_3135_ = lean_box(0);
v___x_3136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3135_);
return v___x_3136_;
}
else
{
lean_object* v___x_3137_; 
lean_inc_ref(v_a_2972_);
v___x_3137_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_a_2972_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3137_) == 0)
{
lean_object* v_a_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3281_; 
v_a_3138_ = lean_ctor_get(v___x_3137_, 0);
v_isSharedCheck_3281_ = !lean_is_exclusive(v___x_3137_);
if (v_isSharedCheck_3281_ == 0)
{
v___x_3140_ = v___x_3137_;
v_isShared_3141_ = v_isSharedCheck_3281_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_a_3138_);
lean_dec(v___x_3137_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3281_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
if (lean_obj_tag(v_a_3138_) == 1)
{
lean_object* v_val_3142_; lean_object* v_fst_3143_; lean_object* v_snd_3144_; lean_object* v___x_3145_; 
lean_del_object(v___x_3140_);
v_val_3142_ = lean_ctor_get(v_a_3138_, 0);
lean_inc(v_val_3142_);
lean_dec_ref_known(v_a_3138_, 1);
v_fst_3143_ = lean_ctor_get(v_val_3142_, 0);
lean_inc(v_fst_3143_);
v_snd_3144_ = lean_ctor_get(v_val_3142_, 1);
lean_inc(v_snd_3144_);
lean_dec(v_val_3142_);
lean_inc_ref(v_b_2973_);
v___x_3145_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_b_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3145_) == 0)
{
lean_object* v_a_3146_; lean_object* v___x_3148_; uint8_t v_isShared_3149_; uint8_t v_isSharedCheck_3268_; 
v_a_3146_ = lean_ctor_get(v___x_3145_, 0);
v_isSharedCheck_3268_ = !lean_is_exclusive(v___x_3145_);
if (v_isSharedCheck_3268_ == 0)
{
v___x_3148_ = v___x_3145_;
v_isShared_3149_ = v_isSharedCheck_3268_;
goto v_resetjp_3147_;
}
else
{
lean_inc(v_a_3146_);
lean_dec(v___x_3145_);
v___x_3148_ = lean_box(0);
v_isShared_3149_ = v_isSharedCheck_3268_;
goto v_resetjp_3147_;
}
v_resetjp_3147_:
{
if (lean_obj_tag(v_a_3146_) == 1)
{
lean_object* v_val_3150_; lean_object* v_fst_3151_; lean_object* v_snd_3152_; lean_object* v___x_3153_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; uint8_t v___x_3236_; 
lean_del_object(v___x_3148_);
v_val_3150_ = lean_ctor_get(v_a_3146_, 0);
lean_inc(v_val_3150_);
lean_dec_ref_known(v_a_3146_, 1);
v_fst_3151_ = lean_ctor_get(v_val_3150_, 0);
lean_inc(v_fst_3151_);
v_snd_3152_ = lean_ctor_get(v_val_3150_, 1);
lean_inc(v_snd_3152_);
lean_dec(v_val_3150_);
v___x_3153_ = lean_unsigned_to_nat(0u);
v___x_3236_ = lean_nat_dec_eq(v_snd_3144_, v___x_3153_);
if (v___x_3236_ == 0)
{
uint8_t v___x_3237_; 
v___x_3237_ = lean_nat_dec_eq(v_snd_3152_, v___x_3153_);
if (v___x_3237_ == 0)
{
uint8_t v___x_3238_; 
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_eqFVarId_2968_);
v___x_3238_ = lean_nat_dec_lt(v_snd_3144_, v_snd_3152_);
if (v___x_3238_ == 0)
{
uint8_t v___x_3239_; 
v___x_3239_ = lean_nat_dec_eq(v_snd_3144_, v_snd_3152_);
if (v___x_3239_ == 0)
{
lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___x_3240_ = lean_nat_sub(v_snd_3144_, v_snd_3152_);
lean_dec(v_snd_3144_);
v___x_3241_ = l_Lean_mkNatLit(v___x_3240_);
v___x_3242_ = l_Lean_Meta_mkAdd(v_fst_3143_, v___x_3241_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3242_) == 0)
{
lean_object* v_a_3243_; 
v_a_3243_ = lean_ctor_get(v___x_3242_, 0);
lean_inc(v_a_3243_);
lean_dec_ref_known(v___x_3242_, 1);
v_fst_3022_ = v_a_3243_;
v_fst_3023_ = v_fst_3151_;
v_snd_3024_ = v_snd_3152_;
v___y_3025_ = v___y_2974_;
v___y_3026_ = v___y_2975_;
v___y_3027_ = v___y_2976_;
v___y_3028_ = v___y_2977_;
goto v___jp_3021_;
}
else
{
lean_object* v_a_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3251_; 
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3244_ = lean_ctor_get(v___x_3242_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v___x_3242_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3246_ = v___x_3242_;
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_a_3244_);
lean_dec(v___x_3242_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3251_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v___x_3249_; 
if (v_isShared_3247_ == 0)
{
v___x_3249_ = v___x_3246_;
goto v_reusejp_3248_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_a_3244_);
v___x_3249_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3248_;
}
v_reusejp_3248_:
{
return v___x_3249_;
}
}
}
}
else
{
lean_dec(v_snd_3152_);
v_fst_3022_ = v_fst_3143_;
v_fst_3023_ = v_fst_3151_;
v_snd_3024_ = v_snd_3144_;
v___y_3025_ = v___y_2974_;
v___y_3026_ = v___y_2975_;
v___y_3027_ = v___y_2976_;
v___y_3028_ = v___y_2977_;
goto v___jp_3021_;
}
}
else
{
lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v___x_3252_ = lean_nat_sub(v_snd_3152_, v_snd_3144_);
lean_dec(v_snd_3152_);
v___x_3253_ = l_Lean_mkNatLit(v___x_3252_);
v___x_3254_ = l_Lean_Meta_mkAdd(v_fst_3151_, v___x_3253_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3254_) == 0)
{
lean_object* v_a_3255_; 
v_a_3255_ = lean_ctor_get(v___x_3254_, 0);
lean_inc(v_a_3255_);
lean_dec_ref_known(v___x_3254_, 1);
v_fst_3022_ = v_fst_3143_;
v_fst_3023_ = v_a_3255_;
v_snd_3024_ = v_snd_3144_;
v___y_3025_ = v___y_2974_;
v___y_3026_ = v___y_2975_;
v___y_3027_ = v___y_2976_;
v___y_3028_ = v___y_2977_;
goto v___jp_3021_;
}
else
{
lean_object* v_a_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3263_; 
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3256_ = lean_ctor_get(v___x_3254_, 0);
v_isSharedCheck_3263_ = !lean_is_exclusive(v___x_3254_);
if (v_isSharedCheck_3263_ == 0)
{
v___x_3258_ = v___x_3254_;
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_a_3256_);
lean_dec(v___x_3254_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3263_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v___x_3261_; 
if (v_isShared_3259_ == 0)
{
v___x_3261_ = v___x_3258_;
goto v_reusejp_3260_;
}
else
{
lean_object* v_reuseFailAlloc_3262_; 
v_reuseFailAlloc_3262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3262_, 0, v_a_3256_);
v___x_3261_ = v_reuseFailAlloc_3262_;
goto v_reusejp_3260_;
}
v_reusejp_3260_:
{
return v___x_3261_;
}
}
}
}
}
else
{
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
goto v___jp_3189_;
}
}
else
{
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
goto v___jp_3189_;
}
v___jp_3154_:
{
uint8_t v___x_3158_; 
v___x_3158_ = lean_nat_dec_lt(v___x_3153_, v_snd_3152_);
if (v___x_3158_ == 0)
{
lean_dec(v___y_3156_);
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
goto v___jp_3015_;
}
else
{
lean_object* v___x_3159_; uint8_t v___x_3160_; 
v___x_3159_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_3160_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v___y_3156_, v___x_3159_);
lean_dec(v___y_3156_);
if (v___x_3160_ == 0)
{
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
goto v___jp_3015_;
}
else
{
lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3161_ = lean_unsigned_to_nat(1u);
v___x_3162_ = lean_nat_sub(v_snd_3152_, v___x_3161_);
lean_dec(v_snd_3152_);
v___x_3163_ = l_Lean_mkNatLit(v___x_3162_);
v___x_3164_ = l_Lean_Meta_mkAdd(v_fst_3151_, v___x_3163_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3164_) == 0)
{
lean_object* v_a_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; 
v_a_3165_ = lean_ctor_get(v___x_3164_, 0);
lean_inc(v_a_3165_);
lean_dec_ref_known(v___x_3164_, 1);
v___x_3166_ = lean_box(0);
lean_inc(v___y_3157_);
v___x_3167_ = l_Lean_mkConst(v___y_3157_, v___x_3166_);
v___x_3168_ = l_Lean_Expr_app___override(v___x_3167_, v_a_3165_);
v___x_3169_ = lean_mk_empty_array_with_capacity(v___x_3161_);
v___x_3170_ = lean_array_push(v___x_3169_, v___x_3168_);
lean_inc(v___y_3155_);
v___x_3171_ = l_Lean_Meta_mkAppM(v___y_3155_, v___x_3170_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
lean_inc(v_a_3172_);
lean_dec_ref_known(v___x_3171_, 1);
v_hne_2980_ = v_a_3172_;
goto v___jp_2979_;
}
else
{
lean_object* v_a_3173_; lean_object* v___x_3175_; uint8_t v_isShared_3176_; uint8_t v_isSharedCheck_3180_; 
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3173_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3180_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3180_ == 0)
{
v___x_3175_ = v___x_3171_;
v_isShared_3176_ = v_isSharedCheck_3180_;
goto v_resetjp_3174_;
}
else
{
lean_inc(v_a_3173_);
lean_dec(v___x_3171_);
v___x_3175_ = lean_box(0);
v_isShared_3176_ = v_isSharedCheck_3180_;
goto v_resetjp_3174_;
}
v_resetjp_3174_:
{
lean_object* v___x_3178_; 
if (v_isShared_3176_ == 0)
{
v___x_3178_ = v___x_3175_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v_a_3173_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
return v___x_3178_;
}
}
}
}
else
{
lean_object* v_a_3181_; lean_object* v___x_3183_; uint8_t v_isShared_3184_; uint8_t v_isSharedCheck_3188_; 
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3181_ = lean_ctor_get(v___x_3164_, 0);
v_isSharedCheck_3188_ = !lean_is_exclusive(v___x_3164_);
if (v_isSharedCheck_3188_ == 0)
{
v___x_3183_ = v___x_3164_;
v_isShared_3184_ = v_isSharedCheck_3188_;
goto v_resetjp_3182_;
}
else
{
lean_inc(v_a_3181_);
lean_dec(v___x_3164_);
v___x_3183_ = lean_box(0);
v_isShared_3184_ = v_isSharedCheck_3188_;
goto v_resetjp_3182_;
}
v_resetjp_3182_:
{
lean_object* v___x_3186_; 
if (v_isShared_3184_ == 0)
{
v___x_3186_ = v___x_3183_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v_a_3181_);
v___x_3186_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
return v___x_3186_;
}
}
}
}
}
}
v___jp_3189_:
{
lean_object* v___x_3190_; lean_object* v_env_3191_; lean_object* v___x_3192_; lean_object* v___x_3193_; uint8_t v___x_3194_; 
v___x_3190_ = lean_st_ref_get(v___y_2977_);
v_env_3191_ = lean_ctor_get(v___x_3190_, 0);
lean_inc_ref(v_env_3191_);
lean_dec(v___x_3190_);
v___x_3192_ = lean_st_ref_get(v___y_2977_);
v___x_3193_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_3194_ = l_Lean_Environment_contains(v_env_3191_, v___x_3193_, v___x_2969_);
lean_dec_ref(v_env_3191_);
if (v___x_3194_ == 0)
{
lean_dec(v___x_3192_);
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
goto v___jp_3012_;
}
else
{
lean_object* v_env_3195_; lean_object* v___x_3196_; uint8_t v___x_3197_; 
v_env_3195_ = lean_ctor_get(v___x_3192_, 0);
lean_inc_ref(v_env_3195_);
lean_dec(v___x_3192_);
v___x_3196_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__8));
v___x_3197_ = l_Lean_Environment_contains(v_env_3195_, v___x_3196_, v___x_2969_);
lean_dec_ref(v_env_3195_);
if (v___x_3197_ == 0)
{
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
goto v___jp_3012_;
}
else
{
lean_object* v___x_3198_; 
v___x_3198_ = l_Lean_Meta_evalNat(v_b_2973_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3198_) == 0)
{
lean_object* v_a_3199_; lean_object* v___x_3200_; 
v_a_3199_ = lean_ctor_get(v___x_3198_, 0);
lean_inc(v_a_3199_);
lean_dec_ref_known(v___x_3198_, 1);
v___x_3200_ = l_Lean_Meta_evalNat(v_a_2972_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3200_) == 0)
{
lean_object* v_a_3201_; uint8_t v___x_3202_; 
v_a_3201_ = lean_ctor_get(v___x_3200_, 0);
lean_inc(v_a_3201_);
lean_dec_ref_known(v___x_3200_, 1);
v___x_3202_ = lean_nat_dec_lt(v___x_3153_, v_snd_3144_);
if (v___x_3202_ == 0)
{
lean_dec(v_a_3199_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
v___y_3155_ = v___x_3196_;
v___y_3156_ = v_a_3201_;
v___y_3157_ = v___x_3193_;
goto v___jp_3154_;
}
else
{
lean_object* v___x_3203_; uint8_t v___x_3204_; 
v___x_3203_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_3204_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v_a_3199_, v___x_3203_);
lean_dec(v_a_3199_);
if (v___x_3204_ == 0)
{
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
v___y_3155_ = v___x_3196_;
v___y_3156_ = v_a_3201_;
v___y_3157_ = v___x_3193_;
goto v___jp_3154_;
}
else
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; 
lean_dec(v_a_3201_);
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
v___x_3205_ = lean_unsigned_to_nat(1u);
v___x_3206_ = lean_nat_sub(v_snd_3144_, v___x_3205_);
lean_dec(v_snd_3144_);
v___x_3207_ = l_Lean_mkNatLit(v___x_3206_);
v___x_3208_ = l_Lean_Meta_mkAdd(v_fst_3143_, v___x_3207_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_3208_) == 0)
{
lean_object* v_a_3209_; lean_object* v___x_3210_; lean_object* v___x_3211_; 
v_a_3209_ = lean_ctor_get(v___x_3208_, 0);
lean_inc(v_a_3209_);
lean_dec_ref_known(v___x_3208_, 1);
v___x_3210_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__0___closed__9, &l_Lean_Meta_unifyEq_x3f___lam__0___closed__9_once, _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9);
v___x_3211_ = l_Lean_Expr_app___override(v___x_3210_, v_a_3209_);
v_hne_2980_ = v___x_3211_;
goto v___jp_2979_;
}
else
{
lean_object* v_a_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3219_; 
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3212_ = lean_ctor_get(v___x_3208_, 0);
v_isSharedCheck_3219_ = !lean_is_exclusive(v___x_3208_);
if (v_isSharedCheck_3219_ == 0)
{
v___x_3214_ = v___x_3208_;
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_a_3212_);
lean_dec(v___x_3208_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3217_; 
if (v_isShared_3215_ == 0)
{
v___x_3217_ = v___x_3214_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_a_3212_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
}
}
}
else
{
lean_object* v_a_3220_; lean_object* v___x_3222_; uint8_t v_isShared_3223_; uint8_t v_isSharedCheck_3227_; 
lean_dec(v_a_3199_);
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3220_ = lean_ctor_get(v___x_3200_, 0);
v_isSharedCheck_3227_ = !lean_is_exclusive(v___x_3200_);
if (v_isSharedCheck_3227_ == 0)
{
v___x_3222_ = v___x_3200_;
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
else
{
lean_inc(v_a_3220_);
lean_dec(v___x_3200_);
v___x_3222_ = lean_box(0);
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
v_resetjp_3221_:
{
lean_object* v___x_3225_; 
if (v_isShared_3223_ == 0)
{
v___x_3225_ = v___x_3222_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3226_; 
v_reuseFailAlloc_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3226_, 0, v_a_3220_);
v___x_3225_ = v_reuseFailAlloc_3226_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
return v___x_3225_;
}
}
}
}
else
{
lean_object* v_a_3228_; lean_object* v___x_3230_; uint8_t v_isShared_3231_; uint8_t v_isSharedCheck_3235_; 
lean_dec(v_snd_3152_);
lean_dec(v_fst_3151_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec_ref(v_a_2972_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3228_ = lean_ctor_get(v___x_3198_, 0);
v_isSharedCheck_3235_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3230_ = v___x_3198_;
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
else
{
lean_inc(v_a_3228_);
lean_dec(v___x_3198_);
v___x_3230_ = lean_box(0);
v_isShared_3231_ = v_isSharedCheck_3235_;
goto v_resetjp_3229_;
}
v_resetjp_3229_:
{
lean_object* v___x_3233_; 
if (v_isShared_3231_ == 0)
{
v___x_3233_ = v___x_3230_;
goto v_reusejp_3232_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_a_3228_);
v___x_3233_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3232_;
}
v_reusejp_3232_:
{
return v___x_3233_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_3264_; lean_object* v___x_3266_; 
lean_dec(v_a_3146_);
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v___x_3264_ = lean_box(0);
if (v_isShared_3149_ == 0)
{
lean_ctor_set(v___x_3148_, 0, v___x_3264_);
v___x_3266_ = v___x_3148_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3267_; 
v_reuseFailAlloc_3267_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3267_, 0, v___x_3264_);
v___x_3266_ = v_reuseFailAlloc_3267_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
return v___x_3266_;
}
}
}
}
else
{
lean_object* v_a_3269_; lean_object* v___x_3271_; uint8_t v_isShared_3272_; uint8_t v_isSharedCheck_3276_; 
lean_dec(v_snd_3144_);
lean_dec(v_fst_3143_);
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3269_ = lean_ctor_get(v___x_3145_, 0);
v_isSharedCheck_3276_ = !lean_is_exclusive(v___x_3145_);
if (v_isSharedCheck_3276_ == 0)
{
v___x_3271_ = v___x_3145_;
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
else
{
lean_inc(v_a_3269_);
lean_dec(v___x_3145_);
v___x_3271_ = lean_box(0);
v_isShared_3272_ = v_isSharedCheck_3276_;
goto v_resetjp_3270_;
}
v_resetjp_3270_:
{
lean_object* v___x_3274_; 
if (v_isShared_3272_ == 0)
{
v___x_3274_ = v___x_3271_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v_a_3269_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
else
{
lean_object* v___x_3277_; lean_object* v___x_3279_; 
lean_dec(v_a_3138_);
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v___x_3277_ = lean_box(0);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 0, v___x_3277_);
v___x_3279_ = v___x_3140_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3280_; 
v_reuseFailAlloc_3280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3280_, 0, v___x_3277_);
v___x_3279_ = v_reuseFailAlloc_3280_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
return v___x_3279_;
}
}
}
}
else
{
lean_object* v_a_3282_; lean_object* v___x_3284_; uint8_t v_isShared_3285_; uint8_t v_isSharedCheck_3289_; 
lean_dec_ref(v_b_2973_);
lean_dec_ref(v_a_2972_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3282_ = lean_ctor_get(v___x_3137_, 0);
v_isSharedCheck_3289_ = !lean_is_exclusive(v___x_3137_);
if (v_isSharedCheck_3289_ == 0)
{
v___x_3284_ = v___x_3137_;
v_isShared_3285_ = v_isSharedCheck_3289_;
goto v_resetjp_3283_;
}
else
{
lean_inc(v_a_3282_);
lean_dec(v___x_3137_);
v___x_3284_ = lean_box(0);
v_isShared_3285_ = v_isSharedCheck_3289_;
goto v_resetjp_3283_;
}
v_resetjp_3283_:
{
lean_object* v___x_3287_; 
if (v_isShared_3285_ == 0)
{
v___x_3287_ = v___x_3284_;
goto v_reusejp_3286_;
}
else
{
lean_object* v_reuseFailAlloc_3288_; 
v_reuseFailAlloc_3288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3288_, 0, v_a_3282_);
v___x_3287_ = v_reuseFailAlloc_3288_;
goto v_reusejp_3286_;
}
v_reusejp_3286_:
{
return v___x_3287_;
}
}
}
}
v___jp_2979_:
{
lean_object* v___x_2981_; 
lean_inc(v_mvarId_2967_);
v___x_2981_ = l_Lean_MVarId_getType(v_mvarId_2967_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_2981_) == 0)
{
lean_object* v_a_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v_a_2982_ = lean_ctor_get(v___x_2981_, 0);
lean_inc(v_a_2982_);
lean_dec_ref_known(v___x_2981_, 1);
v___x_2983_ = l_Lean_mkFVar(v_eqFVarId_2968_);
v___x_2984_ = l_Lean_Meta_mkAbsurd(v_a_2982_, v___x_2983_, v_hne_2980_, v___y_2974_, v___y_2975_, v___y_2976_, v___y_2977_);
if (lean_ptr_tag(v___x_2984_) == 0)
{
lean_object* v_a_2985_; lean_object* v___x_2986_; lean_object* v___x_2988_; uint8_t v_isShared_2989_; uint8_t v_isSharedCheck_2994_; 
v_a_2985_ = lean_ctor_get(v___x_2984_, 0);
lean_inc(v_a_2985_);
lean_dec_ref_known(v___x_2984_, 1);
v___x_2986_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2967_, v_a_2985_, v___y_2975_);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___x_2986_);
if (v_isSharedCheck_2994_ == 0)
{
lean_object* v_unused_2995_; 
v_unused_2995_ = lean_ctor_get(v___x_2986_, 0);
lean_dec(v_unused_2995_);
v___x_2988_ = v___x_2986_;
v_isShared_2989_ = v_isSharedCheck_2994_;
goto v_resetjp_2987_;
}
else
{
lean_dec(v___x_2986_);
v___x_2988_ = lean_box(0);
v_isShared_2989_ = v_isSharedCheck_2994_;
goto v_resetjp_2987_;
}
v_resetjp_2987_:
{
lean_object* v___x_2990_; lean_object* v___x_2992_; 
v___x_2990_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__0));
if (v_isShared_2989_ == 0)
{
lean_ctor_set(v___x_2988_, 0, v___x_2990_);
v___x_2992_ = v___x_2988_;
goto v_reusejp_2991_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2990_);
v___x_2992_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2991_;
}
v_reusejp_2991_:
{
return v___x_2992_;
}
}
}
else
{
lean_object* v_a_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3003_; 
lean_dec(v_mvarId_2967_);
v_a_2996_ = lean_ctor_get(v___x_2984_, 0);
v_isSharedCheck_3003_ = !lean_is_exclusive(v___x_2984_);
if (v_isSharedCheck_3003_ == 0)
{
v___x_2998_ = v___x_2984_;
v_isShared_2999_ = v_isSharedCheck_3003_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_a_2996_);
lean_dec(v___x_2984_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3003_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
lean_object* v___x_3001_; 
if (v_isShared_2999_ == 0)
{
v___x_3001_ = v___x_2998_;
goto v_reusejp_3000_;
}
else
{
lean_object* v_reuseFailAlloc_3002_; 
v_reuseFailAlloc_3002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3002_, 0, v_a_2996_);
v___x_3001_ = v_reuseFailAlloc_3002_;
goto v_reusejp_3000_;
}
v_reusejp_3000_:
{
return v___x_3001_;
}
}
}
}
else
{
lean_object* v_a_3004_; lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3011_; 
lean_dec_ref(v_hne_2980_);
lean_dec(v_eqFVarId_2968_);
lean_dec(v_mvarId_2967_);
v_a_3004_ = lean_ctor_get(v___x_2981_, 0);
v_isSharedCheck_3011_ = !lean_is_exclusive(v___x_2981_);
if (v_isSharedCheck_3011_ == 0)
{
v___x_3006_ = v___x_2981_;
v_isShared_3007_ = v_isSharedCheck_3011_;
goto v_resetjp_3005_;
}
else
{
lean_inc(v_a_3004_);
lean_dec(v___x_2981_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3011_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
lean_object* v___x_3009_; 
if (v_isShared_3007_ == 0)
{
v___x_3009_ = v___x_3006_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v_a_3004_);
v___x_3009_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
return v___x_3009_;
}
}
}
}
v___jp_3012_:
{
lean_object* v___x_3013_; lean_object* v___x_3014_; 
v___x_3013_ = lean_box(0);
v___x_3014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3014_, 0, v___x_3013_);
return v___x_3014_;
}
v___jp_3015_:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3016_ = lean_box(0);
v___x_3017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3017_, 0, v___x_3016_);
return v___x_3017_;
}
v___jp_3021_:
{
lean_object* v___x_3029_; 
lean_inc(v_mvarId_2967_);
v___x_3029_ = l_Lean_MVarId_getType(v_mvarId_2967_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3029_) == 0)
{
lean_object* v_a_3030_; lean_object* v___x_3031_; 
v_a_3030_ = lean_ctor_get(v___x_3029_, 0);
lean_inc_n(v_a_3030_, 2);
lean_dec_ref_known(v___x_3029_, 1);
v___x_3031_ = l_Lean_Meta_getLevel(v_a_3030_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3031_) == 0)
{
lean_object* v_a_3032_; lean_object* v___x_3033_; 
v_a_3032_ = lean_ctor_get(v___x_3031_, 0);
lean_inc(v_a_3032_);
lean_dec_ref_known(v___x_3031_, 1);
lean_inc_ref(v_fst_3023_);
lean_inc_ref(v_fst_3022_);
v___x_3033_ = l_Lean_Meta_mkEq(v_fst_3022_, v_fst_3023_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3033_) == 0)
{
lean_object* v_a_3034_; lean_object* v___x_3035_; 
v_a_3034_ = lean_ctor_get(v___x_3033_, 0);
lean_inc(v_a_3034_);
lean_dec_ref_known(v___x_3033_, 1);
lean_inc(v_a_3030_);
v___x_3035_ = l_Lean_mkArrow(v_a_3034_, v_a_3030_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3035_) == 0)
{
lean_object* v_a_3036_; lean_object* v___x_3037_; 
v_a_3036_ = lean_ctor_get(v___x_3035_, 0);
lean_inc(v_a_3036_);
lean_dec_ref_known(v___x_3035_, 1);
lean_inc(v_mvarId_2967_);
v___x_3037_ = l_Lean_MVarId_getTag(v_mvarId_2967_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3037_) == 0)
{
lean_object* v_a_3038_; lean_object* v___x_3039_; 
v_a_3038_ = lean_ctor_get(v___x_3037_, 0);
lean_inc(v_a_3038_);
lean_dec_ref_known(v___x_3037_, 1);
v___x_3039_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_3036_, v_a_3038_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3039_) == 0)
{
lean_object* v_a_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3057_; uint8_t v_isShared_3058_; uint8_t v_isSharedCheck_3084_; 
v_a_3040_ = lean_ctor_get(v___x_3039_, 0);
lean_inc_n(v_a_3040_, 2);
lean_dec_ref_known(v___x_3039_, 1);
v___x_3041_ = lean_box(0);
v___x_3042_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3042_, 0, v_a_3032_);
lean_ctor_set(v___x_3042_, 1, v___x_3041_);
v___x_3043_ = l_Lean_mkConst(v___x_3020_, v___x_3042_);
v___x_3044_ = l_Lean_mkNatLit(v_snd_3024_);
lean_inc_ref(v_a_2970_);
v___x_3045_ = l_Lean_LocalDecl_toExpr(v_a_2970_);
v___x_3046_ = lean_unsigned_to_nat(6u);
v___x_3047_ = lean_mk_empty_array_with_capacity(v___x_3046_);
v___x_3048_ = lean_array_push(v___x_3047_, v_a_3030_);
v___x_3049_ = lean_array_push(v___x_3048_, v_fst_3022_);
v___x_3050_ = lean_array_push(v___x_3049_, v_fst_3023_);
v___x_3051_ = lean_array_push(v___x_3050_, v___x_3044_);
v___x_3052_ = lean_array_push(v___x_3051_, v___x_3045_);
v___x_3053_ = lean_array_push(v___x_3052_, v_a_3040_);
v___x_3054_ = l_Lean_mkAppN(v___x_3043_, v___x_3053_);
lean_dec_ref(v___x_3053_);
v___x_3055_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_2967_, v___x_3054_, v___y_3026_);
v_isSharedCheck_3084_ = !lean_is_exclusive(v___x_3055_);
if (v_isSharedCheck_3084_ == 0)
{
lean_object* v_unused_3085_; 
v_unused_3085_ = lean_ctor_get(v___x_3055_, 0);
lean_dec(v_unused_3085_);
v___x_3057_ = v___x_3055_;
v_isShared_3058_ = v_isSharedCheck_3084_;
goto v_resetjp_3056_;
}
else
{
lean_dec(v___x_3055_);
v___x_3057_ = lean_box(0);
v_isShared_3058_ = v_isSharedCheck_3084_;
goto v_resetjp_3056_;
}
v_resetjp_3056_:
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = l_Lean_Expr_mvarId_x21(v_a_3040_);
lean_dec(v_a_3040_);
v___x_3060_ = l_Lean_LocalDecl_fvarId(v_a_2970_);
lean_dec_ref(v_a_2970_);
v___x_3061_ = l_Lean_MVarId_tryClear(v___x_3059_, v___x_3060_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
if (lean_ptr_tag(v___x_3061_) == 0)
{
lean_object* v_a_3062_; lean_object* v___x_3064_; uint8_t v_isShared_3065_; uint8_t v_isSharedCheck_3075_; 
v_a_3062_ = lean_ctor_get(v___x_3061_, 0);
v_isSharedCheck_3075_ = !lean_is_exclusive(v___x_3061_);
if (v_isSharedCheck_3075_ == 0)
{
v___x_3064_ = v___x_3061_;
v_isShared_3065_ = v_isSharedCheck_3075_;
goto v_resetjp_3063_;
}
else
{
lean_inc(v_a_3062_);
lean_dec(v___x_3061_);
v___x_3064_ = lean_box(0);
v_isShared_3065_ = v_isSharedCheck_3075_;
goto v_resetjp_3063_;
}
v_resetjp_3063_:
{
lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3069_; 
v___x_3066_ = lean_unsigned_to_nat(1u);
v___x_3067_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3067_, 0, v_a_3062_);
lean_ctor_set(v___x_3067_, 1, v_subst_2971_);
lean_ctor_set(v___x_3067_, 2, v___x_3066_);
if (v_isShared_3058_ == 0)
{
lean_ctor_set_tag(v___x_3057_, 1);
lean_ctor_set(v___x_3057_, 0, v___x_3067_);
v___x_3069_ = v___x_3057_;
goto v_reusejp_3068_;
}
else
{
lean_object* v_reuseFailAlloc_3074_; 
v_reuseFailAlloc_3074_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3074_, 0, v___x_3067_);
v___x_3069_ = v_reuseFailAlloc_3074_;
goto v_reusejp_3068_;
}
v_reusejp_3068_:
{
lean_object* v___x_3070_; lean_object* v___x_3072_; 
v___x_3070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3070_, 0, v___x_3069_);
if (v_isShared_3065_ == 0)
{
lean_ctor_set(v___x_3064_, 0, v___x_3070_);
v___x_3072_ = v___x_3064_;
goto v_reusejp_3071_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_3070_);
v___x_3072_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3071_;
}
v_reusejp_3071_:
{
return v___x_3072_;
}
}
}
}
else
{
lean_object* v_a_3076_; lean_object* v___x_3078_; uint8_t v_isShared_3079_; uint8_t v_isSharedCheck_3083_; 
lean_del_object(v___x_3057_);
lean_dec(v_subst_2971_);
v_a_3076_ = lean_ctor_get(v___x_3061_, 0);
v_isSharedCheck_3083_ = !lean_is_exclusive(v___x_3061_);
if (v_isSharedCheck_3083_ == 0)
{
v___x_3078_ = v___x_3061_;
v_isShared_3079_ = v_isSharedCheck_3083_;
goto v_resetjp_3077_;
}
else
{
lean_inc(v_a_3076_);
lean_dec(v___x_3061_);
v___x_3078_ = lean_box(0);
v_isShared_3079_ = v_isSharedCheck_3083_;
goto v_resetjp_3077_;
}
v_resetjp_3077_:
{
lean_object* v___x_3081_; 
if (v_isShared_3079_ == 0)
{
v___x_3081_ = v___x_3078_;
goto v_reusejp_3080_;
}
else
{
lean_object* v_reuseFailAlloc_3082_; 
v_reuseFailAlloc_3082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3082_, 0, v_a_3076_);
v___x_3081_ = v_reuseFailAlloc_3082_;
goto v_reusejp_3080_;
}
v_reusejp_3080_:
{
return v___x_3081_;
}
}
}
}
}
else
{
lean_object* v_a_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3093_; 
lean_dec(v_a_3032_);
lean_dec(v_a_3030_);
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3086_ = lean_ctor_get(v___x_3039_, 0);
v_isSharedCheck_3093_ = !lean_is_exclusive(v___x_3039_);
if (v_isSharedCheck_3093_ == 0)
{
v___x_3088_ = v___x_3039_;
v_isShared_3089_ = v_isSharedCheck_3093_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_a_3086_);
lean_dec(v___x_3039_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3093_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
lean_object* v___x_3091_; 
if (v_isShared_3089_ == 0)
{
v___x_3091_ = v___x_3088_;
goto v_reusejp_3090_;
}
else
{
lean_object* v_reuseFailAlloc_3092_; 
v_reuseFailAlloc_3092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3092_, 0, v_a_3086_);
v___x_3091_ = v_reuseFailAlloc_3092_;
goto v_reusejp_3090_;
}
v_reusejp_3090_:
{
return v___x_3091_;
}
}
}
}
else
{
lean_object* v_a_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3101_; 
lean_dec(v_a_3036_);
lean_dec(v_a_3032_);
lean_dec(v_a_3030_);
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3094_ = lean_ctor_get(v___x_3037_, 0);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3037_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3096_ = v___x_3037_;
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_a_3094_);
lean_dec(v___x_3037_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3101_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
lean_object* v___x_3099_; 
if (v_isShared_3097_ == 0)
{
v___x_3099_ = v___x_3096_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_a_3094_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
else
{
lean_object* v_a_3102_; lean_object* v___x_3104_; uint8_t v_isShared_3105_; uint8_t v_isSharedCheck_3109_; 
lean_dec(v_a_3032_);
lean_dec(v_a_3030_);
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3102_ = lean_ctor_get(v___x_3035_, 0);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3035_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3104_ = v___x_3035_;
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
else
{
lean_inc(v_a_3102_);
lean_dec(v___x_3035_);
v___x_3104_ = lean_box(0);
v_isShared_3105_ = v_isSharedCheck_3109_;
goto v_resetjp_3103_;
}
v_resetjp_3103_:
{
lean_object* v___x_3107_; 
if (v_isShared_3105_ == 0)
{
v___x_3107_ = v___x_3104_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3108_; 
v_reuseFailAlloc_3108_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3108_, 0, v_a_3102_);
v___x_3107_ = v_reuseFailAlloc_3108_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
return v___x_3107_;
}
}
}
}
else
{
lean_object* v_a_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3117_; 
lean_dec(v_a_3032_);
lean_dec(v_a_3030_);
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3110_ = lean_ctor_get(v___x_3033_, 0);
v_isSharedCheck_3117_ = !lean_is_exclusive(v___x_3033_);
if (v_isSharedCheck_3117_ == 0)
{
v___x_3112_ = v___x_3033_;
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_a_3110_);
lean_dec(v___x_3033_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3115_; 
if (v_isShared_3113_ == 0)
{
v___x_3115_ = v___x_3112_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v_a_3110_);
v___x_3115_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
return v___x_3115_;
}
}
}
}
else
{
lean_object* v_a_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3125_; 
lean_dec(v_a_3030_);
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3118_ = lean_ctor_get(v___x_3031_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v___x_3031_);
if (v_isSharedCheck_3125_ == 0)
{
v___x_3120_ = v___x_3031_;
v_isShared_3121_ = v_isSharedCheck_3125_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_a_3118_);
lean_dec(v___x_3031_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3125_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___x_3123_; 
if (v_isShared_3121_ == 0)
{
v___x_3123_ = v___x_3120_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v_a_3118_);
v___x_3123_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
return v___x_3123_;
}
}
}
}
else
{
lean_object* v_a_3126_; lean_object* v___x_3128_; uint8_t v_isShared_3129_; uint8_t v_isSharedCheck_3133_; 
lean_dec(v_snd_3024_);
lean_dec_ref(v_fst_3023_);
lean_dec_ref(v_fst_3022_);
lean_dec(v_subst_2971_);
lean_dec_ref(v_a_2970_);
lean_dec(v_mvarId_2967_);
v_a_3126_ = lean_ctor_get(v___x_3029_, 0);
v_isSharedCheck_3133_ = !lean_is_exclusive(v___x_3029_);
if (v_isSharedCheck_3133_ == 0)
{
v___x_3128_ = v___x_3029_;
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
else
{
lean_inc(v_a_3126_);
lean_dec(v___x_3029_);
v___x_3128_ = lean_box(0);
v_isShared_3129_ = v_isSharedCheck_3133_;
goto v_resetjp_3127_;
}
v_resetjp_3127_:
{
lean_object* v___x_3131_; 
if (v_isShared_3129_ == 0)
{
v___x_3131_ = v___x_3128_;
goto v_reusejp_3130_;
}
else
{
lean_object* v_reuseFailAlloc_3132_; 
v_reuseFailAlloc_3132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3132_, 0, v_a_3126_);
v___x_3131_ = v_reuseFailAlloc_3132_;
goto v_reusejp_3130_;
}
v_reusejp_3130_:
{
return v___x_3131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___boxed(lean_object* v_mvarId_3290_, lean_object* v_eqFVarId_3291_, lean_object* v___x_3292_, lean_object* v_a_3293_, lean_object* v_subst_3294_, lean_object* v_a_3295_, lean_object* v_b_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
uint8_t v___x_10125__boxed_3302_; lean_object* v_res_3303_; 
v___x_10125__boxed_3302_ = lean_unbox(v___x_3292_);
v_res_3303_ = l_Lean_Meta_unifyEq_x3f___lam__0(v_mvarId_3290_, v_eqFVarId_3291_, v___x_10125__boxed_3302_, v_a_3293_, v_subst_3294_, v_a_3295_, v_b_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
return v_res_3303_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_3307_; lean_object* v___x_3308_; 
v___x_3307_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__1));
v___x_3308_ = l_Lean_stringToMessageData(v___x_3307_);
return v___x_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1(lean_object* v_eqFVarId_3309_, lean_object* v_mvarId_3310_, lean_object* v_subst_3311_, lean_object* v_acyclic_3312_, lean_object* v_caseName_x3f_3313_, uint8_t v_invertBijections_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_){
_start:
{
lean_object* v___x_3320_; 
lean_inc(v_eqFVarId_3309_);
v___x_3320_ = l_Lean_FVarId_getDecl___redArg(v_eqFVarId_3309_, v___y_3315_, v___y_3317_, v___y_3318_);
if (lean_ptr_tag(v___x_3320_) == 0)
{
lean_object* v_a_3321_; lean_object* v___x_3322_; uint8_t v___x_3323_; 
v_a_3321_ = lean_ctor_get(v___x_3320_, 0);
lean_inc(v_a_3321_);
lean_dec_ref_known(v___x_3320_, 1);
v___x_3322_ = l_Lean_LocalDecl_type(v_a_3321_);
v___x_3323_ = l_Lean_Expr_isHEq(v___x_3322_);
if (v___x_3323_ == 0)
{
lean_object* v___x_3324_; lean_object* v___x_3325_; uint8_t v___x_3326_; 
v___x_3324_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__0));
v___x_3325_ = lean_unsigned_to_nat(3u);
v___x_3326_ = l_Lean_Expr_isAppOfArity(v___x_3322_, v___x_3324_, v___x_3325_);
if (v___x_3326_ == 0)
{
lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; 
lean_dec(v_a_3321_);
lean_dec(v_caseName_x3f_3313_);
lean_dec_ref(v_acyclic_3312_);
lean_dec(v_subst_3311_);
lean_dec(v_mvarId_3310_);
lean_dec(v_eqFVarId_3309_);
v___x_3327_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__1___closed__2, &l_Lean_Meta_unifyEq_x3f___lam__1___closed__2_once, _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2);
v___x_3328_ = l_Lean_indentExpr(v___x_3322_);
v___x_3329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3327_);
lean_ctor_set(v___x_3329_, 1, v___x_3328_);
v___x_3330_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_3329_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
return v___x_3330_;
}
else
{
lean_object* v___x_3331_; lean_object* v___f_3332_; lean_object* v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; lean_object* v___x_3336_; lean_object* v___x_3337_; lean_object* v___x_3338_; lean_object* v_a_3339_; lean_object* v___x_3340_; 
v___x_3331_ = lean_box(v___x_3326_);
lean_inc(v_subst_3311_);
lean_inc(v_a_3321_);
lean_inc(v_eqFVarId_3309_);
lean_inc(v_mvarId_3310_);
v___f_3332_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__0___boxed), 12, 5);
lean_closure_set(v___f_3332_, 0, v_mvarId_3310_);
lean_closure_set(v___f_3332_, 1, v_eqFVarId_3309_);
lean_closure_set(v___f_3332_, 2, v___x_3331_);
lean_closure_set(v___f_3332_, 3, v_a_3321_);
lean_closure_set(v___f_3332_, 4, v_subst_3311_);
v___x_3333_ = l_Lean_Expr_appFn_x21(v___x_3322_);
v___x_3334_ = l_Lean_Expr_appFn_x21(v___x_3333_);
v___x_3335_ = l_Lean_Expr_appArg_x21(v___x_3334_);
lean_dec_ref(v___x_3334_);
v___x_3336_ = l_Lean_Expr_appArg_x21(v___x_3333_);
lean_dec_ref(v___x_3333_);
v___x_3337_ = l_Lean_Expr_appArg_x21(v___x_3322_);
lean_dec_ref(v___x_3322_);
lean_inc_ref(v___x_3336_);
v___x_3338_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_3336_, v___y_3316_);
v_a_3339_ = lean_ctor_get(v___x_3338_, 0);
lean_inc(v_a_3339_);
lean_dec_ref(v___x_3338_);
lean_inc_ref(v___x_3337_);
v___x_3340_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_3337_, v___y_3316_);
if (lean_obj_tag(v_a_3339_) == 1)
{
lean_object* v_a_3341_; 
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___f_3332_);
lean_dec(v_caseName_x3f_3313_);
v_a_3341_ = lean_ctor_get(v___x_3340_, 0);
lean_inc(v_a_3341_);
lean_dec_ref(v___x_3340_);
if (lean_obj_tag(v_a_3341_) == 1)
{
lean_object* v_fvarId_3342_; lean_object* v_fvarId_3343_; lean_object* v___x_3344_; 
v_fvarId_3342_ = lean_ctor_get(v_a_3339_, 0);
lean_inc(v_fvarId_3342_);
lean_dec_ref_known(v_a_3339_, 1);
v_fvarId_3343_ = lean_ctor_get(v_a_3341_, 0);
lean_inc(v_fvarId_3343_);
lean_dec_ref_known(v_a_3341_, 1);
v___x_3344_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_3342_, v___y_3315_, v___y_3317_, v___y_3318_);
if (lean_ptr_tag(v___x_3344_) == 0)
{
lean_object* v_a_3345_; lean_object* v___x_3346_; 
v_a_3345_ = lean_ctor_get(v___x_3344_, 0);
lean_inc(v_a_3345_);
lean_dec_ref_known(v___x_3344_, 1);
v___x_3346_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_3343_, v___y_3315_, v___y_3317_, v___y_3318_);
if (lean_ptr_tag(v___x_3346_) == 0)
{
lean_object* v_a_3347_; lean_object* v___x_3348_; lean_object* v___x_3349_; uint8_t v___x_3350_; lean_object* v___x_3351_; 
v_a_3347_ = lean_ctor_get(v___x_3346_, 0);
lean_inc(v_a_3347_);
lean_dec_ref_known(v___x_3346_, 1);
v___x_3348_ = l_Lean_LocalDecl_index(v_a_3345_);
lean_dec(v_a_3345_);
v___x_3349_ = l_Lean_LocalDecl_index(v_a_3347_);
lean_dec(v_a_3347_);
v___x_3350_ = lean_nat_dec_lt(v___x_3348_, v___x_3349_);
lean_dec(v___x_3349_);
lean_dec(v___x_3348_);
v___x_3351_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_3310_, v_eqFVarId_3309_, v_subst_3311_, v_acyclic_3312_, v_a_3321_, v___x_3336_, v___x_3337_, v___x_3350_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v_a_3321_);
return v___x_3351_;
}
else
{
lean_object* v_a_3352_; lean_object* v___x_3354_; uint8_t v_isShared_3355_; uint8_t v_isSharedCheck_3359_; 
lean_dec(v_a_3345_);
lean_dec_ref(v___x_3337_);
lean_dec_ref(v___x_3336_);
lean_dec(v_a_3321_);
lean_dec_ref(v_acyclic_3312_);
lean_dec(v_subst_3311_);
lean_dec(v_mvarId_3310_);
lean_dec(v_eqFVarId_3309_);
v_a_3352_ = lean_ctor_get(v___x_3346_, 0);
v_isSharedCheck_3359_ = !lean_is_exclusive(v___x_3346_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3354_ = v___x_3346_;
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
else
{
lean_inc(v_a_3352_);
lean_dec(v___x_3346_);
v___x_3354_ = lean_box(0);
v_isShared_3355_ = v_isSharedCheck_3359_;
goto v_resetjp_3353_;
}
v_resetjp_3353_:
{
lean_object* v___x_3357_; 
if (v_isShared_3355_ == 0)
{
v___x_3357_ = v___x_3354_;
goto v_reusejp_3356_;
}
else
{
lean_object* v_reuseFailAlloc_3358_; 
v_reuseFailAlloc_3358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3358_, 0, v_a_3352_);
v___x_3357_ = v_reuseFailAlloc_3358_;
goto v_reusejp_3356_;
}
v_reusejp_3356_:
{
return v___x_3357_;
}
}
}
}
else
{
lean_object* v_a_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3367_; 
lean_dec(v_fvarId_3343_);
lean_dec_ref(v___x_3337_);
lean_dec_ref(v___x_3336_);
lean_dec(v_a_3321_);
lean_dec_ref(v_acyclic_3312_);
lean_dec(v_subst_3311_);
lean_dec(v_mvarId_3310_);
lean_dec(v_eqFVarId_3309_);
v_a_3360_ = lean_ctor_get(v___x_3344_, 0);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3344_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3362_ = v___x_3344_;
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_a_3360_);
lean_dec(v___x_3344_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3367_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___x_3365_; 
if (v_isShared_3363_ == 0)
{
v___x_3365_ = v___x_3362_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_a_3360_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
else
{
lean_object* v___x_3368_; 
lean_dec(v_a_3341_);
lean_dec_ref_known(v_a_3339_, 1);
v___x_3368_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_3310_, v_eqFVarId_3309_, v_subst_3311_, v_acyclic_3312_, v_a_3321_, v___x_3336_, v___x_3337_, v___x_3323_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v_a_3321_);
return v___x_3368_;
}
}
else
{
lean_object* v_a_3369_; lean_object* v___x_3371_; uint8_t v_isShared_3372_; uint8_t v_isSharedCheck_3408_; 
v_a_3369_ = lean_ctor_get(v___x_3340_, 0);
v_isSharedCheck_3408_ = !lean_is_exclusive(v___x_3340_);
if (v_isSharedCheck_3408_ == 0)
{
v___x_3371_ = v___x_3340_;
v_isShared_3372_ = v_isSharedCheck_3408_;
goto v_resetjp_3370_;
}
else
{
lean_inc(v_a_3369_);
lean_dec(v___x_3340_);
v___x_3371_ = lean_box(0);
v_isShared_3372_ = v_isSharedCheck_3408_;
goto v_resetjp_3370_;
}
v_resetjp_3370_:
{
if (lean_obj_tag(v_a_3369_) == 1)
{
lean_object* v___x_3373_; 
lean_dec_ref_known(v_a_3369_, 1);
lean_del_object(v___x_3371_);
lean_dec(v_a_3339_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___f_3332_);
lean_dec(v_caseName_x3f_3313_);
v___x_3373_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_3310_, v_eqFVarId_3309_, v_subst_3311_, v_acyclic_3312_, v_a_3321_, v___x_3336_, v___x_3337_, v___x_3326_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v_a_3321_);
return v___x_3373_;
}
else
{
lean_object* v___x_3374_; 
lean_dec_ref(v___x_3337_);
lean_dec_ref(v___x_3336_);
lean_dec_ref(v_acyclic_3312_);
lean_inc(v_a_3369_);
lean_inc(v_a_3339_);
v___x_3374_ = l_Lean_Meta_isExprDefEq(v_a_3339_, v_a_3369_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
if (lean_ptr_tag(v___x_3374_) == 0)
{
lean_object* v_a_3375_; uint8_t v___x_3376_; 
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_a_3375_);
lean_dec_ref_known(v___x_3374_, 1);
v___x_3376_ = lean_unbox(v_a_3375_);
lean_dec(v_a_3375_);
if (v___x_3376_ == 0)
{
lean_object* v___x_3377_; 
lean_del_object(v___x_3371_);
v___x_3377_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_3310_, v_eqFVarId_3309_, v_subst_3311_, v_caseName_x3f_3313_, v_invertBijections_3314_, v_a_3321_, v___x_3335_, v___f_3332_, v_a_3339_, v_a_3369_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
return v___x_3377_;
}
else
{
lean_object* v___x_3378_; 
lean_dec(v_a_3369_);
lean_dec(v_a_3339_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___f_3332_);
lean_dec(v_a_3321_);
lean_dec(v_caseName_x3f_3313_);
v___x_3378_ = l_Lean_MVarId_clear(v_mvarId_3310_, v_eqFVarId_3309_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
if (lean_ptr_tag(v___x_3378_) == 0)
{
lean_object* v_a_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3391_; 
v_a_3379_ = lean_ctor_get(v___x_3378_, 0);
v_isSharedCheck_3391_ = !lean_is_exclusive(v___x_3378_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3381_ = v___x_3378_;
v_isShared_3382_ = v_isSharedCheck_3391_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_a_3379_);
lean_dec(v___x_3378_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3391_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3386_; 
v___x_3383_ = lean_unsigned_to_nat(0u);
v___x_3384_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3384_, 0, v_a_3379_);
lean_ctor_set(v___x_3384_, 1, v_subst_3311_);
lean_ctor_set(v___x_3384_, 2, v___x_3383_);
if (v_isShared_3372_ == 0)
{
lean_ctor_set_tag(v___x_3371_, 1);
lean_ctor_set(v___x_3371_, 0, v___x_3384_);
v___x_3386_ = v___x_3371_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3390_; 
v_reuseFailAlloc_3390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3390_, 0, v___x_3384_);
v___x_3386_ = v_reuseFailAlloc_3390_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
lean_object* v___x_3388_; 
if (v_isShared_3382_ == 0)
{
lean_ctor_set(v___x_3381_, 0, v___x_3386_);
v___x_3388_ = v___x_3381_;
goto v_reusejp_3387_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v___x_3386_);
v___x_3388_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3387_;
}
v_reusejp_3387_:
{
return v___x_3388_;
}
}
}
}
else
{
lean_object* v_a_3392_; lean_object* v___x_3394_; uint8_t v_isShared_3395_; uint8_t v_isSharedCheck_3399_; 
lean_del_object(v___x_3371_);
lean_dec(v_subst_3311_);
v_a_3392_ = lean_ctor_get(v___x_3378_, 0);
v_isSharedCheck_3399_ = !lean_is_exclusive(v___x_3378_);
if (v_isSharedCheck_3399_ == 0)
{
v___x_3394_ = v___x_3378_;
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
else
{
lean_inc(v_a_3392_);
lean_dec(v___x_3378_);
v___x_3394_ = lean_box(0);
v_isShared_3395_ = v_isSharedCheck_3399_;
goto v_resetjp_3393_;
}
v_resetjp_3393_:
{
lean_object* v___x_3397_; 
if (v_isShared_3395_ == 0)
{
v___x_3397_ = v___x_3394_;
goto v_reusejp_3396_;
}
else
{
lean_object* v_reuseFailAlloc_3398_; 
v_reuseFailAlloc_3398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3398_, 0, v_a_3392_);
v___x_3397_ = v_reuseFailAlloc_3398_;
goto v_reusejp_3396_;
}
v_reusejp_3396_:
{
return v___x_3397_;
}
}
}
}
}
else
{
lean_object* v_a_3400_; lean_object* v___x_3402_; uint8_t v_isShared_3403_; uint8_t v_isSharedCheck_3407_; 
lean_del_object(v___x_3371_);
lean_dec(v_a_3369_);
lean_dec(v_a_3339_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___f_3332_);
lean_dec(v_a_3321_);
lean_dec(v_caseName_x3f_3313_);
lean_dec(v_subst_3311_);
lean_dec(v_mvarId_3310_);
lean_dec(v_eqFVarId_3309_);
v_a_3400_ = lean_ctor_get(v___x_3374_, 0);
v_isSharedCheck_3407_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3407_ == 0)
{
v___x_3402_ = v___x_3374_;
v_isShared_3403_ = v_isSharedCheck_3407_;
goto v_resetjp_3401_;
}
else
{
lean_inc(v_a_3400_);
lean_dec(v___x_3374_);
v___x_3402_ = lean_box(0);
v_isShared_3403_ = v_isSharedCheck_3407_;
goto v_resetjp_3401_;
}
v_resetjp_3401_:
{
lean_object* v___x_3405_; 
if (v_isShared_3403_ == 0)
{
v___x_3405_ = v___x_3402_;
goto v_reusejp_3404_;
}
else
{
lean_object* v_reuseFailAlloc_3406_; 
v_reuseFailAlloc_3406_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3406_, 0, v_a_3400_);
v___x_3405_ = v_reuseFailAlloc_3406_;
goto v_reusejp_3404_;
}
v_reusejp_3404_:
{
return v___x_3405_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_3409_; 
lean_dec_ref(v___x_3322_);
lean_dec(v_caseName_x3f_3313_);
lean_dec_ref(v_acyclic_3312_);
lean_dec(v_eqFVarId_3309_);
v___x_3409_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(v_mvarId_3310_, v_a_3321_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_);
lean_dec(v_a_3321_);
if (lean_ptr_tag(v___x_3409_) == 0)
{
lean_object* v_a_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3420_; 
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3412_ = v___x_3409_;
v_isShared_3413_ = v_isSharedCheck_3420_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_a_3410_);
lean_dec(v___x_3409_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3420_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3414_ = lean_unsigned_to_nat(1u);
v___x_3415_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3415_, 0, v_a_3410_);
lean_ctor_set(v___x_3415_, 1, v_subst_3311_);
lean_ctor_set(v___x_3415_, 2, v___x_3414_);
v___x_3416_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3415_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 0, v___x_3416_);
v___x_3418_ = v___x_3412_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3423_; uint8_t v_isShared_3424_; uint8_t v_isSharedCheck_3428_; 
lean_dec(v_subst_3311_);
v_a_3421_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3428_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3428_ == 0)
{
v___x_3423_ = v___x_3409_;
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
else
{
lean_inc(v_a_3421_);
lean_dec(v___x_3409_);
v___x_3423_ = lean_box(0);
v_isShared_3424_ = v_isSharedCheck_3428_;
goto v_resetjp_3422_;
}
v_resetjp_3422_:
{
lean_object* v___x_3426_; 
if (v_isShared_3424_ == 0)
{
v___x_3426_ = v___x_3423_;
goto v_reusejp_3425_;
}
else
{
lean_object* v_reuseFailAlloc_3427_; 
v_reuseFailAlloc_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3427_, 0, v_a_3421_);
v___x_3426_ = v_reuseFailAlloc_3427_;
goto v_reusejp_3425_;
}
v_reusejp_3425_:
{
return v___x_3426_;
}
}
}
}
}
else
{
lean_object* v_a_3429_; lean_object* v___x_3431_; uint8_t v_isShared_3432_; uint8_t v_isSharedCheck_3436_; 
lean_dec(v_caseName_x3f_3313_);
lean_dec_ref(v_acyclic_3312_);
lean_dec(v_subst_3311_);
lean_dec(v_mvarId_3310_);
lean_dec(v_eqFVarId_3309_);
v_a_3429_ = lean_ctor_get(v___x_3320_, 0);
v_isSharedCheck_3436_ = !lean_is_exclusive(v___x_3320_);
if (v_isSharedCheck_3436_ == 0)
{
v___x_3431_ = v___x_3320_;
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
else
{
lean_inc(v_a_3429_);
lean_dec(v___x_3320_);
v___x_3431_ = lean_box(0);
v_isShared_3432_ = v_isSharedCheck_3436_;
goto v_resetjp_3430_;
}
v_resetjp_3430_:
{
lean_object* v___x_3434_; 
if (v_isShared_3432_ == 0)
{
v___x_3434_ = v___x_3431_;
goto v_reusejp_3433_;
}
else
{
lean_object* v_reuseFailAlloc_3435_; 
v_reuseFailAlloc_3435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3435_, 0, v_a_3429_);
v___x_3434_ = v_reuseFailAlloc_3435_;
goto v_reusejp_3433_;
}
v_reusejp_3433_:
{
return v___x_3434_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object* v_eqFVarId_3437_, lean_object* v_mvarId_3438_, lean_object* v_subst_3439_, lean_object* v_acyclic_3440_, lean_object* v_caseName_x3f_3441_, lean_object* v_invertBijections_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
uint8_t v_invertBijections_boxed_3448_; lean_object* v_res_3449_; 
v_invertBijections_boxed_3448_ = lean_unbox(v_invertBijections_3442_);
v_res_3449_ = l_Lean_Meta_unifyEq_x3f___lam__1(v_eqFVarId_3437_, v_mvarId_3438_, v_subst_3439_, v_acyclic_3440_, v_caseName_x3f_3441_, v_invertBijections_boxed_3448_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
return v_res_3449_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f(lean_object* v_mvarId_3450_, lean_object* v_eqFVarId_3451_, lean_object* v_subst_3452_, lean_object* v_acyclic_3453_, lean_object* v_caseName_x3f_3454_, uint8_t v_invertBijections_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_){
_start:
{
lean_object* v___x_3461_; lean_object* v___f_3462_; lean_object* v___x_3463_; 
v___x_3461_ = lean_box(v_invertBijections_3455_);
lean_inc(v_mvarId_3450_);
v___f_3462_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__1___boxed), 11, 6);
lean_closure_set(v___f_3462_, 0, v_eqFVarId_3451_);
lean_closure_set(v___f_3462_, 1, v_mvarId_3450_);
lean_closure_set(v___f_3462_, 2, v_subst_3452_);
lean_closure_set(v___f_3462_, 3, v_acyclic_3453_);
lean_closure_set(v___f_3462_, 4, v_caseName_x3f_3454_);
lean_closure_set(v___f_3462_, 5, v___x_3461_);
v___x_3463_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_3450_, v___f_3462_, v_a_3456_, v_a_3457_, v_a_3458_, v_a_3459_);
return v___x_3463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object* v_mvarId_3464_, lean_object* v_eqFVarId_3465_, lean_object* v_subst_3466_, lean_object* v_acyclic_3467_, lean_object* v_caseName_x3f_3468_, lean_object* v_invertBijections_3469_, lean_object* v_a_3470_, lean_object* v_a_3471_, lean_object* v_a_3472_, lean_object* v_a_3473_, lean_object* v_a_3474_){
_start:
{
uint8_t v_invertBijections_boxed_3475_; lean_object* v_res_3476_; 
v_invertBijections_boxed_3475_ = lean_unbox(v_invertBijections_3469_);
v_res_3476_ = l_Lean_Meta_unifyEq_x3f(v_mvarId_3464_, v_eqFVarId_3465_, v_subst_3466_, v_acyclic_3467_, v_caseName_x3f_3468_, v_invertBijections_boxed_3475_, v_a_3470_, v_a_3471_, v_a_3472_, v_a_3473_);
lean_dec(v_a_3473_);
lean_dec_ref(v_a_3472_);
lean_dec(v_a_3471_);
lean_dec_ref(v_a_3470_);
return v_res_3476_;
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
