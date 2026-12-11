// Lean compiler output
// Module: Lean.Meta.Tactic.UnifyEq
// Imports: public import Lean.Meta.Tactic.Injection import Lean.Meta.LitValues import Lean.Meta.StringLitProof import Init.Data.Nat.Internal.Linear import Init.Data.Char.Basic import Init.Data.Int.Basic import Init.Data.SInt.Basic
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* l_Lean_MVarId_tryClear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nat case `"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(lean_object* v_mvarId_1_, lean_object* v_eqDecl_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v___x_10_; lean_object* v___x_11_; 
v___x_8_ = l_Lean_LocalDecl_fvarId(v_eqDecl_2_);
lean_inc(v___x_8_);
v___x_9_ = l_Lean_mkFVar(v___x_8_);
v___x_10_ = 1;
v___x_11_ = l_Lean_Meta_mkEqOfHEq(v___x_9_, v___x_10_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_obj_tag(v___x_11_) == 0)
{
lean_object* v_a_12_; lean_object* v___x_13_; 
v_a_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc_n(v_a_12_, 2);
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_13_ = lean_infer_type(v_a_12_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_obj_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_15_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_13_, 1);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_15_ = lean_whnf(v_a_14_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_obj_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v___x_17_; lean_object* v___x_18_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_15_, 1);
v___x_17_ = l_Lean_LocalDecl_userName(v_eqDecl_2_);
v___x_18_ = l_Lean_MVarId_assert(v_mvarId_1_, v___x_17_, v_a_16_, v_a_12_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_obj_tag(v___x_18_) == 0)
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
if (lean_obj_tag(v___x_61_) == 0)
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
if (lean_obj_tag(v_a_62_) == 0)
{
lean_object* v___x_66_; 
lean_del_object(v___x_64_);
v___x_66_ = l_Lean_Meta_isOffset_x3f(v_e_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
return v___x_66_;
}
else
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
if (lean_obj_tag(v___x_190_) == 0)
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
if (lean_obj_tag(v___x_193_) == 0)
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
if (lean_obj_tag(v___x_221_) == 0)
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
if (lean_obj_tag(v___x_224_) == 0)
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
if (lean_obj_tag(v___x_259_) == 0)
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
if (lean_obj_tag(v___x_262_) == 0)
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
if (lean_obj_tag(v___x_292_) == 0)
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
if (lean_obj_tag(v___x_300_) == 0)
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
if (lean_obj_tag(v___x_332_) == 0)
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
if (lean_obj_tag(v___x_340_) == 0)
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
if (lean_obj_tag(v___x_372_) == 0)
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
if (lean_obj_tag(v___x_375_) == 0)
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
if (lean_obj_tag(v___x_405_) == 0)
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
if (lean_obj_tag(v___x_408_) == 0)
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
if (lean_obj_tag(v___x_438_) == 0)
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
if (lean_obj_tag(v___x_441_) == 0)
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
if (lean_obj_tag(v___x_471_) == 0)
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
if (lean_obj_tag(v___x_474_) == 0)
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
if (lean_obj_tag(v___x_504_) == 0)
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
if (lean_obj_tag(v___x_507_) == 0)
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
if (lean_obj_tag(v___x_537_) == 0)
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
if (lean_obj_tag(v___x_540_) == 0)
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
if (lean_obj_tag(v___x_570_) == 0)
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
if (lean_obj_tag(v___x_573_) == 0)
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
if (lean_obj_tag(v___x_603_) == 0)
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
if (lean_obj_tag(v___x_609_) == 0)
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
if (lean_obj_tag(v_a_801_) == 9)
{
lean_object* v_a_941_; 
v_a_941_ = lean_ctor_get(v_a_801_, 0);
if (lean_obj_tag(v_a_941_) == 1)
{
lean_inc_ref(v_a_941_);
lean_dec_ref_known(v_a_801_, 1);
if (lean_obj_tag(v_b_802_) == 9)
{
lean_object* v_a_942_; 
v_a_942_ = lean_ctor_get(v_b_802_, 0);
lean_inc_ref(v_a_942_);
lean_dec_ref_known(v_b_802_, 1);
if (lean_obj_tag(v_a_942_) == 1)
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
if (lean_obj_tag(v___x_958_) == 0)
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
if (lean_obj_tag(v___x_822_) == 0)
{
lean_object* v_a_823_; lean_object* v___x_824_; 
v_a_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_a_823_);
lean_dec_ref_known(v___x_822_, 1);
lean_inc_ref(v_b_802_);
v___x_824_ = l_Lean_Meta_normLitValue(v_b_802_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_obj_tag(v___x_824_) == 0)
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
if (lean_obj_tag(v___x_828_) == 0)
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
lean_inc_n(v_val_833_, 2);
lean_dec_ref_known(v_a_829_, 1);
v___x_834_ = lean_st_ref_get(v___y_821_);
v_env_835_ = lean_ctor_get(v___x_834_, 0);
lean_inc_ref(v_env_835_);
lean_dec(v___x_834_);
v___x_836_ = l_Lean_Environment_contains(v_env_835_, v_val_833_, v___x_826_);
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
lean_inc(v___y_821_);
lean_inc_ref(v___y_820_);
lean_inc(v___y_819_);
lean_inc_ref(v___y_818_);
lean_inc_ref(v_a_801_);
v___x_843_ = lean_infer_type(v_a_801_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_obj_tag(v___x_843_) == 0)
{
lean_object* v_a_844_; lean_object* v___x_845_; 
v_a_844_ = lean_ctor_get(v___x_843_, 0);
lean_inc(v_a_844_);
lean_dec_ref_known(v___x_843_, 1);
v___x_845_ = l_Lean_Meta_whnfR(v_a_844_, v___y_818_, v___y_819_, v___y_820_, v___y_821_);
if (lean_obj_tag(v___x_845_) == 0)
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
if (lean_obj_tag(v_a_801_) == 9)
{
lean_object* v_a_905_; 
v_a_905_ = lean_ctor_get(v_a_801_, 0);
lean_inc_ref(v_a_905_);
if (lean_obj_tag(v_a_905_) == 2)
{
lean_dec_ref_known(v_a_801_, 1);
if (lean_obj_tag(v_b_802_) == 9)
{
lean_object* v_a_906_; 
v_a_906_ = lean_ctor_get(v_b_802_, 0);
lean_inc_ref(v_a_906_);
lean_dec_ref_known(v_b_802_, 1);
if (lean_obj_tag(v_a_906_) == 2)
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
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(lean_object* v_x_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Lean_Meta_saveState___redArg(v___y_993_, v___y_995_);
if (lean_obj_tag(v___x_997_) == 0)
{
lean_object* v_a_998_; lean_object* v___x_999_; 
v_a_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v___x_997_, 1);
lean_inc(v___y_995_);
lean_inc_ref(v___y_994_);
lean_inc(v___y_993_);
lean_inc_ref(v___y_992_);
v___x_999_ = lean_apply_5(v_x_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, lean_box(0));
if (lean_obj_tag(v___x_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1002_; uint8_t v_isShared_1003_; uint8_t v_isSharedCheck_1008_; 
lean_dec(v_a_998_);
v_a_1000_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1008_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1008_ == 0)
{
v___x_1002_ = v___x_999_;
v_isShared_1003_ = v_isSharedCheck_1008_;
goto v_resetjp_1001_;
}
else
{
lean_inc(v_a_1000_);
lean_dec(v___x_999_);
v___x_1002_ = lean_box(0);
v_isShared_1003_ = v_isSharedCheck_1008_;
goto v_resetjp_1001_;
}
v_resetjp_1001_:
{
lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1004_, 0, v_a_1000_);
if (v_isShared_1003_ == 0)
{
lean_ctor_set(v___x_1002_, 0, v___x_1004_);
v___x_1006_ = v___x_1002_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1004_);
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
lean_object* v_a_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1039_; 
v_a_1009_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1039_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1039_ == 0)
{
v___x_1011_ = v___x_999_;
v_isShared_1012_ = v_isSharedCheck_1039_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_a_1009_);
lean_dec(v___x_999_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1039_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
uint8_t v___x_1013_; 
v___x_1013_ = l_Lean_Exception_isInterrupt(v_a_1009_);
if (v___x_1013_ == 0)
{
uint8_t v___x_1014_; 
lean_inc(v_a_1009_);
v___x_1014_ = l_Lean_Exception_isRuntime(v_a_1009_);
if (v___x_1014_ == 0)
{
lean_object* v___x_1015_; 
lean_del_object(v___x_1011_);
lean_dec(v_a_1009_);
v___x_1015_ = l_Lean_Meta_SavedState_restore___redArg(v_a_998_, v___y_993_, v___y_995_);
if (lean_obj_tag(v___x_1015_) == 0)
{
lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1023_; 
v_isSharedCheck_1023_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1023_ == 0)
{
lean_object* v_unused_1024_; 
v_unused_1024_ = lean_ctor_get(v___x_1015_, 0);
lean_dec(v_unused_1024_);
v___x_1017_ = v___x_1015_;
v_isShared_1018_ = v_isSharedCheck_1023_;
goto v_resetjp_1016_;
}
else
{
lean_dec(v___x_1015_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1023_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1019_ = lean_box(0);
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 0, v___x_1019_);
v___x_1021_ = v___x_1017_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v___x_1019_);
v___x_1021_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
return v___x_1021_;
}
}
}
else
{
lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1032_; 
v_a_1025_ = lean_ctor_get(v___x_1015_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1015_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1027_ = v___x_1015_;
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_dec(v___x_1015_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1030_; 
if (v_isShared_1028_ == 0)
{
v___x_1030_ = v___x_1027_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_a_1025_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
else
{
lean_object* v___x_1034_; 
lean_dec(v_a_998_);
if (v_isShared_1012_ == 0)
{
v___x_1034_ = v___x_1011_;
goto v_reusejp_1033_;
}
else
{
lean_object* v_reuseFailAlloc_1035_; 
v_reuseFailAlloc_1035_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1035_, 0, v_a_1009_);
v___x_1034_ = v_reuseFailAlloc_1035_;
goto v_reusejp_1033_;
}
v_reusejp_1033_:
{
return v___x_1034_;
}
}
}
else
{
lean_object* v___x_1037_; 
lean_dec(v_a_998_);
if (v_isShared_1012_ == 0)
{
v___x_1037_ = v___x_1011_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1038_; 
v_reuseFailAlloc_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1038_, 0, v_a_1009_);
v___x_1037_ = v_reuseFailAlloc_1038_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
return v___x_1037_;
}
}
}
}
}
else
{
lean_object* v_a_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1047_; 
lean_dec_ref(v_x_991_);
v_a_1040_ = lean_ctor_get(v___x_997_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_997_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_1042_ = v___x_997_;
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_a_1040_);
lean_dec(v___x_997_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1047_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1045_; 
if (v_isShared_1043_ == 0)
{
v___x_1045_ = v___x_1042_;
goto v_reusejp_1044_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_a_1040_);
v___x_1045_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1044_;
}
v_reusejp_1044_:
{
return v___x_1045_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg___boxed(lean_object* v_x_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1048_, v___y_1049_, v___y_1050_, v___y_1051_, v___y_1052_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
lean_dec(v___y_1050_);
lean_dec_ref(v___y_1049_);
return v_res_1054_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(lean_object* v_00_u03b1_1055_, lean_object* v_x_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v_x_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___boxed(lean_object* v_00_u03b1_1063_, lean_object* v_x_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v_res_1070_; 
v_res_1070_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0(v_00_u03b1_1063_, v_x_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
lean_dec(v___y_1068_);
lean_dec_ref(v___y_1067_);
lean_dec(v___y_1066_);
lean_dec_ref(v___y_1065_);
return v_res_1070_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(lean_object* v_msgData_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v___x_1077_; lean_object* v_env_1078_; uint8_t v___x_1079_; lean_object* v_env_1080_; lean_object* v___x_1081_; lean_object* v_toCold_1082_; lean_object* v_mctx_1083_; lean_object* v_lctx_1084_; lean_object* v_options_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1077_ = lean_st_ref_get(v___y_1075_);
v_env_1078_ = lean_ctor_get(v___x_1077_, 0);
lean_inc_ref(v_env_1078_);
lean_dec(v___x_1077_);
v___x_1079_ = 0;
v_env_1080_ = l_Lean_Environment_setRecordingDeps(v_env_1078_, v___x_1079_);
v___x_1081_ = lean_st_ref_get(v___y_1073_);
v_toCold_1082_ = lean_ctor_get(v___y_1074_, 0);
v_mctx_1083_ = lean_ctor_get(v___x_1081_, 0);
lean_inc_ref(v_mctx_1083_);
lean_dec(v___x_1081_);
v_lctx_1084_ = lean_ctor_get(v___y_1072_, 2);
v_options_1085_ = lean_ctor_get(v_toCold_1082_, 2);
lean_inc_ref(v_options_1085_);
lean_inc_ref(v_lctx_1084_);
v___x_1086_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1086_, 0, v_env_1080_);
lean_ctor_set(v___x_1086_, 1, v_mctx_1083_);
lean_ctor_set(v___x_1086_, 2, v_lctx_1084_);
lean_ctor_set(v___x_1086_, 3, v_options_1085_);
v___x_1087_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1086_);
lean_ctor_set(v___x_1087_, 1, v_msgData_1071_);
v___x_1088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
return v___x_1088_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1___boxed(lean_object* v_msgData_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msgData_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(lean_object* v_msg_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_ref_1102_; lean_object* v___x_1103_; lean_object* v_a_1104_; lean_object* v___x_1106_; uint8_t v_isShared_1107_; uint8_t v_isSharedCheck_1112_; 
v_ref_1102_ = lean_ctor_get(v___y_1099_, 2);
v___x_1103_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1_spec__1(v_msg_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v_a_1104_ = lean_ctor_get(v___x_1103_, 0);
v_isSharedCheck_1112_ = !lean_is_exclusive(v___x_1103_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1106_ = v___x_1103_;
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
else
{
lean_inc(v_a_1104_);
lean_dec(v___x_1103_);
v___x_1106_ = lean_box(0);
v_isShared_1107_ = v_isSharedCheck_1112_;
goto v_resetjp_1105_;
}
v_resetjp_1105_:
{
lean_object* v___x_1108_; lean_object* v___x_1110_; 
lean_inc(v_ref_1102_);
v___x_1108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1108_, 0, v_ref_1102_);
lean_ctor_set(v___x_1108_, 1, v_a_1104_);
if (v_isShared_1107_ == 0)
{
lean_ctor_set_tag(v___x_1106_, 1);
lean_ctor_set(v___x_1106_, 0, v___x_1108_);
v___x_1110_ = v___x_1106_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v___x_1108_);
v___x_1110_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
return v___x_1110_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg___boxed(lean_object* v_msg_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
v_res_1119_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
return v_res_1119_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1121_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__0));
v___x_1122_ = l_Lean_stringToMessageData(v___x_1121_);
return v___x_1122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(lean_object* v_mvarId_1123_, lean_object* v_eqFVarId_1124_, lean_object* v_subst_1125_, lean_object* v_acyclic_1126_, lean_object* v_eqDecl_1127_, lean_object* v_a_1128_, lean_object* v_b_1129_, uint8_t v_symm_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
uint8_t v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1136_ = 1;
v___x_1137_ = lean_box(v_symm_1130_);
v___x_1138_ = lean_box(v___x_1136_);
v___x_1139_ = lean_box(v___x_1136_);
lean_inc(v_subst_1125_);
lean_inc(v_eqFVarId_1124_);
lean_inc(v_mvarId_1123_);
v___x_1140_ = lean_alloc_closure((void*)(l_Lean_Meta_substCore___boxed), 11, 6);
lean_closure_set(v___x_1140_, 0, v_mvarId_1123_);
lean_closure_set(v___x_1140_, 1, v_eqFVarId_1124_);
lean_closure_set(v___x_1140_, 2, v___x_1137_);
lean_closure_set(v___x_1140_, 3, v_subst_1125_);
lean_closure_set(v___x_1140_, 4, v___x_1138_);
lean_closure_set(v___x_1140_, 5, v___x_1139_);
v___x_1141_ = l_Lean_observing_x3f___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__0___redArg(v___x_1140_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
if (lean_obj_tag(v___x_1141_) == 0)
{
lean_object* v_a_1142_; lean_object* v___x_1144_; uint8_t v_isShared_1145_; uint8_t v_isSharedCheck_1217_; 
v_a_1142_ = lean_ctor_get(v___x_1141_, 0);
v_isSharedCheck_1217_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1144_ = v___x_1141_;
v_isShared_1145_ = v_isSharedCheck_1217_;
goto v_resetjp_1143_;
}
else
{
lean_inc(v_a_1142_);
lean_dec(v___x_1141_);
v___x_1144_ = lean_box(0);
v_isShared_1145_ = v_isSharedCheck_1217_;
goto v_resetjp_1143_;
}
v_resetjp_1143_:
{
if (lean_obj_tag(v_a_1142_) == 1)
{
lean_object* v_val_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1160_; 
lean_dec_ref(v_b_1129_);
lean_dec_ref(v_a_1128_);
lean_dec_ref(v_acyclic_1126_);
lean_dec(v_subst_1125_);
lean_dec(v_eqFVarId_1124_);
lean_dec(v_mvarId_1123_);
v_val_1146_ = lean_ctor_get(v_a_1142_, 0);
v_isSharedCheck_1160_ = !lean_is_exclusive(v_a_1142_);
if (v_isSharedCheck_1160_ == 0)
{
v___x_1148_ = v_a_1142_;
v_isShared_1149_ = v_isSharedCheck_1160_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_val_1146_);
lean_dec(v_a_1142_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1160_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_fst_1150_; lean_object* v_snd_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1155_; 
v_fst_1150_ = lean_ctor_get(v_val_1146_, 0);
lean_inc(v_fst_1150_);
v_snd_1151_ = lean_ctor_get(v_val_1146_, 1);
lean_inc(v_snd_1151_);
lean_dec(v_val_1146_);
v___x_1152_ = lean_unsigned_to_nat(0u);
v___x_1153_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1153_, 0, v_snd_1151_);
lean_ctor_set(v___x_1153_, 1, v_fst_1150_);
lean_ctor_set(v___x_1153_, 2, v___x_1152_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 0, v___x_1153_);
v___x_1155_ = v___x_1148_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1159_; 
v_reuseFailAlloc_1159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1159_, 0, v___x_1153_);
v___x_1155_ = v_reuseFailAlloc_1159_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
lean_object* v___x_1157_; 
if (v_isShared_1145_ == 0)
{
lean_ctor_set(v___x_1144_, 0, v___x_1155_);
v___x_1157_ = v___x_1144_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v___x_1155_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
}
else
{
lean_object* v___x_1161_; 
lean_del_object(v___x_1144_);
lean_dec(v_a_1142_);
v___x_1161_ = l_Lean_Meta_isExprDefEq(v_a_1128_, v_b_1129_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
if (lean_obj_tag(v___x_1161_) == 0)
{
lean_object* v_a_1162_; uint8_t v___x_1163_; 
v_a_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v___x_1161_, 1);
v___x_1163_ = lean_unbox(v_a_1162_);
lean_dec(v_a_1162_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; lean_object* v___x_1165_; 
lean_dec(v_subst_1125_);
v___x_1164_ = l_Lean_mkFVar(v_eqFVarId_1124_);
lean_inc(v_a_1134_);
lean_inc_ref(v_a_1133_);
lean_inc(v_a_1132_);
lean_inc_ref(v_a_1131_);
v___x_1165_ = lean_apply_7(v_acyclic_1126_, v_mvarId_1123_, v___x_1164_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, lean_box(0));
if (lean_obj_tag(v___x_1165_) == 0)
{
lean_object* v_a_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1180_; 
v_a_1166_ = lean_ctor_get(v___x_1165_, 0);
v_isSharedCheck_1180_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1180_ == 0)
{
v___x_1168_ = v___x_1165_;
v_isShared_1169_ = v_isSharedCheck_1180_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_a_1166_);
lean_dec(v___x_1165_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1180_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
uint8_t v___x_1170_; 
v___x_1170_ = lean_unbox(v_a_1166_);
lean_dec(v_a_1166_);
if (v___x_1170_ == 0)
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
lean_del_object(v___x_1168_);
v___x_1171_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1172_ = l_Lean_LocalDecl_type(v_eqDecl_1127_);
v___x_1173_ = l_Lean_indentExpr(v___x_1172_);
v___x_1174_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1171_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v___x_1175_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1174_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
return v___x_1175_;
}
else
{
lean_object* v___x_1176_; lean_object* v___x_1178_; 
v___x_1176_ = lean_box(0);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 0, v___x_1176_);
v___x_1178_ = v___x_1168_;
goto v_reusejp_1177_;
}
else
{
lean_object* v_reuseFailAlloc_1179_; 
v_reuseFailAlloc_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1179_, 0, v___x_1176_);
v___x_1178_ = v_reuseFailAlloc_1179_;
goto v_reusejp_1177_;
}
v_reusejp_1177_:
{
return v___x_1178_;
}
}
}
}
else
{
lean_object* v_a_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1188_; 
v_a_1181_ = lean_ctor_get(v___x_1165_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1165_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1183_ = v___x_1165_;
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_a_1181_);
lean_dec(v___x_1165_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1188_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___x_1186_; 
if (v_isShared_1184_ == 0)
{
v___x_1186_ = v___x_1183_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v_a_1181_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
else
{
lean_object* v___x_1189_; 
lean_dec_ref(v_acyclic_1126_);
v___x_1189_ = l_Lean_MVarId_clear(v_mvarId_1123_, v_eqFVarId_1124_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_);
if (lean_obj_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1200_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1200_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1194_ = lean_unsigned_to_nat(0u);
v___x_1195_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1195_, 0, v_a_1190_);
lean_ctor_set(v___x_1195_, 1, v_subst_1125_);
lean_ctor_set(v___x_1195_, 2, v___x_1194_);
v___x_1196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1196_, 0, v___x_1195_);
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1196_);
v___x_1198_ = v___x_1192_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1196_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
else
{
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1208_; 
lean_dec(v_subst_1125_);
v_a_1201_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1203_ = v___x_1189_;
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v___x_1189_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
}
else
{
lean_object* v_a_1209_; lean_object* v___x_1211_; uint8_t v_isShared_1212_; uint8_t v_isSharedCheck_1216_; 
lean_dec_ref(v_acyclic_1126_);
lean_dec(v_subst_1125_);
lean_dec(v_eqFVarId_1124_);
lean_dec(v_mvarId_1123_);
v_a_1209_ = lean_ctor_get(v___x_1161_, 0);
v_isSharedCheck_1216_ = !lean_is_exclusive(v___x_1161_);
if (v_isSharedCheck_1216_ == 0)
{
v___x_1211_ = v___x_1161_;
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
else
{
lean_inc(v_a_1209_);
lean_dec(v___x_1161_);
v___x_1211_ = lean_box(0);
v_isShared_1212_ = v_isSharedCheck_1216_;
goto v_resetjp_1210_;
}
v_resetjp_1210_:
{
lean_object* v___x_1214_; 
if (v_isShared_1212_ == 0)
{
v___x_1214_ = v___x_1211_;
goto v_reusejp_1213_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v_a_1209_);
v___x_1214_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1213_;
}
v_reusejp_1213_:
{
return v___x_1214_;
}
}
}
}
}
}
else
{
lean_object* v_a_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1225_; 
lean_dec_ref(v_b_1129_);
lean_dec_ref(v_a_1128_);
lean_dec_ref(v_acyclic_1126_);
lean_dec(v_subst_1125_);
lean_dec(v_eqFVarId_1124_);
lean_dec(v_mvarId_1123_);
v_a_1218_ = lean_ctor_get(v___x_1141_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v___x_1141_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1220_ = v___x_1141_;
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_a_1218_);
lean_dec(v___x_1141_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_a_1218_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___boxed(lean_object* v_mvarId_1226_, lean_object* v_eqFVarId_1227_, lean_object* v_subst_1228_, lean_object* v_acyclic_1229_, lean_object* v_eqDecl_1230_, lean_object* v_a_1231_, lean_object* v_b_1232_, lean_object* v_symm_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_){
_start:
{
uint8_t v_symm_boxed_1239_; lean_object* v_res_1240_; 
v_symm_boxed_1239_ = lean_unbox(v_symm_1233_);
v_res_1240_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_1226_, v_eqFVarId_1227_, v_subst_1228_, v_acyclic_1229_, v_eqDecl_1230_, v_a_1231_, v_b_1232_, v_symm_boxed_1239_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec_ref(v_a_1234_);
lean_dec_ref(v_eqDecl_1230_);
return v_res_1240_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(lean_object* v_00_u03b1_1241_, lean_object* v_msg_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v_msg_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___boxed(lean_object* v_00_u03b1_1249_, lean_object* v_msg_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1(v_00_u03b1_1249_, v_msg_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_);
lean_dec(v___y_1254_);
lean_dec_ref(v___y_1253_);
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1257_, lean_object* v_x_1258_, lean_object* v_x_1259_, lean_object* v_x_1260_){
_start:
{
lean_object* v_ks_1261_; lean_object* v_vs_1262_; lean_object* v___x_1264_; uint8_t v_isShared_1265_; uint8_t v_isSharedCheck_1286_; 
v_ks_1261_ = lean_ctor_get(v_x_1257_, 0);
v_vs_1262_ = lean_ctor_get(v_x_1257_, 1);
v_isSharedCheck_1286_ = !lean_is_exclusive(v_x_1257_);
if (v_isSharedCheck_1286_ == 0)
{
v___x_1264_ = v_x_1257_;
v_isShared_1265_ = v_isSharedCheck_1286_;
goto v_resetjp_1263_;
}
else
{
lean_inc(v_vs_1262_);
lean_inc(v_ks_1261_);
lean_dec(v_x_1257_);
v___x_1264_ = lean_box(0);
v_isShared_1265_ = v_isSharedCheck_1286_;
goto v_resetjp_1263_;
}
v_resetjp_1263_:
{
lean_object* v___x_1266_; uint8_t v___x_1267_; 
v___x_1266_ = lean_array_get_size(v_ks_1261_);
v___x_1267_ = lean_nat_dec_lt(v_x_1258_, v___x_1266_);
if (v___x_1267_ == 0)
{
lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1271_; 
lean_dec(v_x_1258_);
v___x_1268_ = lean_array_push(v_ks_1261_, v_x_1259_);
v___x_1269_ = lean_array_push(v_vs_1262_, v_x_1260_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 1, v___x_1269_);
lean_ctor_set(v___x_1264_, 0, v___x_1268_);
v___x_1271_ = v___x_1264_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v___x_1268_);
lean_ctor_set(v_reuseFailAlloc_1272_, 1, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
else
{
lean_object* v_k_x27_1273_; uint8_t v___x_1274_; 
v_k_x27_1273_ = lean_array_fget_borrowed(v_ks_1261_, v_x_1258_);
v___x_1274_ = l_Lean_instBEqMVarId_beq(v_x_1259_, v_k_x27_1273_);
if (v___x_1274_ == 0)
{
lean_object* v___x_1276_; 
if (v_isShared_1265_ == 0)
{
v___x_1276_ = v___x_1264_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1280_; 
v_reuseFailAlloc_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1280_, 0, v_ks_1261_);
lean_ctor_set(v_reuseFailAlloc_1280_, 1, v_vs_1262_);
v___x_1276_ = v_reuseFailAlloc_1280_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
v___x_1277_ = lean_unsigned_to_nat(1u);
v___x_1278_ = lean_nat_add(v_x_1258_, v___x_1277_);
lean_dec(v_x_1258_);
v_x_1257_ = v___x_1276_;
v_x_1258_ = v___x_1278_;
goto _start;
}
}
else
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1281_ = lean_array_fset(v_ks_1261_, v_x_1258_, v_x_1259_);
v___x_1282_ = lean_array_fset(v_vs_1262_, v_x_1258_, v_x_1260_);
lean_dec(v_x_1258_);
if (v_isShared_1265_ == 0)
{
lean_ctor_set(v___x_1264_, 1, v___x_1282_);
lean_ctor_set(v___x_1264_, 0, v___x_1281_);
v___x_1284_ = v___x_1264_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1285_; 
v_reuseFailAlloc_1285_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1285_, 0, v___x_1281_);
lean_ctor_set(v_reuseFailAlloc_1285_, 1, v___x_1282_);
v___x_1284_ = v_reuseFailAlloc_1285_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
return v___x_1284_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_1287_, lean_object* v_k_1288_, lean_object* v_v_1289_){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1290_ = lean_unsigned_to_nat(0u);
v___x_1291_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_1287_, v___x_1290_, v_k_1288_, v_v_1289_);
return v___x_1291_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1292_; 
v___x_1292_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1292_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1293_, size_t v_x_1294_, size_t v_x_1295_, lean_object* v_x_1296_, lean_object* v_x_1297_){
_start:
{
if (lean_obj_tag(v_x_1293_) == 0)
{
lean_object* v_es_1298_; size_t v___x_1299_; size_t v___x_1300_; lean_object* v_j_1301_; lean_object* v___x_1302_; uint8_t v___x_1303_; 
v_es_1298_ = lean_ctor_get(v_x_1293_, 0);
v___x_1299_ = ((size_t)31ULL);
v___x_1300_ = lean_usize_land(v_x_1294_, v___x_1299_);
v_j_1301_ = lean_usize_to_nat(v___x_1300_);
v___x_1302_ = lean_array_get_size(v_es_1298_);
v___x_1303_ = lean_nat_dec_lt(v_j_1301_, v___x_1302_);
if (v___x_1303_ == 0)
{
lean_dec(v_j_1301_);
lean_dec(v_x_1297_);
lean_dec(v_x_1296_);
return v_x_1293_;
}
else
{
lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1342_; 
lean_inc_ref(v_es_1298_);
v_isSharedCheck_1342_ = !lean_is_exclusive(v_x_1293_);
if (v_isSharedCheck_1342_ == 0)
{
lean_object* v_unused_1343_; 
v_unused_1343_ = lean_ctor_get(v_x_1293_, 0);
lean_dec(v_unused_1343_);
v___x_1305_ = v_x_1293_;
v_isShared_1306_ = v_isSharedCheck_1342_;
goto v_resetjp_1304_;
}
else
{
lean_dec(v_x_1293_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1342_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v_v_1307_; lean_object* v___x_1308_; lean_object* v_xs_x27_1309_; lean_object* v___y_1311_; 
v_v_1307_ = lean_array_fget(v_es_1298_, v_j_1301_);
v___x_1308_ = lean_box(0);
v_xs_x27_1309_ = lean_array_fset(v_es_1298_, v_j_1301_, v___x_1308_);
switch(lean_obj_tag(v_v_1307_))
{
case 0:
{
lean_object* v_key_1316_; lean_object* v_val_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1327_; 
v_key_1316_ = lean_ctor_get(v_v_1307_, 0);
v_val_1317_ = lean_ctor_get(v_v_1307_, 1);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_v_1307_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1319_ = v_v_1307_;
v_isShared_1320_ = v_isSharedCheck_1327_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_val_1317_);
lean_inc(v_key_1316_);
lean_dec(v_v_1307_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1327_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
uint8_t v___x_1321_; 
v___x_1321_ = l_Lean_instBEqMVarId_beq(v_x_1296_, v_key_1316_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
lean_del_object(v___x_1319_);
v___x_1322_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1316_, v_val_1317_, v_x_1296_, v_x_1297_);
v___x_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1322_);
v___y_1311_ = v___x_1323_;
goto v___jp_1310_;
}
else
{
lean_object* v___x_1325_; 
lean_dec(v_val_1317_);
lean_dec(v_key_1316_);
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v_x_1297_);
lean_ctor_set(v___x_1319_, 0, v_x_1296_);
v___x_1325_ = v___x_1319_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_x_1296_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_x_1297_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
v___y_1311_ = v___x_1325_;
goto v___jp_1310_;
}
}
}
}
case 1:
{
lean_object* v_node_1328_; lean_object* v___x_1330_; uint8_t v_isShared_1331_; uint8_t v_isSharedCheck_1340_; 
v_node_1328_ = lean_ctor_get(v_v_1307_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v_v_1307_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1330_ = v_v_1307_;
v_isShared_1331_ = v_isSharedCheck_1340_;
goto v_resetjp_1329_;
}
else
{
lean_inc(v_node_1328_);
lean_dec(v_v_1307_);
v___x_1330_ = lean_box(0);
v_isShared_1331_ = v_isSharedCheck_1340_;
goto v_resetjp_1329_;
}
v_resetjp_1329_:
{
size_t v___x_1332_; size_t v___x_1333_; size_t v___x_1334_; size_t v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1338_; 
v___x_1332_ = ((size_t)5ULL);
v___x_1333_ = lean_usize_shift_right(v_x_1294_, v___x_1332_);
v___x_1334_ = ((size_t)1ULL);
v___x_1335_ = lean_usize_add(v_x_1295_, v___x_1334_);
v___x_1336_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_node_1328_, v___x_1333_, v___x_1335_, v_x_1296_, v_x_1297_);
if (v_isShared_1331_ == 0)
{
lean_ctor_set(v___x_1330_, 0, v___x_1336_);
v___x_1338_ = v___x_1330_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v___x_1336_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
v___y_1311_ = v___x_1338_;
goto v___jp_1310_;
}
}
}
default: 
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v_x_1296_);
lean_ctor_set(v___x_1341_, 1, v_x_1297_);
v___y_1311_ = v___x_1341_;
goto v___jp_1310_;
}
}
v___jp_1310_:
{
lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1312_ = lean_array_fset(v_xs_x27_1309_, v_j_1301_, v___y_1311_);
lean_dec(v_j_1301_);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 0, v___x_1312_);
v___x_1314_ = v___x_1305_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v___x_1312_);
v___x_1314_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
return v___x_1314_;
}
}
}
}
}
else
{
lean_object* v_ks_1344_; lean_object* v_vs_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1363_; 
v_ks_1344_ = lean_ctor_get(v_x_1293_, 0);
v_vs_1345_ = lean_ctor_get(v_x_1293_, 1);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_x_1293_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1347_ = v_x_1293_;
v_isShared_1348_ = v_isSharedCheck_1363_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_vs_1345_);
lean_inc(v_ks_1344_);
lean_dec(v_x_1293_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1363_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v___x_1350_; 
if (v_isShared_1348_ == 0)
{
v___x_1350_ = v___x_1347_;
goto v_reusejp_1349_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_ks_1344_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_vs_1345_);
v___x_1350_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1349_;
}
v_reusejp_1349_:
{
lean_object* v_newNode_1351_; size_t v___x_1352_; uint8_t v___x_1353_; 
v_newNode_1351_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1350_, v_x_1296_, v_x_1297_);
v___x_1352_ = ((size_t)7ULL);
v___x_1353_ = lean_usize_dec_le(v___x_1352_, v_x_1295_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; lean_object* v___x_1355_; uint8_t v___x_1356_; 
v___x_1354_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1351_);
v___x_1355_ = lean_unsigned_to_nat(4u);
v___x_1356_ = lean_nat_dec_lt(v___x_1354_, v___x_1355_);
lean_dec(v___x_1354_);
if (v___x_1356_ == 0)
{
lean_object* v_ks_1357_; lean_object* v_vs_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; 
v_ks_1357_ = lean_ctor_get(v_newNode_1351_, 0);
lean_inc_ref(v_ks_1357_);
v_vs_1358_ = lean_ctor_get(v_newNode_1351_, 1);
lean_inc_ref(v_vs_1358_);
lean_dec_ref(v_newNode_1351_);
v___x_1359_ = lean_unsigned_to_nat(0u);
v___x_1360_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_1361_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1295_, v_ks_1357_, v_vs_1358_, v___x_1359_, v___x_1360_);
lean_dec_ref(v_vs_1358_);
lean_dec_ref(v_ks_1357_);
return v___x_1361_;
}
else
{
return v_newNode_1351_;
}
}
else
{
return v_newNode_1351_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_1364_, lean_object* v_keys_1365_, lean_object* v_vals_1366_, lean_object* v_i_1367_, lean_object* v_entries_1368_){
_start:
{
lean_object* v___x_1369_; uint8_t v___x_1370_; 
v___x_1369_ = lean_array_get_size(v_keys_1365_);
v___x_1370_ = lean_nat_dec_lt(v_i_1367_, v___x_1369_);
if (v___x_1370_ == 0)
{
lean_dec(v_i_1367_);
return v_entries_1368_;
}
else
{
lean_object* v_k_1371_; lean_object* v_v_1372_; uint64_t v___x_1373_; size_t v_h_1374_; size_t v___x_1375_; lean_object* v___x_1376_; size_t v___x_1377_; size_t v___x_1378_; size_t v___x_1379_; size_t v_h_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; 
v_k_1371_ = lean_array_fget_borrowed(v_keys_1365_, v_i_1367_);
v_v_1372_ = lean_array_fget_borrowed(v_vals_1366_, v_i_1367_);
v___x_1373_ = l_Lean_instHashableMVarId_hash(v_k_1371_);
v_h_1374_ = lean_uint64_to_usize(v___x_1373_);
v___x_1375_ = ((size_t)5ULL);
v___x_1376_ = lean_unsigned_to_nat(1u);
v___x_1377_ = ((size_t)1ULL);
v___x_1378_ = lean_usize_sub(v_depth_1364_, v___x_1377_);
v___x_1379_ = lean_usize_mul(v___x_1375_, v___x_1378_);
v_h_1380_ = lean_usize_shift_right(v_h_1374_, v___x_1379_);
v___x_1381_ = lean_nat_add(v_i_1367_, v___x_1376_);
lean_dec(v_i_1367_);
lean_inc(v_v_1372_);
lean_inc(v_k_1371_);
v___x_1382_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_entries_1368_, v_h_1380_, v_depth_1364_, v_k_1371_, v_v_1372_);
v_i_1367_ = v___x_1381_;
v_entries_1368_ = v___x_1382_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_1384_, lean_object* v_keys_1385_, lean_object* v_vals_1386_, lean_object* v_i_1387_, lean_object* v_entries_1388_){
_start:
{
size_t v_depth_boxed_1389_; lean_object* v_res_1390_; 
v_depth_boxed_1389_ = lean_unbox_usize(v_depth_1384_);
lean_dec(v_depth_1384_);
v_res_1390_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_1389_, v_keys_1385_, v_vals_1386_, v_i_1387_, v_entries_1388_);
lean_dec_ref(v_vals_1386_);
lean_dec_ref(v_keys_1385_);
return v_res_1390_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1391_, lean_object* v_x_1392_, lean_object* v_x_1393_, lean_object* v_x_1394_, lean_object* v_x_1395_){
_start:
{
size_t v_x_3385__boxed_1396_; size_t v_x_3386__boxed_1397_; lean_object* v_res_1398_; 
v_x_3385__boxed_1396_ = lean_unbox_usize(v_x_1392_);
lean_dec(v_x_1392_);
v_x_3386__boxed_1397_ = lean_unbox_usize(v_x_1393_);
lean_dec(v_x_1393_);
v_res_1398_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1391_, v_x_3385__boxed_1396_, v_x_3386__boxed_1397_, v_x_1394_, v_x_1395_);
return v_res_1398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(lean_object* v_x_1399_, lean_object* v_x_1400_, lean_object* v_x_1401_){
_start:
{
uint64_t v___x_1402_; size_t v___x_1403_; size_t v___x_1404_; lean_object* v___x_1405_; 
v___x_1402_ = l_Lean_instHashableMVarId_hash(v_x_1400_);
v___x_1403_ = lean_uint64_to_usize(v___x_1402_);
v___x_1404_ = ((size_t)1ULL);
v___x_1405_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1399_, v___x_1403_, v___x_1404_, v_x_1400_, v_x_1401_);
return v___x_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(lean_object* v_mvarId_1406_, lean_object* v_val_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___x_1410_; lean_object* v_mctx_1411_; lean_object* v_cache_1412_; lean_object* v_zetaDeltaFVarIds_1413_; lean_object* v_postponed_1414_; lean_object* v_diag_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1444_; 
v___x_1410_ = lean_st_ref_take(v___y_1408_);
v_mctx_1411_ = lean_ctor_get(v___x_1410_, 0);
v_cache_1412_ = lean_ctor_get(v___x_1410_, 1);
v_zetaDeltaFVarIds_1413_ = lean_ctor_get(v___x_1410_, 2);
v_postponed_1414_ = lean_ctor_get(v___x_1410_, 3);
v_diag_1415_ = lean_ctor_get(v___x_1410_, 4);
v_isSharedCheck_1444_ = !lean_is_exclusive(v___x_1410_);
if (v_isSharedCheck_1444_ == 0)
{
v___x_1417_ = v___x_1410_;
v_isShared_1418_ = v_isSharedCheck_1444_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_diag_1415_);
lean_inc(v_postponed_1414_);
lean_inc(v_zetaDeltaFVarIds_1413_);
lean_inc(v_cache_1412_);
lean_inc(v_mctx_1411_);
lean_dec(v___x_1410_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1444_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v_depth_1419_; lean_object* v_levelAssignDepth_1420_; lean_object* v_lmvarCounter_1421_; lean_object* v_mvarCounter_1422_; lean_object* v_lDecls_1423_; lean_object* v_decls_1424_; lean_object* v_userNames_1425_; lean_object* v_lAssignment_1426_; lean_object* v_eAssignment_1427_; lean_object* v_dAssignment_1428_; lean_object* v_instanceTypedMVars_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1443_; 
v_depth_1419_ = lean_ctor_get(v_mctx_1411_, 0);
v_levelAssignDepth_1420_ = lean_ctor_get(v_mctx_1411_, 1);
v_lmvarCounter_1421_ = lean_ctor_get(v_mctx_1411_, 2);
v_mvarCounter_1422_ = lean_ctor_get(v_mctx_1411_, 3);
v_lDecls_1423_ = lean_ctor_get(v_mctx_1411_, 4);
v_decls_1424_ = lean_ctor_get(v_mctx_1411_, 5);
v_userNames_1425_ = lean_ctor_get(v_mctx_1411_, 6);
v_lAssignment_1426_ = lean_ctor_get(v_mctx_1411_, 7);
v_eAssignment_1427_ = lean_ctor_get(v_mctx_1411_, 8);
v_dAssignment_1428_ = lean_ctor_get(v_mctx_1411_, 9);
v_instanceTypedMVars_1429_ = lean_ctor_get(v_mctx_1411_, 10);
v_isSharedCheck_1443_ = !lean_is_exclusive(v_mctx_1411_);
if (v_isSharedCheck_1443_ == 0)
{
v___x_1431_ = v_mctx_1411_;
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_instanceTypedMVars_1429_);
lean_inc(v_dAssignment_1428_);
lean_inc(v_eAssignment_1427_);
lean_inc(v_lAssignment_1426_);
lean_inc(v_userNames_1425_);
lean_inc(v_decls_1424_);
lean_inc(v_lDecls_1423_);
lean_inc(v_mvarCounter_1422_);
lean_inc(v_lmvarCounter_1421_);
lean_inc(v_levelAssignDepth_1420_);
lean_inc(v_depth_1419_);
lean_dec(v_mctx_1411_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1443_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1436_; 
v___x_1433_ = lean_box(0);
v___x_1434_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_eAssignment_1427_, v_mvarId_1406_, v_val_1407_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 8, v___x_1434_);
v___x_1436_ = v___x_1431_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_depth_1419_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_levelAssignDepth_1420_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v_lmvarCounter_1421_);
lean_ctor_set(v_reuseFailAlloc_1442_, 3, v_mvarCounter_1422_);
lean_ctor_set(v_reuseFailAlloc_1442_, 4, v_lDecls_1423_);
lean_ctor_set(v_reuseFailAlloc_1442_, 5, v_decls_1424_);
lean_ctor_set(v_reuseFailAlloc_1442_, 6, v_userNames_1425_);
lean_ctor_set(v_reuseFailAlloc_1442_, 7, v_lAssignment_1426_);
lean_ctor_set(v_reuseFailAlloc_1442_, 8, v___x_1434_);
lean_ctor_set(v_reuseFailAlloc_1442_, 9, v_dAssignment_1428_);
lean_ctor_set(v_reuseFailAlloc_1442_, 10, v_instanceTypedMVars_1429_);
v___x_1436_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
lean_object* v___x_1438_; 
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 0, v___x_1436_);
v___x_1438_ = v___x_1417_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_cache_1412_);
lean_ctor_set(v_reuseFailAlloc_1441_, 2, v_zetaDeltaFVarIds_1413_);
lean_ctor_set(v_reuseFailAlloc_1441_, 3, v_postponed_1414_);
lean_ctor_set(v_reuseFailAlloc_1441_, 4, v_diag_1415_);
v___x_1438_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = lean_st_ref_put(v___y_1408_, v___x_1438_);
v___x_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1433_);
return v___x_1440_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg___boxed(lean_object* v_mvarId_1445_, lean_object* v_val_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
lean_object* v_res_1449_; 
v_res_1449_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1445_, v_val_1446_, v___y_1447_);
lean_dec(v___y_1447_);
return v_res_1449_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1(void){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__0));
v___x_1452_ = l_Lean_stringToMessageData(v___x_1451_);
return v___x_1452_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = ((lean_object*)(l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__2));
v___x_1455_ = l_Lean_stringToMessageData(v___x_1454_);
return v___x_1455_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(lean_object* v_mvarId_1456_, lean_object* v_eqFVarId_1457_, lean_object* v_subst_1458_, lean_object* v_caseName_x3f_1459_, lean_object* v_eqDecl_1460_, lean_object* v_injectionOffset_x3f_1461_, lean_object* v_a_1462_, lean_object* v_b_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_){
_start:
{
lean_object* v___y_1470_; lean_object* v___y_1471_; uint8_t v_a_1515_; lean_object* v___x_1555_; 
lean_inc_ref(v_b_1463_);
lean_inc_ref(v_a_1462_);
v___x_1555_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_mkLitNeProof_x3f(v_a_1462_, v_b_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1555_) == 0)
{
lean_object* v_a_1556_; 
v_a_1556_ = lean_ctor_get(v___x_1555_, 0);
lean_inc(v_a_1556_);
lean_dec_ref_known(v___x_1555_, 1);
if (lean_obj_tag(v_a_1556_) == 1)
{
lean_object* v_val_1557_; lean_object* v___x_1558_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec_ref(v_injectionOffset_x3f_1461_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
v_val_1557_ = lean_ctor_get(v_a_1556_, 0);
lean_inc(v_val_1557_);
lean_dec_ref_known(v_a_1556_, 1);
lean_inc(v_mvarId_1456_);
v___x_1558_ = l_Lean_MVarId_getType(v_mvarId_1456_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v___x_1560_ = l_Lean_mkFVar(v_eqFVarId_1457_);
v___x_1561_ = l_Lean_Meta_mkAbsurd(v_a_1559_, v___x_1560_, v_val_1557_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1561_) == 0)
{
lean_object* v_a_1562_; lean_object* v___x_1563_; lean_object* v___x_1565_; uint8_t v_isShared_1566_; uint8_t v_isSharedCheck_1571_; 
v_a_1562_ = lean_ctor_get(v___x_1561_, 0);
lean_inc(v_a_1562_);
lean_dec_ref_known(v___x_1561_, 1);
v___x_1563_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1456_, v_a_1562_, v_a_1465_);
v_isSharedCheck_1571_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1571_ == 0)
{
lean_object* v_unused_1572_; 
v_unused_1572_ = lean_ctor_get(v___x_1563_, 0);
lean_dec(v_unused_1572_);
v___x_1565_ = v___x_1563_;
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
else
{
lean_dec(v___x_1563_);
v___x_1565_ = lean_box(0);
v_isShared_1566_ = v_isSharedCheck_1571_;
goto v_resetjp_1564_;
}
v_resetjp_1564_:
{
lean_object* v___x_1567_; lean_object* v___x_1569_; 
v___x_1567_ = lean_box(0);
if (v_isShared_1566_ == 0)
{
lean_ctor_set(v___x_1565_, 0, v___x_1567_);
v___x_1569_ = v___x_1565_;
goto v_reusejp_1568_;
}
else
{
lean_object* v_reuseFailAlloc_1570_; 
v_reuseFailAlloc_1570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1570_, 0, v___x_1567_);
v___x_1569_ = v_reuseFailAlloc_1570_;
goto v_reusejp_1568_;
}
v_reusejp_1568_:
{
return v___x_1569_;
}
}
}
else
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
lean_dec(v_mvarId_1456_);
v_a_1573_ = lean_ctor_get(v___x_1561_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1561_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1575_ = v___x_1561_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1561_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_a_1573_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
}
else
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1588_; 
lean_dec(v_val_1557_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1581_ = lean_ctor_get(v___x_1558_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1558_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1583_ = v___x_1558_;
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1558_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1581_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
}
else
{
lean_object* v___x_1589_; 
lean_dec(v_a_1556_);
lean_inc(v_a_1467_);
lean_inc_ref(v_a_1466_);
lean_inc(v_a_1465_);
lean_inc_ref(v_a_1464_);
lean_inc_ref(v_b_1463_);
lean_inc_ref(v_a_1462_);
v___x_1589_ = lean_apply_7(v_injectionOffset_x3f_1461_, v_a_1462_, v_b_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, lean_box(0));
if (lean_obj_tag(v___x_1589_) == 0)
{
lean_object* v_a_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1647_; 
v_a_1590_ = lean_ctor_get(v___x_1589_, 0);
v_isSharedCheck_1647_ = !lean_is_exclusive(v___x_1589_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1592_ = v___x_1589_;
v_isShared_1593_ = v_isSharedCheck_1647_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_a_1590_);
lean_dec(v___x_1589_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1647_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
if (lean_obj_tag(v_a_1590_) == 1)
{
lean_object* v_val_1594_; lean_object* v___x_1596_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_val_1594_ = lean_ctor_get(v_a_1590_, 0);
lean_inc(v_val_1594_);
lean_dec_ref_known(v_a_1590_, 1);
if (v_isShared_1593_ == 0)
{
lean_ctor_set(v___x_1592_, 0, v_val_1594_);
v___x_1596_ = v___x_1592_;
goto v_reusejp_1595_;
}
else
{
lean_object* v_reuseFailAlloc_1597_; 
v_reuseFailAlloc_1597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1597_, 0, v_val_1594_);
v___x_1596_ = v_reuseFailAlloc_1597_;
goto v_reusejp_1595_;
}
v_reusejp_1595_:
{
return v___x_1596_;
}
}
else
{
lean_object* v___x_1598_; 
lean_del_object(v___x_1592_);
lean_dec(v_a_1590_);
lean_inc_ref(v_a_1462_);
v___x_1598_ = l_Lean_Meta_isConstructorApp(v_a_1462_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1598_) == 0)
{
lean_object* v_a_1599_; uint8_t v___x_1600_; 
v_a_1599_ = lean_ctor_get(v___x_1598_, 0);
lean_inc(v_a_1599_);
lean_dec_ref_known(v___x_1598_, 1);
v___x_1600_ = lean_unbox(v_a_1599_);
if (v___x_1600_ == 0)
{
uint8_t v___x_1601_; 
v___x_1601_ = lean_unbox(v_a_1599_);
lean_dec(v_a_1599_);
v_a_1515_ = v___x_1601_;
goto v___jp_1514_;
}
else
{
lean_object* v___x_1602_; 
lean_dec(v_a_1599_);
lean_inc_ref(v_b_1463_);
v___x_1602_ = l_Lean_Meta_isConstructorApp(v_b_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; uint8_t v___x_1604_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v___x_1604_ = lean_unbox(v_a_1603_);
if (v___x_1604_ == 0)
{
uint8_t v___x_1605_; 
v___x_1605_ = lean_unbox(v_a_1603_);
lean_dec(v_a_1603_);
v_a_1515_ = v___x_1605_;
goto v___jp_1514_;
}
else
{
lean_object* v___x_1606_; 
lean_dec(v_a_1603_);
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
v___x_1606_ = l_Lean_Meta_injectionCore(v_mvarId_1456_, v_eqFVarId_1457_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1606_) == 0)
{
lean_object* v_a_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1622_; 
v_a_1607_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1622_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1622_ == 0)
{
v___x_1609_ = v___x_1606_;
v_isShared_1610_ = v_isSharedCheck_1622_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_a_1607_);
lean_dec(v___x_1606_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1622_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
if (lean_obj_tag(v_a_1607_) == 0)
{
lean_object* v___x_1611_; lean_object* v___x_1613_; 
lean_dec(v_subst_1458_);
v___x_1611_ = lean_box(0);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1611_);
v___x_1613_ = v___x_1609_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v___x_1611_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
else
{
lean_object* v_mvarId_1615_; lean_object* v_numNewEqs_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1620_; 
v_mvarId_1615_ = lean_ctor_get(v_a_1607_, 0);
lean_inc(v_mvarId_1615_);
v_numNewEqs_1616_ = lean_ctor_get(v_a_1607_, 1);
lean_inc(v_numNewEqs_1616_);
lean_dec_ref_known(v_a_1607_, 2);
v___x_1617_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1617_, 0, v_mvarId_1615_);
lean_ctor_set(v___x_1617_, 1, v_subst_1458_);
lean_ctor_set(v___x_1617_, 2, v_numNewEqs_1616_);
v___x_1618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1617_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1618_);
v___x_1620_ = v___x_1609_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v___x_1618_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
}
}
else
{
lean_object* v_a_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1630_; 
lean_dec(v_subst_1458_);
v_a_1623_ = lean_ctor_get(v___x_1606_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1606_);
if (v_isSharedCheck_1630_ == 0)
{
v___x_1625_ = v___x_1606_;
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_a_1623_);
lean_dec(v___x_1606_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1630_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1628_; 
if (v_isShared_1626_ == 0)
{
v___x_1628_ = v___x_1625_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_a_1623_);
v___x_1628_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
return v___x_1628_;
}
}
}
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; uint8_t v_isShared_1634_; uint8_t v_isSharedCheck_1638_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1631_ = lean_ctor_get(v___x_1602_, 0);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1633_ = v___x_1602_;
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
else
{
lean_inc(v_a_1631_);
lean_dec(v___x_1602_);
v___x_1633_ = lean_box(0);
v_isShared_1634_ = v_isSharedCheck_1638_;
goto v_resetjp_1632_;
}
v_resetjp_1632_:
{
lean_object* v___x_1636_; 
if (v_isShared_1634_ == 0)
{
v___x_1636_ = v___x_1633_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1637_; 
v_reuseFailAlloc_1637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1637_, 0, v_a_1631_);
v___x_1636_ = v_reuseFailAlloc_1637_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
return v___x_1636_;
}
}
}
}
}
else
{
lean_object* v_a_1639_; lean_object* v___x_1641_; uint8_t v_isShared_1642_; uint8_t v_isSharedCheck_1646_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1639_ = lean_ctor_get(v___x_1598_, 0);
v_isSharedCheck_1646_ = !lean_is_exclusive(v___x_1598_);
if (v_isSharedCheck_1646_ == 0)
{
v___x_1641_ = v___x_1598_;
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
else
{
lean_inc(v_a_1639_);
lean_dec(v___x_1598_);
v___x_1641_ = lean_box(0);
v_isShared_1642_ = v_isSharedCheck_1646_;
goto v_resetjp_1640_;
}
v_resetjp_1640_:
{
lean_object* v___x_1644_; 
if (v_isShared_1642_ == 0)
{
v___x_1644_ = v___x_1641_;
goto v_reusejp_1643_;
}
else
{
lean_object* v_reuseFailAlloc_1645_; 
v_reuseFailAlloc_1645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1645_, 0, v_a_1639_);
v___x_1644_ = v_reuseFailAlloc_1645_;
goto v_reusejp_1643_;
}
v_reusejp_1643_:
{
return v___x_1644_;
}
}
}
}
}
}
else
{
lean_object* v_a_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1648_ = lean_ctor_get(v___x_1589_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1589_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1650_ = v___x_1589_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_inc(v_a_1648_);
lean_dec(v___x_1589_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1648_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
}
else
{
lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1663_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec_ref(v_injectionOffset_x3f_1461_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1656_ = lean_ctor_get(v___x_1555_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1555_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1658_ = v___x_1555_;
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_dec(v___x_1555_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1661_; 
if (v_isShared_1659_ == 0)
{
v___x_1661_ = v___x_1658_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_a_1656_);
v___x_1661_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
return v___x_1661_;
}
}
}
v___jp_1469_:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
lean_inc(v_eqFVarId_1457_);
v___x_1472_ = l_Lean_mkFVar(v_eqFVarId_1457_);
v___x_1473_ = l_Lean_Meta_mkEq(v___y_1470_, v___y_1471_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1473_) == 0)
{
lean_object* v_a_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; 
v_a_1474_ = lean_ctor_get(v___x_1473_, 0);
lean_inc(v_a_1474_);
lean_dec_ref_known(v___x_1473_, 1);
v___x_1475_ = l_Lean_LocalDecl_userName(v_eqDecl_1460_);
v___x_1476_ = l_Lean_MVarId_assert(v_mvarId_1456_, v___x_1475_, v_a_1474_, v___x_1472_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1476_) == 0)
{
lean_object* v_a_1477_; lean_object* v___x_1478_; 
v_a_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v___x_1476_, 1);
v___x_1478_ = l_Lean_MVarId_clear(v_a_1477_, v_eqFVarId_1457_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1478_) == 0)
{
lean_object* v_a_1479_; lean_object* v___x_1481_; uint8_t v_isShared_1482_; uint8_t v_isSharedCheck_1489_; 
v_a_1479_ = lean_ctor_get(v___x_1478_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1478_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1481_ = v___x_1478_;
v_isShared_1482_ = v_isSharedCheck_1489_;
goto v_resetjp_1480_;
}
else
{
lean_inc(v_a_1479_);
lean_dec(v___x_1478_);
v___x_1481_ = lean_box(0);
v_isShared_1482_ = v_isSharedCheck_1489_;
goto v_resetjp_1480_;
}
v_resetjp_1480_:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; 
v___x_1483_ = lean_unsigned_to_nat(1u);
v___x_1484_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1484_, 0, v_a_1479_);
lean_ctor_set(v___x_1484_, 1, v_subst_1458_);
lean_ctor_set(v___x_1484_, 2, v___x_1483_);
v___x_1485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
if (v_isShared_1482_ == 0)
{
lean_ctor_set(v___x_1481_, 0, v___x_1485_);
v___x_1487_ = v___x_1481_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1485_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
else
{
lean_object* v_a_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1497_; 
lean_dec(v_subst_1458_);
v_a_1490_ = lean_ctor_get(v___x_1478_, 0);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1478_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1492_ = v___x_1478_;
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_a_1490_);
lean_dec(v___x_1478_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1497_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1495_; 
if (v_isShared_1493_ == 0)
{
v___x_1495_ = v___x_1492_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v_a_1490_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
}
else
{
lean_object* v_a_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1505_; 
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
v_a_1498_ = lean_ctor_get(v___x_1476_, 0);
v_isSharedCheck_1505_ = !lean_is_exclusive(v___x_1476_);
if (v_isSharedCheck_1505_ == 0)
{
v___x_1500_ = v___x_1476_;
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_a_1498_);
lean_dec(v___x_1476_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1505_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1503_; 
if (v_isShared_1501_ == 0)
{
v___x_1503_ = v___x_1500_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v_a_1498_);
v___x_1503_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
return v___x_1503_;
}
}
}
}
else
{
lean_object* v_a_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1513_; 
lean_dec_ref(v___x_1472_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1506_ = lean_ctor_get(v___x_1473_, 0);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1473_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1508_ = v___x_1473_;
v_isShared_1509_ = v_isSharedCheck_1513_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_a_1506_);
lean_dec(v___x_1473_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1513_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1511_; 
if (v_isShared_1509_ == 0)
{
v___x_1511_ = v___x_1508_;
goto v_reusejp_1510_;
}
else
{
lean_object* v_reuseFailAlloc_1512_; 
v_reuseFailAlloc_1512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1512_, 0, v_a_1506_);
v___x_1511_ = v_reuseFailAlloc_1512_;
goto v_reusejp_1510_;
}
v_reusejp_1510_:
{
return v___x_1511_;
}
}
}
}
v___jp_1514_:
{
lean_object* v___x_1516_; 
lean_inc(v_a_1467_);
lean_inc_ref(v_a_1466_);
lean_inc(v_a_1465_);
lean_inc_ref(v_a_1464_);
lean_inc_ref(v_a_1462_);
v___x_1516_ = lean_whnf(v_a_1462_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; lean_object* v___x_1518_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
lean_inc(v_a_1467_);
lean_inc_ref(v_a_1466_);
lean_inc(v_a_1465_);
lean_inc_ref(v_a_1464_);
lean_inc_ref(v_b_1463_);
v___x_1518_ = lean_whnf(v_b_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
if (lean_obj_tag(v___x_1518_) == 0)
{
lean_object* v_a_1519_; uint8_t v___x_1520_; 
v_a_1519_ = lean_ctor_get(v___x_1518_, 0);
lean_inc(v_a_1519_);
lean_dec_ref_known(v___x_1518_, 1);
v___x_1520_ = lean_expr_eqv(v_a_1517_, v_a_1462_);
lean_dec_ref(v_a_1462_);
if (v___x_1520_ == 0)
{
lean_dec_ref(v_b_1463_);
lean_dec(v_caseName_x3f_1459_);
v___y_1470_ = v_a_1517_;
v___y_1471_ = v_a_1519_;
goto v___jp_1469_;
}
else
{
if (v_a_1515_ == 0)
{
uint8_t v___x_1521_; 
v___x_1521_ = lean_expr_eqv(v_a_1519_, v_b_1463_);
lean_dec_ref(v_b_1463_);
if (v___x_1521_ == 0)
{
lean_dec(v_caseName_x3f_1459_);
v___y_1470_ = v_a_1517_;
v___y_1471_ = v_a_1519_;
goto v___jp_1469_;
}
else
{
lean_dec(v_a_1519_);
lean_dec(v_a_1517_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
if (lean_obj_tag(v_caseName_x3f_1459_) == 0)
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; 
v___x_1522_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1523_ = l_Lean_LocalDecl_type(v_eqDecl_1460_);
v___x_1524_ = l_Lean_indentExpr(v___x_1523_);
v___x_1525_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1522_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
v___x_1526_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1525_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
return v___x_1526_;
}
else
{
lean_object* v_val_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v_val_1527_ = lean_ctor_get(v_caseName_x3f_1459_, 0);
lean_inc(v_val_1527_);
lean_dec_ref_known(v_caseName_x3f_1459_, 1);
v___x_1528_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq___closed__1);
v___x_1529_ = l_Lean_LocalDecl_type(v_eqDecl_1460_);
v___x_1530_ = l_Lean_indentExpr(v___x_1529_);
v___x_1531_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1528_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
v___x_1532_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__1);
v___x_1533_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = l_Lean_MessageData_ofConstName(v_val_1527_, v_a_1515_);
v___x_1535_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = lean_obj_once(&l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3, &l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3_once, _init_l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___closed__3);
v___x_1537_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1535_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
v___x_1538_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_1537_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
return v___x_1538_;
}
}
}
else
{
lean_dec_ref(v_b_1463_);
lean_dec(v_caseName_x3f_1459_);
v___y_1470_ = v_a_1517_;
v___y_1471_ = v_a_1519_;
goto v___jp_1469_;
}
}
}
else
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_dec(v_a_1517_);
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1539_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1518_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1518_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
else
{
lean_object* v_a_1547_; lean_object* v___x_1549_; uint8_t v_isShared_1550_; uint8_t v_isSharedCheck_1554_; 
lean_dec_ref(v_b_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_caseName_x3f_1459_);
lean_dec(v_subst_1458_);
lean_dec(v_eqFVarId_1457_);
lean_dec(v_mvarId_1456_);
v_a_1547_ = lean_ctor_get(v___x_1516_, 0);
v_isSharedCheck_1554_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1554_ == 0)
{
v___x_1549_ = v___x_1516_;
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
else
{
lean_inc(v_a_1547_);
lean_dec(v___x_1516_);
v___x_1549_ = lean_box(0);
v_isShared_1550_ = v_isSharedCheck_1554_;
goto v_resetjp_1548_;
}
v_resetjp_1548_:
{
lean_object* v___x_1552_; 
if (v_isShared_1550_ == 0)
{
v___x_1552_ = v___x_1549_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1553_; 
v_reuseFailAlloc_1553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1553_, 0, v_a_1547_);
v___x_1552_ = v_reuseFailAlloc_1553_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
return v___x_1552_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection___boxed(lean_object* v_mvarId_1664_, lean_object* v_eqFVarId_1665_, lean_object* v_subst_1666_, lean_object* v_caseName_x3f_1667_, lean_object* v_eqDecl_1668_, lean_object* v_injectionOffset_x3f_1669_, lean_object* v_a_1670_, lean_object* v_b_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_1664_, v_eqFVarId_1665_, v_subst_1666_, v_caseName_x3f_1667_, v_eqDecl_1668_, v_injectionOffset_x3f_1669_, v_a_1670_, v_b_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_);
lean_dec(v_a_1675_);
lean_dec_ref(v_a_1674_);
lean_dec(v_a_1673_);
lean_dec_ref(v_a_1672_);
lean_dec_ref(v_eqDecl_1668_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(lean_object* v_mvarId_1678_, lean_object* v_val_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1678_, v_val_1679_, v___y_1681_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___boxed(lean_object* v_mvarId_1686_, lean_object* v_val_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
lean_object* v_res_1693_; 
v_res_1693_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0(v_mvarId_1686_, v_val_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
return v_res_1693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0(lean_object* v_00_u03b2_1694_, lean_object* v_x_1695_, lean_object* v_x_1696_, lean_object* v_x_1697_){
_start:
{
lean_object* v___x_1698_; 
v___x_1698_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0___redArg(v_x_1695_, v_x_1696_, v_x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1699_, lean_object* v_x_1700_, size_t v_x_1701_, size_t v_x_1702_, lean_object* v_x_1703_, lean_object* v_x_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___redArg(v_x_1700_, v_x_1701_, v_x_1702_, v_x_1703_, v_x_1704_);
return v___x_1705_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1706_, lean_object* v_x_1707_, lean_object* v_x_1708_, lean_object* v_x_1709_, lean_object* v_x_1710_, lean_object* v_x_1711_){
_start:
{
size_t v_x_4039__boxed_1712_; size_t v_x_4040__boxed_1713_; lean_object* v_res_1714_; 
v_x_4039__boxed_1712_ = lean_unbox_usize(v_x_1708_);
lean_dec(v_x_1708_);
v_x_4040__boxed_1713_ = lean_unbox_usize(v_x_1709_);
lean_dec(v_x_1709_);
v_res_1714_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1(v_00_u03b2_1706_, v_x_1707_, v_x_4039__boxed_1712_, v_x_4040__boxed_1713_, v_x_1710_, v_x_1711_);
return v_res_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1715_, lean_object* v_n_1716_, lean_object* v_k_1717_, lean_object* v_v_1718_){
_start:
{
lean_object* v___x_1719_; 
v___x_1719_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2___redArg(v_n_1716_, v_k_1717_, v_v_1718_);
return v___x_1719_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1720_, size_t v_depth_1721_, lean_object* v_keys_1722_, lean_object* v_vals_1723_, lean_object* v_heq_1724_, lean_object* v_i_1725_, lean_object* v_entries_1726_){
_start:
{
lean_object* v___x_1727_; 
v___x_1727_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_1721_, v_keys_1722_, v_vals_1723_, v_i_1725_, v_entries_1726_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1728_, lean_object* v_depth_1729_, lean_object* v_keys_1730_, lean_object* v_vals_1731_, lean_object* v_heq_1732_, lean_object* v_i_1733_, lean_object* v_entries_1734_){
_start:
{
size_t v_depth_boxed_1735_; lean_object* v_res_1736_; 
v_depth_boxed_1735_ = lean_unbox_usize(v_depth_1729_);
lean_dec(v_depth_1729_);
v_res_1736_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1728_, v_depth_boxed_1735_, v_keys_1730_, v_vals_1731_, v_heq_1732_, v_i_1733_, v_entries_1734_);
lean_dec_ref(v_vals_1731_);
lean_dec_ref(v_keys_1730_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1737_, lean_object* v_x_1738_, lean_object* v_x_1739_, lean_object* v_x_1740_, lean_object* v_x_1741_){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_1738_, v_x_1739_, v_x_1740_, v_x_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(lean_object* v_x_1743_, lean_object* v_x_1744_){
_start:
{
if (lean_obj_tag(v_x_1743_) == 0)
{
if (lean_obj_tag(v_x_1744_) == 0)
{
uint8_t v___x_1745_; 
v___x_1745_ = 1;
return v___x_1745_;
}
else
{
uint8_t v___x_1746_; 
v___x_1746_ = 0;
return v___x_1746_;
}
}
else
{
if (lean_obj_tag(v_x_1744_) == 0)
{
uint8_t v___x_1747_; 
v___x_1747_ = 0;
return v___x_1747_;
}
else
{
lean_object* v_val_1748_; lean_object* v_val_1749_; uint8_t v___x_1750_; 
v_val_1748_ = lean_ctor_get(v_x_1743_, 0);
v_val_1749_ = lean_ctor_get(v_x_1744_, 0);
v___x_1750_ = lean_nat_dec_eq(v_val_1748_, v_val_1749_);
return v___x_1750_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0___boxed(lean_object* v_x_1751_, lean_object* v_x_1752_){
_start:
{
uint8_t v_res_1753_; lean_object* v_r_1754_; 
v_res_1753_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v_x_1751_, v_x_1752_);
lean_dec(v_x_1752_);
lean_dec(v_x_1751_);
v_r_1754_ = lean_box(v_res_1753_);
return v_r_1754_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(lean_object* v_e_1755_, lean_object* v___y_1756_){
_start:
{
uint8_t v___x_1758_; 
v___x_1758_ = l_Lean_Expr_hasMVar(v_e_1755_);
if (v___x_1758_ == 0)
{
lean_object* v___x_1759_; 
v___x_1759_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1759_, 0, v_e_1755_);
return v___x_1759_;
}
else
{
lean_object* v___x_1760_; lean_object* v_mctx_1761_; lean_object* v___x_1762_; lean_object* v_fst_1763_; lean_object* v_snd_1764_; lean_object* v___x_1765_; lean_object* v_cache_1766_; lean_object* v_zetaDeltaFVarIds_1767_; lean_object* v_postponed_1768_; lean_object* v_diag_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1778_; 
v___x_1760_ = lean_st_ref_get(v___y_1756_);
v_mctx_1761_ = lean_ctor_get(v___x_1760_, 0);
lean_inc_ref(v_mctx_1761_);
lean_dec(v___x_1760_);
v___x_1762_ = l_Lean_instantiateMVarsCore(v_mctx_1761_, v_e_1755_);
v_fst_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_fst_1763_);
v_snd_1764_ = lean_ctor_get(v___x_1762_, 1);
lean_inc(v_snd_1764_);
lean_dec_ref(v___x_1762_);
v___x_1765_ = lean_st_ref_take(v___y_1756_);
v_cache_1766_ = lean_ctor_get(v___x_1765_, 1);
v_zetaDeltaFVarIds_1767_ = lean_ctor_get(v___x_1765_, 2);
v_postponed_1768_ = lean_ctor_get(v___x_1765_, 3);
v_diag_1769_ = lean_ctor_get(v___x_1765_, 4);
v_isSharedCheck_1778_ = !lean_is_exclusive(v___x_1765_);
if (v_isSharedCheck_1778_ == 0)
{
lean_object* v_unused_1779_; 
v_unused_1779_ = lean_ctor_get(v___x_1765_, 0);
lean_dec(v_unused_1779_);
v___x_1771_ = v___x_1765_;
v_isShared_1772_ = v_isSharedCheck_1778_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_diag_1769_);
lean_inc(v_postponed_1768_);
lean_inc(v_zetaDeltaFVarIds_1767_);
lean_inc(v_cache_1766_);
lean_dec(v___x_1765_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1778_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
lean_ctor_set(v___x_1771_, 0, v_snd_1764_);
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_snd_1764_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_cache_1766_);
lean_ctor_set(v_reuseFailAlloc_1777_, 2, v_zetaDeltaFVarIds_1767_);
lean_ctor_set(v_reuseFailAlloc_1777_, 3, v_postponed_1768_);
lean_ctor_set(v_reuseFailAlloc_1777_, 4, v_diag_1769_);
v___x_1774_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1775_ = lean_st_ref_put(v___y_1756_, v___x_1774_);
v___x_1776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1776_, 0, v_fst_1763_);
return v___x_1776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg___boxed(lean_object* v_e_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_1780_, v___y_1781_);
lean_dec(v___y_1781_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(lean_object* v_e_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v___x_1790_; 
v___x_1790_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v_e_1784_, v___y_1786_);
return v___x_1790_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___boxed(lean_object* v_e_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_){
_start:
{
lean_object* v_res_1797_; 
v_res_1797_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1(v_e_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_);
lean_dec(v___y_1795_);
lean_dec_ref(v___y_1794_);
lean_dec(v___y_1793_);
lean_dec_ref(v___y_1792_);
return v_res_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(lean_object* v_mvarId_1798_, lean_object* v_x_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_){
_start:
{
lean_object* v___x_1805_; 
v___x_1805_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1798_, v_x_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_);
if (lean_obj_tag(v___x_1805_) == 0)
{
lean_object* v_a_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1813_; 
v_a_1806_ = lean_ctor_get(v___x_1805_, 0);
v_isSharedCheck_1813_ = !lean_is_exclusive(v___x_1805_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1808_ = v___x_1805_;
v_isShared_1809_ = v_isSharedCheck_1813_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_a_1806_);
lean_dec(v___x_1805_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1813_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v___x_1811_; 
if (v_isShared_1809_ == 0)
{
v___x_1811_ = v___x_1808_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v_a_1806_);
v___x_1811_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
return v___x_1811_;
}
}
}
else
{
lean_object* v_a_1814_; lean_object* v___x_1816_; uint8_t v_isShared_1817_; uint8_t v_isSharedCheck_1821_; 
v_a_1814_ = lean_ctor_get(v___x_1805_, 0);
v_isSharedCheck_1821_ = !lean_is_exclusive(v___x_1805_);
if (v_isSharedCheck_1821_ == 0)
{
v___x_1816_ = v___x_1805_;
v_isShared_1817_ = v_isSharedCheck_1821_;
goto v_resetjp_1815_;
}
else
{
lean_inc(v_a_1814_);
lean_dec(v___x_1805_);
v___x_1816_ = lean_box(0);
v_isShared_1817_ = v_isSharedCheck_1821_;
goto v_resetjp_1815_;
}
v_resetjp_1815_:
{
lean_object* v___x_1819_; 
if (v_isShared_1817_ == 0)
{
v___x_1819_ = v___x_1816_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v_a_1814_);
v___x_1819_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
return v___x_1819_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg___boxed(lean_object* v_mvarId_1822_, lean_object* v_x_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
lean_object* v_res_1829_; 
v_res_1829_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_1822_, v_x_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_);
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(lean_object* v_00_u03b1_1830_, lean_object* v_mvarId_1831_, lean_object* v_x_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_1831_, v_x_1832_, v___y_1833_, v___y_1834_, v___y_1835_, v___y_1836_);
return v___x_1838_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___boxed(lean_object* v_00_u03b1_1839_, lean_object* v_mvarId_1840_, lean_object* v_x_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2(v_00_u03b1_1839_, v_mvarId_1840_, v_x_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
return v_res_1847_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9(void){
_start:
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; 
v___x_1866_ = lean_box(0);
v___x_1867_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_1868_ = l_Lean_mkConst(v___x_1867_, v___x_1866_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0(lean_object* v_mvarId_1869_, lean_object* v_eqFVarId_1870_, uint8_t v___x_1871_, lean_object* v_a_1872_, lean_object* v_subst_1873_, lean_object* v_a_1874_, lean_object* v_b_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_){
_start:
{
lean_object* v_hne_1882_; lean_object* v___x_1920_; lean_object* v_env_1921_; lean_object* v___x_1922_; lean_object* v_fst_1924_; lean_object* v_fst_1925_; lean_object* v_snd_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1930_; uint8_t v___x_2036_; 
v___x_1920_ = lean_st_ref_get(v___y_1879_);
v_env_1921_ = lean_ctor_get(v___x_1920_, 0);
lean_inc_ref(v_env_1921_);
lean_dec(v___x_1920_);
v___x_1922_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__2));
v___x_2036_ = l_Lean_Environment_contains(v_env_1921_, v___x_1922_, v___x_1871_);
if (v___x_2036_ == 0)
{
lean_object* v___x_2037_; lean_object* v___x_2038_; 
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v___x_2037_ = lean_box(0);
v___x_2038_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2038_, 0, v___x_2037_);
return v___x_2038_;
}
else
{
lean_object* v___x_2039_; 
lean_inc_ref(v_a_1874_);
v___x_2039_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_a_1874_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2039_) == 0)
{
lean_object* v_a_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2183_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2183_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2183_ == 0)
{
v___x_2042_ = v___x_2039_;
v_isShared_2043_ = v_isSharedCheck_2183_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_a_2040_);
lean_dec(v___x_2039_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2183_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
if (lean_obj_tag(v_a_2040_) == 1)
{
lean_object* v_val_2044_; lean_object* v_fst_2045_; lean_object* v_snd_2046_; lean_object* v___x_2047_; 
lean_del_object(v___x_2042_);
v_val_2044_ = lean_ctor_get(v_a_2040_, 0);
lean_inc(v_val_2044_);
lean_dec_ref_known(v_a_2040_, 1);
v_fst_2045_ = lean_ctor_get(v_val_2044_, 0);
lean_inc(v_fst_2045_);
v_snd_2046_ = lean_ctor_get(v_val_2044_, 1);
lean_inc(v_snd_2046_);
lean_dec(v_val_2044_);
lean_inc_ref(v_b_1875_);
v___x_2047_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_toOffset_x3f(v_b_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2047_) == 0)
{
lean_object* v_a_2048_; lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2170_; 
v_a_2048_ = lean_ctor_get(v___x_2047_, 0);
v_isSharedCheck_2170_ = !lean_is_exclusive(v___x_2047_);
if (v_isSharedCheck_2170_ == 0)
{
v___x_2050_ = v___x_2047_;
v_isShared_2051_ = v_isSharedCheck_2170_;
goto v_resetjp_2049_;
}
else
{
lean_inc(v_a_2048_);
lean_dec(v___x_2047_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2170_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
if (lean_obj_tag(v_a_2048_) == 1)
{
lean_object* v_val_2052_; lean_object* v_fst_2053_; lean_object* v_snd_2054_; lean_object* v___x_2055_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; uint8_t v___x_2138_; 
lean_del_object(v___x_2050_);
v_val_2052_ = lean_ctor_get(v_a_2048_, 0);
lean_inc(v_val_2052_);
lean_dec_ref_known(v_a_2048_, 1);
v_fst_2053_ = lean_ctor_get(v_val_2052_, 0);
lean_inc(v_fst_2053_);
v_snd_2054_ = lean_ctor_get(v_val_2052_, 1);
lean_inc(v_snd_2054_);
lean_dec(v_val_2052_);
v___x_2055_ = lean_unsigned_to_nat(0u);
v___x_2138_ = lean_nat_dec_eq(v_snd_2046_, v___x_2055_);
if (v___x_2138_ == 0)
{
uint8_t v___x_2139_; 
v___x_2139_ = lean_nat_dec_eq(v_snd_2054_, v___x_2055_);
if (v___x_2139_ == 0)
{
uint8_t v___x_2140_; 
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_eqFVarId_1870_);
v___x_2140_ = lean_nat_dec_lt(v_snd_2046_, v_snd_2054_);
if (v___x_2140_ == 0)
{
uint8_t v___x_2141_; 
v___x_2141_ = lean_nat_dec_eq(v_snd_2046_, v_snd_2054_);
if (v___x_2141_ == 0)
{
lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; 
v___x_2142_ = lean_nat_sub(v_snd_2046_, v_snd_2054_);
lean_dec(v_snd_2046_);
v___x_2143_ = l_Lean_mkNatLit(v___x_2142_);
v___x_2144_ = l_Lean_Meta_mkAdd(v_fst_2045_, v___x_2143_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2144_) == 0)
{
lean_object* v_a_2145_; 
v_a_2145_ = lean_ctor_get(v___x_2144_, 0);
lean_inc(v_a_2145_);
lean_dec_ref_known(v___x_2144_, 1);
v_fst_1924_ = v_a_2145_;
v_fst_1925_ = v_fst_2053_;
v_snd_1926_ = v_snd_2054_;
v___y_1927_ = v___y_1876_;
v___y_1928_ = v___y_1877_;
v___y_1929_ = v___y_1878_;
v___y_1930_ = v___y_1879_;
goto v___jp_1923_;
}
else
{
lean_object* v_a_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2153_; 
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2146_ = lean_ctor_get(v___x_2144_, 0);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2144_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2148_ = v___x_2144_;
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_a_2146_);
lean_dec(v___x_2144_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2149_ == 0)
{
v___x_2151_ = v___x_2148_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_a_2146_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
}
else
{
lean_dec(v_snd_2054_);
v_fst_1924_ = v_fst_2045_;
v_fst_1925_ = v_fst_2053_;
v_snd_1926_ = v_snd_2046_;
v___y_1927_ = v___y_1876_;
v___y_1928_ = v___y_1877_;
v___y_1929_ = v___y_1878_;
v___y_1930_ = v___y_1879_;
goto v___jp_1923_;
}
}
else
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; 
v___x_2154_ = lean_nat_sub(v_snd_2054_, v_snd_2046_);
lean_dec(v_snd_2054_);
v___x_2155_ = l_Lean_mkNatLit(v___x_2154_);
v___x_2156_ = l_Lean_Meta_mkAdd(v_fst_2053_, v___x_2155_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2156_) == 0)
{
lean_object* v_a_2157_; 
v_a_2157_ = lean_ctor_get(v___x_2156_, 0);
lean_inc(v_a_2157_);
lean_dec_ref_known(v___x_2156_, 1);
v_fst_1924_ = v_fst_2045_;
v_fst_1925_ = v_a_2157_;
v_snd_1926_ = v_snd_2046_;
v___y_1927_ = v___y_1876_;
v___y_1928_ = v___y_1877_;
v___y_1929_ = v___y_1878_;
v___y_1930_ = v___y_1879_;
goto v___jp_1923_;
}
else
{
lean_object* v_a_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2165_; 
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2158_ = lean_ctor_get(v___x_2156_, 0);
v_isSharedCheck_2165_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2165_ == 0)
{
v___x_2160_ = v___x_2156_;
v_isShared_2161_ = v_isSharedCheck_2165_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_a_2158_);
lean_dec(v___x_2156_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2165_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
lean_object* v___x_2163_; 
if (v_isShared_2161_ == 0)
{
v___x_2163_ = v___x_2160_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2164_; 
v_reuseFailAlloc_2164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2164_, 0, v_a_2158_);
v___x_2163_ = v_reuseFailAlloc_2164_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
return v___x_2163_;
}
}
}
}
}
else
{
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
goto v___jp_2091_;
}
}
else
{
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
goto v___jp_2091_;
}
v___jp_2056_:
{
uint8_t v___x_2060_; 
v___x_2060_ = lean_nat_dec_lt(v___x_2055_, v_snd_2054_);
if (v___x_2060_ == 0)
{
lean_dec(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec(v___y_2057_);
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
goto v___jp_1917_;
}
else
{
lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2061_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_2062_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v___y_2057_, v___x_2061_);
lean_dec(v___y_2057_);
if (v___x_2062_ == 0)
{
lean_dec(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
goto v___jp_1917_;
}
else
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2063_ = lean_unsigned_to_nat(1u);
v___x_2064_ = lean_nat_sub(v_snd_2054_, v___x_2063_);
lean_dec(v_snd_2054_);
v___x_2065_ = l_Lean_mkNatLit(v___x_2064_);
v___x_2066_ = l_Lean_Meta_mkAdd(v_fst_2053_, v___x_2065_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2066_) == 0)
{
lean_object* v_a_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v_a_2067_ = lean_ctor_get(v___x_2066_, 0);
lean_inc(v_a_2067_);
lean_dec_ref_known(v___x_2066_, 1);
v___x_2068_ = lean_box(0);
v___x_2069_ = l_Lean_mkConst(v___y_2059_, v___x_2068_);
v___x_2070_ = l_Lean_Expr_app___override(v___x_2069_, v_a_2067_);
v___x_2071_ = lean_mk_empty_array_with_capacity(v___x_2063_);
v___x_2072_ = lean_array_push(v___x_2071_, v___x_2070_);
v___x_2073_ = l_Lean_Meta_mkAppM(v___y_2058_, v___x_2072_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2073_) == 0)
{
lean_object* v_a_2074_; 
v_a_2074_ = lean_ctor_get(v___x_2073_, 0);
lean_inc(v_a_2074_);
lean_dec_ref_known(v___x_2073_, 1);
v_hne_1882_ = v_a_2074_;
goto v___jp_1881_;
}
else
{
lean_object* v_a_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2082_; 
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2075_ = lean_ctor_get(v___x_2073_, 0);
v_isSharedCheck_2082_ = !lean_is_exclusive(v___x_2073_);
if (v_isSharedCheck_2082_ == 0)
{
v___x_2077_ = v___x_2073_;
v_isShared_2078_ = v_isSharedCheck_2082_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_a_2075_);
lean_dec(v___x_2073_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2082_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
lean_object* v___x_2080_; 
if (v_isShared_2078_ == 0)
{
v___x_2080_ = v___x_2077_;
goto v_reusejp_2079_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v_a_2075_);
v___x_2080_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2079_;
}
v_reusejp_2079_:
{
return v___x_2080_;
}
}
}
}
else
{
lean_object* v_a_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2090_; 
lean_dec(v___y_2059_);
lean_dec(v___y_2058_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2083_ = lean_ctor_get(v___x_2066_, 0);
v_isSharedCheck_2090_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2090_ == 0)
{
v___x_2085_ = v___x_2066_;
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_a_2083_);
lean_dec(v___x_2066_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2090_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2088_; 
if (v_isShared_2086_ == 0)
{
v___x_2088_ = v___x_2085_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_a_2083_);
v___x_2088_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
return v___x_2088_;
}
}
}
}
}
}
v___jp_2091_:
{
lean_object* v___x_2092_; lean_object* v_env_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; uint8_t v___x_2096_; 
v___x_2092_ = lean_st_ref_get(v___y_1879_);
v_env_2093_ = lean_ctor_get(v___x_2092_, 0);
lean_inc_ref(v_env_2093_);
lean_dec(v___x_2092_);
v___x_2094_ = lean_st_ref_get(v___y_1879_);
v___x_2095_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__5));
v___x_2096_ = l_Lean_Environment_contains(v_env_2093_, v___x_2095_, v___x_1871_);
if (v___x_2096_ == 0)
{
lean_dec(v___x_2094_);
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
goto v___jp_1914_;
}
else
{
lean_object* v_env_2097_; lean_object* v___x_2098_; uint8_t v___x_2099_; 
v_env_2097_ = lean_ctor_get(v___x_2094_, 0);
lean_inc_ref(v_env_2097_);
lean_dec(v___x_2094_);
v___x_2098_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__8));
v___x_2099_ = l_Lean_Environment_contains(v_env_2097_, v___x_2098_, v___x_1871_);
if (v___x_2099_ == 0)
{
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
goto v___jp_1914_;
}
else
{
lean_object* v___x_2100_; 
v___x_2100_ = l_Lean_Meta_evalNat(v_b_1875_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2100_) == 0)
{
lean_object* v_a_2101_; lean_object* v___x_2102_; 
v_a_2101_ = lean_ctor_get(v___x_2100_, 0);
lean_inc(v_a_2101_);
lean_dec_ref_known(v___x_2100_, 1);
v___x_2102_ = l_Lean_Meta_evalNat(v_a_1874_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2102_) == 0)
{
lean_object* v_a_2103_; uint8_t v___x_2104_; 
v_a_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc(v_a_2103_);
lean_dec_ref_known(v___x_2102_, 1);
v___x_2104_ = lean_nat_dec_lt(v___x_2055_, v_snd_2046_);
if (v___x_2104_ == 0)
{
lean_dec(v_a_2101_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
v___y_2057_ = v_a_2103_;
v___y_2058_ = v___x_2098_;
v___y_2059_ = v___x_2095_;
goto v___jp_2056_;
}
else
{
lean_object* v___x_2105_; uint8_t v___x_2106_; 
v___x_2105_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__3));
v___x_2106_ = l_instBEqOption_beq___at___00Lean_Meta_unifyEq_x3f_spec__0(v_a_2101_, v___x_2105_);
lean_dec(v_a_2101_);
if (v___x_2106_ == 0)
{
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
v___y_2057_ = v_a_2103_;
v___y_2058_ = v___x_2098_;
v___y_2059_ = v___x_2095_;
goto v___jp_2056_;
}
else
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
lean_dec(v_a_2103_);
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
v___x_2107_ = lean_unsigned_to_nat(1u);
v___x_2108_ = lean_nat_sub(v_snd_2046_, v___x_2107_);
lean_dec(v_snd_2046_);
v___x_2109_ = l_Lean_mkNatLit(v___x_2108_);
v___x_2110_ = l_Lean_Meta_mkAdd(v_fst_2045_, v___x_2109_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_2110_) == 0)
{
lean_object* v_a_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
v_a_2111_ = lean_ctor_get(v___x_2110_, 0);
lean_inc(v_a_2111_);
lean_dec_ref_known(v___x_2110_, 1);
v___x_2112_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__0___closed__9, &l_Lean_Meta_unifyEq_x3f___lam__0___closed__9_once, _init_l_Lean_Meta_unifyEq_x3f___lam__0___closed__9);
v___x_2113_ = l_Lean_Expr_app___override(v___x_2112_, v_a_2111_);
v_hne_1882_ = v___x_2113_;
goto v___jp_1881_;
}
else
{
lean_object* v_a_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2114_ = lean_ctor_get(v___x_2110_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_2110_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2116_ = v___x_2110_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_a_2114_);
lean_dec(v___x_2110_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_a_2114_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
}
}
else
{
lean_object* v_a_2122_; lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2129_; 
lean_dec(v_a_2101_);
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2122_ = lean_ctor_get(v___x_2102_, 0);
v_isSharedCheck_2129_ = !lean_is_exclusive(v___x_2102_);
if (v_isSharedCheck_2129_ == 0)
{
v___x_2124_ = v___x_2102_;
v_isShared_2125_ = v_isSharedCheck_2129_;
goto v_resetjp_2123_;
}
else
{
lean_inc(v_a_2122_);
lean_dec(v___x_2102_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2129_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v___x_2127_; 
if (v_isShared_2125_ == 0)
{
v___x_2127_ = v___x_2124_;
goto v_reusejp_2126_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_a_2122_);
v___x_2127_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2126_;
}
v_reusejp_2126_:
{
return v___x_2127_;
}
}
}
}
else
{
lean_object* v_a_2130_; lean_object* v___x_2132_; uint8_t v_isShared_2133_; uint8_t v_isSharedCheck_2137_; 
lean_dec(v_snd_2054_);
lean_dec(v_fst_2053_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec_ref(v_a_1874_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2130_ = lean_ctor_get(v___x_2100_, 0);
v_isSharedCheck_2137_ = !lean_is_exclusive(v___x_2100_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2132_ = v___x_2100_;
v_isShared_2133_ = v_isSharedCheck_2137_;
goto v_resetjp_2131_;
}
else
{
lean_inc(v_a_2130_);
lean_dec(v___x_2100_);
v___x_2132_ = lean_box(0);
v_isShared_2133_ = v_isSharedCheck_2137_;
goto v_resetjp_2131_;
}
v_resetjp_2131_:
{
lean_object* v___x_2135_; 
if (v_isShared_2133_ == 0)
{
v___x_2135_ = v___x_2132_;
goto v_reusejp_2134_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v_a_2130_);
v___x_2135_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2134_;
}
v_reusejp_2134_:
{
return v___x_2135_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2166_; lean_object* v___x_2168_; 
lean_dec(v_a_2048_);
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v___x_2166_ = lean_box(0);
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 0, v___x_2166_);
v___x_2168_ = v___x_2050_;
goto v_reusejp_2167_;
}
else
{
lean_object* v_reuseFailAlloc_2169_; 
v_reuseFailAlloc_2169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2169_, 0, v___x_2166_);
v___x_2168_ = v_reuseFailAlloc_2169_;
goto v_reusejp_2167_;
}
v_reusejp_2167_:
{
return v___x_2168_;
}
}
}
}
else
{
lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
lean_dec(v_snd_2046_);
lean_dec(v_fst_2045_);
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2171_ = lean_ctor_get(v___x_2047_, 0);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2047_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v___x_2047_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_dec(v___x_2047_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_a_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2181_; 
lean_dec(v_a_2040_);
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v___x_2179_ = lean_box(0);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 0, v___x_2179_);
v___x_2181_ = v___x_2042_;
goto v_reusejp_2180_;
}
else
{
lean_object* v_reuseFailAlloc_2182_; 
v_reuseFailAlloc_2182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2182_, 0, v___x_2179_);
v___x_2181_ = v_reuseFailAlloc_2182_;
goto v_reusejp_2180_;
}
v_reusejp_2180_:
{
return v___x_2181_;
}
}
}
}
else
{
lean_object* v_a_2184_; lean_object* v___x_2186_; uint8_t v_isShared_2187_; uint8_t v_isSharedCheck_2191_; 
lean_dec_ref(v_b_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_2184_ = lean_ctor_get(v___x_2039_, 0);
v_isSharedCheck_2191_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2191_ == 0)
{
v___x_2186_ = v___x_2039_;
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
else
{
lean_inc(v_a_2184_);
lean_dec(v___x_2039_);
v___x_2186_ = lean_box(0);
v_isShared_2187_ = v_isSharedCheck_2191_;
goto v_resetjp_2185_;
}
v_resetjp_2185_:
{
lean_object* v___x_2189_; 
if (v_isShared_2187_ == 0)
{
v___x_2189_ = v___x_2186_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v_a_2184_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
}
}
v___jp_1881_:
{
lean_object* v___x_1883_; 
lean_inc(v_mvarId_1869_);
v___x_1883_ = l_Lean_MVarId_getType(v_mvarId_1869_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_1883_) == 0)
{
lean_object* v_a_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v_a_1884_ = lean_ctor_get(v___x_1883_, 0);
lean_inc(v_a_1884_);
lean_dec_ref_known(v___x_1883_, 1);
v___x_1885_ = l_Lean_mkFVar(v_eqFVarId_1870_);
v___x_1886_ = l_Lean_Meta_mkAbsurd(v_a_1884_, v___x_1885_, v_hne_1882_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
if (lean_obj_tag(v___x_1886_) == 0)
{
lean_object* v_a_1887_; lean_object* v___x_1888_; lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1896_; 
v_a_1887_ = lean_ctor_get(v___x_1886_, 0);
lean_inc(v_a_1887_);
lean_dec_ref_known(v___x_1886_, 1);
v___x_1888_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1869_, v_a_1887_, v___y_1877_);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1888_);
if (v_isSharedCheck_1896_ == 0)
{
lean_object* v_unused_1897_; 
v_unused_1897_ = lean_ctor_get(v___x_1888_, 0);
lean_dec(v_unused_1897_);
v___x_1890_ = v___x_1888_;
v_isShared_1891_ = v_isSharedCheck_1896_;
goto v_resetjp_1889_;
}
else
{
lean_dec(v___x_1888_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1896_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
lean_object* v___x_1892_; lean_object* v___x_1894_; 
v___x_1892_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__0___closed__0));
if (v_isShared_1891_ == 0)
{
lean_ctor_set(v___x_1890_, 0, v___x_1892_);
v___x_1894_ = v___x_1890_;
goto v_reusejp_1893_;
}
else
{
lean_object* v_reuseFailAlloc_1895_; 
v_reuseFailAlloc_1895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1895_, 0, v___x_1892_);
v___x_1894_ = v_reuseFailAlloc_1895_;
goto v_reusejp_1893_;
}
v_reusejp_1893_:
{
return v___x_1894_;
}
}
}
else
{
lean_object* v_a_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1905_; 
lean_dec(v_mvarId_1869_);
v_a_1898_ = lean_ctor_get(v___x_1886_, 0);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1886_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1900_ = v___x_1886_;
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_a_1898_);
lean_dec(v___x_1886_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1905_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1903_; 
if (v_isShared_1901_ == 0)
{
v___x_1903_ = v___x_1900_;
goto v_reusejp_1902_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v_a_1898_);
v___x_1903_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1902_;
}
v_reusejp_1902_:
{
return v___x_1903_;
}
}
}
}
else
{
lean_object* v_a_1906_; lean_object* v___x_1908_; uint8_t v_isShared_1909_; uint8_t v_isSharedCheck_1913_; 
lean_dec_ref(v_hne_1882_);
lean_dec(v_eqFVarId_1870_);
lean_dec(v_mvarId_1869_);
v_a_1906_ = lean_ctor_get(v___x_1883_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1908_ = v___x_1883_;
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
else
{
lean_inc(v_a_1906_);
lean_dec(v___x_1883_);
v___x_1908_ = lean_box(0);
v_isShared_1909_ = v_isSharedCheck_1913_;
goto v_resetjp_1907_;
}
v_resetjp_1907_:
{
lean_object* v___x_1911_; 
if (v_isShared_1909_ == 0)
{
v___x_1911_ = v___x_1908_;
goto v_reusejp_1910_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_a_1906_);
v___x_1911_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1910_;
}
v_reusejp_1910_:
{
return v___x_1911_;
}
}
}
}
v___jp_1914_:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = lean_box(0);
v___x_1916_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
return v___x_1916_;
}
v___jp_1917_:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1918_ = lean_box(0);
v___x_1919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1919_, 0, v___x_1918_);
return v___x_1919_;
}
v___jp_1923_:
{
lean_object* v___x_1931_; 
lean_inc(v_mvarId_1869_);
v___x_1931_ = l_Lean_MVarId_getType(v_mvarId_1869_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1931_) == 0)
{
lean_object* v_a_1932_; lean_object* v___x_1933_; 
v_a_1932_ = lean_ctor_get(v___x_1931_, 0);
lean_inc_n(v_a_1932_, 2);
lean_dec_ref_known(v___x_1931_, 1);
v___x_1933_ = l_Lean_Meta_getLevel(v_a_1932_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___x_1935_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_a_1934_);
lean_dec_ref_known(v___x_1933_, 1);
lean_inc_ref(v_fst_1925_);
lean_inc_ref(v_fst_1924_);
v___x_1935_ = l_Lean_Meta_mkEq(v_fst_1924_, v_fst_1925_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1935_) == 0)
{
lean_object* v_a_1936_; lean_object* v___x_1937_; 
v_a_1936_ = lean_ctor_get(v___x_1935_, 0);
lean_inc(v_a_1936_);
lean_dec_ref_known(v___x_1935_, 1);
lean_inc(v_a_1932_);
v___x_1937_ = l_Lean_mkArrow(v_a_1936_, v_a_1932_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1937_) == 0)
{
lean_object* v_a_1938_; lean_object* v___x_1939_; 
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
lean_inc(v_a_1938_);
lean_dec_ref_known(v___x_1937_, 1);
lean_inc(v_mvarId_1869_);
v___x_1939_ = l_Lean_MVarId_getTag(v_mvarId_1869_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1939_) == 0)
{
lean_object* v_a_1940_; lean_object* v___x_1941_; 
v_a_1940_ = lean_ctor_get(v___x_1939_, 0);
lean_inc(v_a_1940_);
lean_dec_ref_known(v___x_1939_, 1);
v___x_1941_ = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_1938_, v_a_1940_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1941_) == 0)
{
lean_object* v_a_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1986_; 
v_a_1942_ = lean_ctor_get(v___x_1941_, 0);
lean_inc_n(v_a_1942_, 2);
lean_dec_ref_known(v___x_1941_, 1);
v___x_1943_ = lean_box(0);
v___x_1944_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1944_, 0, v_a_1934_);
lean_ctor_set(v___x_1944_, 1, v___x_1943_);
v___x_1945_ = l_Lean_mkConst(v___x_1922_, v___x_1944_);
v___x_1946_ = l_Lean_mkNatLit(v_snd_1926_);
lean_inc_ref(v_a_1872_);
v___x_1947_ = l_Lean_LocalDecl_toExpr(v_a_1872_);
v___x_1948_ = lean_unsigned_to_nat(6u);
v___x_1949_ = lean_mk_empty_array_with_capacity(v___x_1948_);
v___x_1950_ = lean_array_push(v___x_1949_, v_a_1932_);
v___x_1951_ = lean_array_push(v___x_1950_, v_fst_1924_);
v___x_1952_ = lean_array_push(v___x_1951_, v_fst_1925_);
v___x_1953_ = lean_array_push(v___x_1952_, v___x_1946_);
v___x_1954_ = lean_array_push(v___x_1953_, v___x_1947_);
v___x_1955_ = lean_array_push(v___x_1954_, v_a_1942_);
v___x_1956_ = l_Lean_mkAppN(v___x_1945_, v___x_1955_);
lean_dec_ref(v___x_1955_);
v___x_1957_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection_spec__0___redArg(v_mvarId_1869_, v___x_1956_, v___y_1928_);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1957_);
if (v_isSharedCheck_1986_ == 0)
{
lean_object* v_unused_1987_; 
v_unused_1987_ = lean_ctor_get(v___x_1957_, 0);
lean_dec(v_unused_1987_);
v___x_1959_ = v___x_1957_;
v_isShared_1960_ = v_isSharedCheck_1986_;
goto v_resetjp_1958_;
}
else
{
lean_dec(v___x_1957_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1986_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1961_ = l_Lean_Expr_mvarId_x21(v_a_1942_);
lean_dec(v_a_1942_);
v___x_1962_ = l_Lean_LocalDecl_fvarId(v_a_1872_);
lean_dec_ref(v_a_1872_);
v___x_1963_ = l_Lean_MVarId_tryClear(v___x_1961_, v___x_1962_, v___y_1927_, v___y_1928_, v___y_1929_, v___y_1930_);
if (lean_obj_tag(v___x_1963_) == 0)
{
lean_object* v_a_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1977_; 
v_a_1964_ = lean_ctor_get(v___x_1963_, 0);
v_isSharedCheck_1977_ = !lean_is_exclusive(v___x_1963_);
if (v_isSharedCheck_1977_ == 0)
{
v___x_1966_ = v___x_1963_;
v_isShared_1967_ = v_isSharedCheck_1977_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_a_1964_);
lean_dec(v___x_1963_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1977_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1971_; 
v___x_1968_ = lean_unsigned_to_nat(1u);
v___x_1969_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1969_, 0, v_a_1964_);
lean_ctor_set(v___x_1969_, 1, v_subst_1873_);
lean_ctor_set(v___x_1969_, 2, v___x_1968_);
if (v_isShared_1960_ == 0)
{
lean_ctor_set_tag(v___x_1959_, 1);
lean_ctor_set(v___x_1959_, 0, v___x_1969_);
v___x_1971_ = v___x_1959_;
goto v_reusejp_1970_;
}
else
{
lean_object* v_reuseFailAlloc_1976_; 
v_reuseFailAlloc_1976_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1976_, 0, v___x_1969_);
v___x_1971_ = v_reuseFailAlloc_1976_;
goto v_reusejp_1970_;
}
v_reusejp_1970_:
{
lean_object* v___x_1972_; lean_object* v___x_1974_; 
v___x_1972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1972_, 0, v___x_1971_);
if (v_isShared_1967_ == 0)
{
lean_ctor_set(v___x_1966_, 0, v___x_1972_);
v___x_1974_ = v___x_1966_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v___x_1972_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
return v___x_1974_;
}
}
}
}
else
{
lean_object* v_a_1978_; lean_object* v___x_1980_; uint8_t v_isShared_1981_; uint8_t v_isSharedCheck_1985_; 
lean_del_object(v___x_1959_);
lean_dec(v_subst_1873_);
v_a_1978_ = lean_ctor_get(v___x_1963_, 0);
v_isSharedCheck_1985_ = !lean_is_exclusive(v___x_1963_);
if (v_isSharedCheck_1985_ == 0)
{
v___x_1980_ = v___x_1963_;
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
else
{
lean_inc(v_a_1978_);
lean_dec(v___x_1963_);
v___x_1980_ = lean_box(0);
v_isShared_1981_ = v_isSharedCheck_1985_;
goto v_resetjp_1979_;
}
v_resetjp_1979_:
{
lean_object* v___x_1983_; 
if (v_isShared_1981_ == 0)
{
v___x_1983_ = v___x_1980_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v_a_1978_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
return v___x_1983_;
}
}
}
}
}
else
{
lean_object* v_a_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_1995_; 
lean_dec(v_a_1934_);
lean_dec(v_a_1932_);
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_1988_ = lean_ctor_get(v___x_1941_, 0);
v_isSharedCheck_1995_ = !lean_is_exclusive(v___x_1941_);
if (v_isSharedCheck_1995_ == 0)
{
v___x_1990_ = v___x_1941_;
v_isShared_1991_ = v_isSharedCheck_1995_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_a_1988_);
lean_dec(v___x_1941_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_1995_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1993_; 
if (v_isShared_1991_ == 0)
{
v___x_1993_ = v___x_1990_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v_a_1988_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
}
}
else
{
lean_object* v_a_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2003_; 
lean_dec(v_a_1938_);
lean_dec(v_a_1934_);
lean_dec(v_a_1932_);
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_1996_ = lean_ctor_get(v___x_1939_, 0);
v_isSharedCheck_2003_ = !lean_is_exclusive(v___x_1939_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1998_ = v___x_1939_;
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_a_1996_);
lean_dec(v___x_1939_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2003_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2001_; 
if (v_isShared_1999_ == 0)
{
v___x_2001_ = v___x_1998_;
goto v_reusejp_2000_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_a_1996_);
v___x_2001_ = v_reuseFailAlloc_2002_;
goto v_reusejp_2000_;
}
v_reusejp_2000_:
{
return v___x_2001_;
}
}
}
}
else
{
lean_object* v_a_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2011_; 
lean_dec(v_a_1934_);
lean_dec(v_a_1932_);
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2004_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2006_ = v___x_1937_;
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_a_2004_);
lean_dec(v___x_1937_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2011_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2009_; 
if (v_isShared_2007_ == 0)
{
v___x_2009_ = v___x_2006_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_a_2004_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
else
{
lean_object* v_a_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2019_; 
lean_dec(v_a_1934_);
lean_dec(v_a_1932_);
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2012_ = lean_ctor_get(v___x_1935_, 0);
v_isSharedCheck_2019_ = !lean_is_exclusive(v___x_1935_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2014_ = v___x_1935_;
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_a_2012_);
lean_dec(v___x_1935_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2019_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2017_; 
if (v_isShared_2015_ == 0)
{
v___x_2017_ = v___x_2014_;
goto v_reusejp_2016_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_a_2012_);
v___x_2017_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2016_;
}
v_reusejp_2016_:
{
return v___x_2017_;
}
}
}
}
else
{
lean_object* v_a_2020_; lean_object* v___x_2022_; uint8_t v_isShared_2023_; uint8_t v_isSharedCheck_2027_; 
lean_dec(v_a_1932_);
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2020_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_2027_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_2027_ == 0)
{
v___x_2022_ = v___x_1933_;
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
else
{
lean_inc(v_a_2020_);
lean_dec(v___x_1933_);
v___x_2022_ = lean_box(0);
v_isShared_2023_ = v_isSharedCheck_2027_;
goto v_resetjp_2021_;
}
v_resetjp_2021_:
{
lean_object* v___x_2025_; 
if (v_isShared_2023_ == 0)
{
v___x_2025_ = v___x_2022_;
goto v_reusejp_2024_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v_a_2020_);
v___x_2025_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2024_;
}
v_reusejp_2024_:
{
return v___x_2025_;
}
}
}
}
else
{
lean_object* v_a_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2035_; 
lean_dec(v_snd_1926_);
lean_dec_ref(v_fst_1925_);
lean_dec_ref(v_fst_1924_);
lean_dec(v_subst_1873_);
lean_dec_ref(v_a_1872_);
lean_dec(v_mvarId_1869_);
v_a_2028_ = lean_ctor_get(v___x_1931_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v___x_1931_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2030_ = v___x_1931_;
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_a_2028_);
lean_dec(v___x_1931_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2035_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_2031_ == 0)
{
v___x_2033_ = v___x_2030_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2034_; 
v_reuseFailAlloc_2034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2034_, 0, v_a_2028_);
v___x_2033_ = v_reuseFailAlloc_2034_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
return v___x_2033_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__0___boxed(lean_object* v_mvarId_2192_, lean_object* v_eqFVarId_2193_, lean_object* v___x_2194_, lean_object* v_a_2195_, lean_object* v_subst_2196_, lean_object* v_a_2197_, lean_object* v_b_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
uint8_t v___x_11352__boxed_2204_; lean_object* v_res_2205_; 
v___x_11352__boxed_2204_ = lean_unbox(v___x_2194_);
v_res_2205_ = l_Lean_Meta_unifyEq_x3f___lam__0(v_mvarId_2192_, v_eqFVarId_2193_, v___x_11352__boxed_2204_, v_a_2195_, v_subst_2196_, v_a_2197_, v_b_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_);
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
lean_dec(v___y_2200_);
lean_dec_ref(v___y_2199_);
return v_res_2205_;
}
}
static lean_object* _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; 
v___x_2209_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__1));
v___x_2210_ = l_Lean_stringToMessageData(v___x_2209_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1(lean_object* v_eqFVarId_2211_, lean_object* v_mvarId_2212_, lean_object* v_subst_2213_, lean_object* v_acyclic_2214_, lean_object* v_caseName_x3f_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
lean_object* v___x_2221_; 
lean_inc(v_eqFVarId_2211_);
v___x_2221_ = l_Lean_FVarId_getDecl___redArg(v_eqFVarId_2211_, v___y_2216_, v___y_2218_, v___y_2219_);
if (lean_obj_tag(v___x_2221_) == 0)
{
lean_object* v_a_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v_a_2222_ = lean_ctor_get(v___x_2221_, 0);
lean_inc(v_a_2222_);
lean_dec_ref_known(v___x_2221_, 1);
v___x_2223_ = l_Lean_LocalDecl_type(v_a_2222_);
v___x_2224_ = l_Lean_Expr_isHEq(v___x_2223_);
if (v___x_2224_ == 0)
{
lean_object* v___x_2225_; lean_object* v___x_2226_; uint8_t v___x_2227_; 
v___x_2225_ = ((lean_object*)(l_Lean_Meta_unifyEq_x3f___lam__1___closed__0));
v___x_2226_ = lean_unsigned_to_nat(3u);
v___x_2227_ = l_Lean_Expr_isAppOfArity(v___x_2223_, v___x_2225_, v___x_2226_);
if (v___x_2227_ == 0)
{
lean_object* v___x_2228_; lean_object* v___x_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; 
lean_dec(v_a_2222_);
lean_dec(v_caseName_x3f_2215_);
lean_dec_ref(v_acyclic_2214_);
lean_dec(v_subst_2213_);
lean_dec(v_mvarId_2212_);
lean_dec(v_eqFVarId_2211_);
v___x_2228_ = lean_obj_once(&l_Lean_Meta_unifyEq_x3f___lam__1___closed__2, &l_Lean_Meta_unifyEq_x3f___lam__1___closed__2_once, _init_l_Lean_Meta_unifyEq_x3f___lam__1___closed__2);
v___x_2229_ = l_Lean_indentExpr(v___x_2223_);
v___x_2230_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2230_, 0, v___x_2228_);
lean_ctor_set(v___x_2230_, 1, v___x_2229_);
v___x_2231_ = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq_spec__1___redArg(v___x_2230_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
return v___x_2231_;
}
else
{
lean_object* v___x_2232_; lean_object* v___f_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; lean_object* v_a_2238_; lean_object* v___x_2239_; 
v___x_2232_ = lean_box(v___x_2227_);
lean_inc(v_subst_2213_);
lean_inc(v_a_2222_);
lean_inc(v_eqFVarId_2211_);
lean_inc(v_mvarId_2212_);
v___f_2233_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__0___boxed), 12, 5);
lean_closure_set(v___f_2233_, 0, v_mvarId_2212_);
lean_closure_set(v___f_2233_, 1, v_eqFVarId_2211_);
lean_closure_set(v___f_2233_, 2, v___x_2232_);
lean_closure_set(v___f_2233_, 3, v_a_2222_);
lean_closure_set(v___f_2233_, 4, v_subst_2213_);
v___x_2234_ = l_Lean_Expr_appFn_x21(v___x_2223_);
v___x_2235_ = l_Lean_Expr_appArg_x21(v___x_2234_);
lean_dec_ref(v___x_2234_);
v___x_2236_ = l_Lean_Expr_appArg_x21(v___x_2223_);
lean_dec_ref(v___x_2223_);
lean_inc_ref(v___x_2235_);
v___x_2237_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_2235_, v___y_2217_);
v_a_2238_ = lean_ctor_get(v___x_2237_, 0);
lean_inc(v_a_2238_);
lean_dec_ref(v___x_2237_);
lean_inc_ref(v___x_2236_);
v___x_2239_ = l_Lean_instantiateMVars___at___00Lean_Meta_unifyEq_x3f_spec__1___redArg(v___x_2236_, v___y_2217_);
if (lean_obj_tag(v_a_2238_) == 1)
{
lean_object* v_a_2240_; 
lean_dec_ref(v___f_2233_);
lean_dec(v_caseName_x3f_2215_);
v_a_2240_ = lean_ctor_get(v___x_2239_, 0);
lean_inc(v_a_2240_);
lean_dec_ref(v___x_2239_);
if (lean_obj_tag(v_a_2240_) == 1)
{
lean_object* v_fvarId_2241_; lean_object* v_fvarId_2242_; lean_object* v___x_2243_; 
v_fvarId_2241_ = lean_ctor_get(v_a_2238_, 0);
lean_inc(v_fvarId_2241_);
lean_dec_ref_known(v_a_2238_, 1);
v_fvarId_2242_ = lean_ctor_get(v_a_2240_, 0);
lean_inc(v_fvarId_2242_);
lean_dec_ref_known(v_a_2240_, 1);
v___x_2243_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_2241_, v___y_2216_, v___y_2218_, v___y_2219_);
if (lean_obj_tag(v___x_2243_) == 0)
{
lean_object* v_a_2244_; lean_object* v___x_2245_; 
v_a_2244_ = lean_ctor_get(v___x_2243_, 0);
lean_inc(v_a_2244_);
lean_dec_ref_known(v___x_2243_, 1);
v___x_2245_ = l_Lean_FVarId_getDecl___redArg(v_fvarId_2242_, v___y_2216_, v___y_2218_, v___y_2219_);
if (lean_obj_tag(v___x_2245_) == 0)
{
lean_object* v_a_2246_; lean_object* v___x_2247_; lean_object* v___x_2248_; uint8_t v___x_2249_; lean_object* v___x_2250_; 
v_a_2246_ = lean_ctor_get(v___x_2245_, 0);
lean_inc(v_a_2246_);
lean_dec_ref_known(v___x_2245_, 1);
v___x_2247_ = l_Lean_LocalDecl_index(v_a_2244_);
lean_dec(v_a_2244_);
v___x_2248_ = l_Lean_LocalDecl_index(v_a_2246_);
lean_dec(v_a_2246_);
v___x_2249_ = lean_nat_dec_lt(v___x_2247_, v___x_2248_);
lean_dec(v___x_2248_);
lean_dec(v___x_2247_);
v___x_2250_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2212_, v_eqFVarId_2211_, v_subst_2213_, v_acyclic_2214_, v_a_2222_, v___x_2235_, v___x_2236_, v___x_2249_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v_a_2222_);
return v___x_2250_;
}
else
{
lean_object* v_a_2251_; lean_object* v___x_2253_; uint8_t v_isShared_2254_; uint8_t v_isSharedCheck_2258_; 
lean_dec(v_a_2244_);
lean_dec_ref(v___x_2236_);
lean_dec_ref(v___x_2235_);
lean_dec(v_a_2222_);
lean_dec_ref(v_acyclic_2214_);
lean_dec(v_subst_2213_);
lean_dec(v_mvarId_2212_);
lean_dec(v_eqFVarId_2211_);
v_a_2251_ = lean_ctor_get(v___x_2245_, 0);
v_isSharedCheck_2258_ = !lean_is_exclusive(v___x_2245_);
if (v_isSharedCheck_2258_ == 0)
{
v___x_2253_ = v___x_2245_;
v_isShared_2254_ = v_isSharedCheck_2258_;
goto v_resetjp_2252_;
}
else
{
lean_inc(v_a_2251_);
lean_dec(v___x_2245_);
v___x_2253_ = lean_box(0);
v_isShared_2254_ = v_isSharedCheck_2258_;
goto v_resetjp_2252_;
}
v_resetjp_2252_:
{
lean_object* v___x_2256_; 
if (v_isShared_2254_ == 0)
{
v___x_2256_ = v___x_2253_;
goto v_reusejp_2255_;
}
else
{
lean_object* v_reuseFailAlloc_2257_; 
v_reuseFailAlloc_2257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2257_, 0, v_a_2251_);
v___x_2256_ = v_reuseFailAlloc_2257_;
goto v_reusejp_2255_;
}
v_reusejp_2255_:
{
return v___x_2256_;
}
}
}
}
else
{
lean_object* v_a_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2266_; 
lean_dec(v_fvarId_2242_);
lean_dec_ref(v___x_2236_);
lean_dec_ref(v___x_2235_);
lean_dec(v_a_2222_);
lean_dec_ref(v_acyclic_2214_);
lean_dec(v_subst_2213_);
lean_dec(v_mvarId_2212_);
lean_dec(v_eqFVarId_2211_);
v_a_2259_ = lean_ctor_get(v___x_2243_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v___x_2243_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2261_ = v___x_2243_;
v_isShared_2262_ = v_isSharedCheck_2266_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_a_2259_);
lean_dec(v___x_2243_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2266_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2264_; 
if (v_isShared_2262_ == 0)
{
v___x_2264_ = v___x_2261_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_a_2259_);
v___x_2264_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
return v___x_2264_;
}
}
}
}
else
{
lean_object* v___x_2267_; 
lean_dec_ref_known(v_a_2238_, 1);
lean_dec(v_a_2240_);
v___x_2267_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2212_, v_eqFVarId_2211_, v_subst_2213_, v_acyclic_2214_, v_a_2222_, v___x_2235_, v___x_2236_, v___x_2224_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v_a_2222_);
return v___x_2267_;
}
}
else
{
lean_object* v_a_2268_; lean_object* v___x_2270_; uint8_t v_isShared_2271_; uint8_t v_isSharedCheck_2307_; 
v_a_2268_ = lean_ctor_get(v___x_2239_, 0);
v_isSharedCheck_2307_ = !lean_is_exclusive(v___x_2239_);
if (v_isSharedCheck_2307_ == 0)
{
v___x_2270_ = v___x_2239_;
v_isShared_2271_ = v_isSharedCheck_2307_;
goto v_resetjp_2269_;
}
else
{
lean_inc(v_a_2268_);
lean_dec(v___x_2239_);
v___x_2270_ = lean_box(0);
v_isShared_2271_ = v_isSharedCheck_2307_;
goto v_resetjp_2269_;
}
v_resetjp_2269_:
{
if (lean_obj_tag(v_a_2268_) == 1)
{
lean_object* v___x_2272_; 
lean_dec_ref_known(v_a_2268_, 1);
lean_del_object(v___x_2270_);
lean_dec(v_a_2238_);
lean_dec_ref(v___f_2233_);
lean_dec(v_caseName_x3f_2215_);
v___x_2272_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_substEq(v_mvarId_2212_, v_eqFVarId_2211_, v_subst_2213_, v_acyclic_2214_, v_a_2222_, v___x_2235_, v___x_2236_, v___x_2227_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v_a_2222_);
return v___x_2272_;
}
else
{
lean_object* v___x_2273_; 
lean_dec_ref(v___x_2236_);
lean_dec_ref(v___x_2235_);
lean_dec_ref(v_acyclic_2214_);
lean_inc(v_a_2268_);
lean_inc(v_a_2238_);
v___x_2273_ = l_Lean_Meta_isExprDefEq(v_a_2238_, v_a_2268_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
if (lean_obj_tag(v___x_2273_) == 0)
{
lean_object* v_a_2274_; uint8_t v___x_2275_; 
v_a_2274_ = lean_ctor_get(v___x_2273_, 0);
lean_inc(v_a_2274_);
lean_dec_ref_known(v___x_2273_, 1);
v___x_2275_ = lean_unbox(v_a_2274_);
lean_dec(v_a_2274_);
if (v___x_2275_ == 0)
{
lean_object* v___x_2276_; 
lean_del_object(v___x_2270_);
v___x_2276_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_unifyEq_x3f_injection(v_mvarId_2212_, v_eqFVarId_2211_, v_subst_2213_, v_caseName_x3f_2215_, v_a_2222_, v___f_2233_, v_a_2238_, v_a_2268_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v_a_2222_);
return v___x_2276_;
}
else
{
lean_object* v___x_2277_; 
lean_dec(v_a_2268_);
lean_dec(v_a_2238_);
lean_dec_ref(v___f_2233_);
lean_dec(v_a_2222_);
lean_dec(v_caseName_x3f_2215_);
v___x_2277_ = l_Lean_MVarId_clear(v_mvarId_2212_, v_eqFVarId_2211_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
if (lean_obj_tag(v___x_2277_) == 0)
{
lean_object* v_a_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2290_; 
v_a_2278_ = lean_ctor_get(v___x_2277_, 0);
v_isSharedCheck_2290_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2290_ == 0)
{
v___x_2280_ = v___x_2277_;
v_isShared_2281_ = v_isSharedCheck_2290_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_a_2278_);
lean_dec(v___x_2277_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2290_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2285_; 
v___x_2282_ = lean_unsigned_to_nat(0u);
v___x_2283_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2283_, 0, v_a_2278_);
lean_ctor_set(v___x_2283_, 1, v_subst_2213_);
lean_ctor_set(v___x_2283_, 2, v___x_2282_);
if (v_isShared_2271_ == 0)
{
lean_ctor_set_tag(v___x_2270_, 1);
lean_ctor_set(v___x_2270_, 0, v___x_2283_);
v___x_2285_ = v___x_2270_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2283_);
v___x_2285_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
lean_object* v___x_2287_; 
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 0, v___x_2285_);
v___x_2287_ = v___x_2280_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
else
{
lean_object* v_a_2291_; lean_object* v___x_2293_; uint8_t v_isShared_2294_; uint8_t v_isSharedCheck_2298_; 
lean_del_object(v___x_2270_);
lean_dec(v_subst_2213_);
v_a_2291_ = lean_ctor_get(v___x_2277_, 0);
v_isSharedCheck_2298_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2298_ == 0)
{
v___x_2293_ = v___x_2277_;
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
else
{
lean_inc(v_a_2291_);
lean_dec(v___x_2277_);
v___x_2293_ = lean_box(0);
v_isShared_2294_ = v_isSharedCheck_2298_;
goto v_resetjp_2292_;
}
v_resetjp_2292_:
{
lean_object* v___x_2296_; 
if (v_isShared_2294_ == 0)
{
v___x_2296_ = v___x_2293_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_a_2291_);
v___x_2296_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
return v___x_2296_;
}
}
}
}
}
else
{
lean_object* v_a_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2306_; 
lean_del_object(v___x_2270_);
lean_dec(v_a_2268_);
lean_dec(v_a_2238_);
lean_dec_ref(v___f_2233_);
lean_dec(v_a_2222_);
lean_dec(v_caseName_x3f_2215_);
lean_dec(v_subst_2213_);
lean_dec(v_mvarId_2212_);
lean_dec(v_eqFVarId_2211_);
v_a_2299_ = lean_ctor_get(v___x_2273_, 0);
v_isSharedCheck_2306_ = !lean_is_exclusive(v___x_2273_);
if (v_isSharedCheck_2306_ == 0)
{
v___x_2301_ = v___x_2273_;
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_a_2299_);
lean_dec(v___x_2273_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2306_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v___x_2304_; 
if (v_isShared_2302_ == 0)
{
v___x_2304_ = v___x_2301_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_a_2299_);
v___x_2304_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
return v___x_2304_;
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
lean_object* v___x_2308_; 
lean_dec_ref(v___x_2223_);
lean_dec(v_caseName_x3f_2215_);
lean_dec_ref(v_acyclic_2214_);
lean_dec(v_eqFVarId_2211_);
v___x_2308_ = l___private_Lean_Meta_Tactic_UnifyEq_0__Lean_Meta_heqToEq_x27(v_mvarId_2212_, v_a_2222_, v___y_2216_, v___y_2217_, v___y_2218_, v___y_2219_);
lean_dec(v_a_2222_);
if (lean_obj_tag(v___x_2308_) == 0)
{
lean_object* v_a_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2319_; 
v_a_2309_ = lean_ctor_get(v___x_2308_, 0);
v_isSharedCheck_2319_ = !lean_is_exclusive(v___x_2308_);
if (v_isSharedCheck_2319_ == 0)
{
v___x_2311_ = v___x_2308_;
v_isShared_2312_ = v_isSharedCheck_2319_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_a_2309_);
lean_dec(v___x_2308_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2319_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2317_; 
v___x_2313_ = lean_unsigned_to_nat(1u);
v___x_2314_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2314_, 0, v_a_2309_);
lean_ctor_set(v___x_2314_, 1, v_subst_2213_);
lean_ctor_set(v___x_2314_, 2, v___x_2313_);
v___x_2315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2314_);
if (v_isShared_2312_ == 0)
{
lean_ctor_set(v___x_2311_, 0, v___x_2315_);
v___x_2317_ = v___x_2311_;
goto v_reusejp_2316_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v___x_2315_);
v___x_2317_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2316_;
}
v_reusejp_2316_:
{
return v___x_2317_;
}
}
}
else
{
lean_object* v_a_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
lean_dec(v_subst_2213_);
v_a_2320_ = lean_ctor_get(v___x_2308_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v___x_2308_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v___x_2308_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_a_2320_);
lean_dec(v___x_2308_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_a_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
}
}
else
{
lean_object* v_a_2328_; lean_object* v___x_2330_; uint8_t v_isShared_2331_; uint8_t v_isSharedCheck_2335_; 
lean_dec(v_caseName_x3f_2215_);
lean_dec_ref(v_acyclic_2214_);
lean_dec(v_subst_2213_);
lean_dec(v_mvarId_2212_);
lean_dec(v_eqFVarId_2211_);
v_a_2328_ = lean_ctor_get(v___x_2221_, 0);
v_isSharedCheck_2335_ = !lean_is_exclusive(v___x_2221_);
if (v_isSharedCheck_2335_ == 0)
{
v___x_2330_ = v___x_2221_;
v_isShared_2331_ = v_isSharedCheck_2335_;
goto v_resetjp_2329_;
}
else
{
lean_inc(v_a_2328_);
lean_dec(v___x_2221_);
v___x_2330_ = lean_box(0);
v_isShared_2331_ = v_isSharedCheck_2335_;
goto v_resetjp_2329_;
}
v_resetjp_2329_:
{
lean_object* v___x_2333_; 
if (v_isShared_2331_ == 0)
{
v___x_2333_ = v___x_2330_;
goto v_reusejp_2332_;
}
else
{
lean_object* v_reuseFailAlloc_2334_; 
v_reuseFailAlloc_2334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2334_, 0, v_a_2328_);
v___x_2333_ = v_reuseFailAlloc_2334_;
goto v_reusejp_2332_;
}
v_reusejp_2332_:
{
return v___x_2333_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___lam__1___boxed(lean_object* v_eqFVarId_2336_, lean_object* v_mvarId_2337_, lean_object* v_subst_2338_, lean_object* v_acyclic_2339_, lean_object* v_caseName_x3f_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_){
_start:
{
lean_object* v_res_2346_; 
v_res_2346_ = l_Lean_Meta_unifyEq_x3f___lam__1(v_eqFVarId_2336_, v_mvarId_2337_, v_subst_2338_, v_acyclic_2339_, v_caseName_x3f_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_);
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
return v_res_2346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f(lean_object* v_mvarId_2347_, lean_object* v_eqFVarId_2348_, lean_object* v_subst_2349_, lean_object* v_acyclic_2350_, lean_object* v_caseName_x3f_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___f_2357_; lean_object* v___x_2358_; 
lean_inc(v_mvarId_2347_);
v___f_2357_ = lean_alloc_closure((void*)(l_Lean_Meta_unifyEq_x3f___lam__1___boxed), 10, 5);
lean_closure_set(v___f_2357_, 0, v_eqFVarId_2348_);
lean_closure_set(v___f_2357_, 1, v_mvarId_2347_);
lean_closure_set(v___f_2357_, 2, v_subst_2349_);
lean_closure_set(v___f_2357_, 3, v_acyclic_2350_);
lean_closure_set(v___f_2357_, 4, v_caseName_x3f_2351_);
v___x_2358_ = l_Lean_MVarId_withContext___at___00Lean_Meta_unifyEq_x3f_spec__2___redArg(v_mvarId_2347_, v___f_2357_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unifyEq_x3f___boxed(lean_object* v_mvarId_2359_, lean_object* v_eqFVarId_2360_, lean_object* v_subst_2361_, lean_object* v_acyclic_2362_, lean_object* v_caseName_x3f_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_){
_start:
{
lean_object* v_res_2369_; 
v_res_2369_ = l_Lean_Meta_unifyEq_x3f(v_mvarId_2359_, v_eqFVarId_2360_, v_subst_2361_, v_acyclic_2362_, v_caseName_x3f_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_);
lean_dec(v_a_2367_);
lean_dec_ref(v_a_2366_);
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
return v_res_2369_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Injection(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_StringLitProof(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Internal_Linear(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Char_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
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
