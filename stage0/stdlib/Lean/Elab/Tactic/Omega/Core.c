// Lean compiler output
// Module: Lean.Elab.Tactic.Omega.Core
// Imports: public import Lean.Elab.Tactic.Omega.OmegaM public import Lean.Elab.Tactic.Omega.MinNatAbs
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
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Omega_IntList_get(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Omega_Constraint_combo(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Omega_Constraint_scale(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Omega_tidy_x3f(lean_object*);
lean_object* l_Lean_Omega_tidy(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_Omega_Constraint_isImpossible(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t l_Lean_Omega_Constraint_isExact(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Omega_instBEqConstraint_beq(lean_object*, lean_object*);
lean_object* l_Lean_Omega_Constraint_exact(lean_object*);
lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* l_Int_instDecidableEq___boxed(lean_object*, lean_object*);
uint8_t l_instDecidableEqList___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Omega_Constraint_combine(lean_object*, lean_object*);
uint8_t l_Lean_Omega_instDecidableEqConstraint_decEq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Elab_Tactic_Omega_List_minNatAbs(lean_object*);
lean_object* l_Lean_Elab_Tactic_Omega_List_maxNatAbs(lean_object*);
lean_object* l_Lean_Elab_Tactic_Omega_lookup(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Omega_bmod__coeffs(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_bmod(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Int_sign(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_paren(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkSorry(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_List_toString___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* l_Int_repr___boxed(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_Lean_instToExprInt;
lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instToStringString___lam__0___boxed(lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__0_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "omega"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__0_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__0_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__0_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 155, 144, 136, 132, 122, 189, 157)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__2_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__2_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__2_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__3_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__2_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__3_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__3_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__5_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__3_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__5_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__5_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__7_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__5_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__7_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__7_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__9_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__7_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(133, 58, 227, 168, 195, 28, 19, 75)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__9_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__9_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Omega"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__11_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__9_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 2, 97, 20, 0, 190, 151, 121)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__11_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__11_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__12_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Core"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__12_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__12_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__13_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__11_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__12_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 127, 112, 137, 173, 73, 6, 123)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__13_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__13_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__14_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__13_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(163, 175, 232, 83, 151, 83, 109, 118)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__14_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__14_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__15_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__14_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(238, 106, 137, 58, 220, 39, 120, 132)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__15_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__15_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__16_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__15_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 56, 156, 139, 49, 21, 86, 208)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__16_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__16_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__17_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__16_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(121, 168, 28, 9, 214, 33, 222, 145)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__17_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__17_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__18_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__17_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(186, 182, 253, 204, 178, 225, 195, 63)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__18_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__18_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__19_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__19_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__19_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__20_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__18_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__19_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 195, 243, 156, 202, 148, 124, 21)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__20_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__20_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__21_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__21_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__21_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__22_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__20_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__21_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(42, 37, 81, 161, 75, 125, 164, 210)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__22_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__22_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__23_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__22_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(171, 132, 243, 134, 151, 208, 115, 86)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__23_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__23_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__24_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__23_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__6_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(189, 16, 5, 112, 31, 217, 215, 56)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__24_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__24_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__25_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__24_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(228, 198, 87, 252, 181, 197, 254, 4)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__25_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__25_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__26_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__25_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(123, 202, 173, 43, 15, 49, 145, 122)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__26_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__26_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__27_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__26_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__12_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(19, 223, 148, 224, 253, 48, 85, 158)}};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__27_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__27_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__29_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__29_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__29_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__31_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__31_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__31_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LinearCombo"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 132, 214, 18, 187, 72, 22, 121)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 33, 22, 173, 105, 76, 89, 153)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__13_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__18_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__19 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__19_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__18_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__19_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(157, 132, 214, 18, 187, 72, 22, 121)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Constraint"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(84, 129, 254, 203, 24, 254, 72, 35)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7;
static const lean_string_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__8_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0_value;
static const lean_string_object l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1_value;
static const lean_ctor_object l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2 = (const lean_object*)&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3;
static lean_once_cell_t l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "• "};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\n  "};
static const lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1_value;
static const lean_string_object l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2 = (const lean_object*)&l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ∈ "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ": assumption "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 7, .m_data = "(-∞, ∞)"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "(-∞, "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = ", ∞)"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "{"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "∅"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ": tidying up:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = ": combination of:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__11_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " * x + "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__12_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " * y combo of:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__13_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ": bmod with m="};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__14_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " and i="};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__15_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_toString___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " of:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString___closed__16 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_toString___closed__16_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_instToString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "tidy_sat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 191, 70, 188, 16, 136, 82, 137)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "combine_sat'"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 94, 145, 248, 63, 179, 150, 35)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "combo_sat'"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(174, 91, 1, 2, 53, 174, 185, 82)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__1_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__4_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLENat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(211, 47, 64, 46, 87, 101, 57, 105)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Coeffs"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "length"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__10_value),LEAN_SCALAR_PTR_LITERAL(200, 12, 56, 206, 160, 32, 217, 148)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__11_value),LEAN_SCALAR_PTR_LITERAL(170, 70, 58, 212, 39, 249, 136, 90)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "get"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__10_value),LEAN_SCALAR_PTR_LITERAL(200, 12, 56, 206, 160, 32, 217, 148)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__14_value),LEAN_SCALAR_PTR_LITERAL(90, 92, 99, 234, 53, 138, 153, 24)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "bmod_div_term"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__17_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__17_value),LEAN_SCALAR_PTR_LITERAL(146, 160, 30, 167, 226, 78, 110, 197)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "bmod_sat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__20_value),LEAN_SCALAR_PTR_LITERAL(53, 80, 238, 64, 134, 240, 94, 90)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0(lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Fact_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Fact_instToString___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Fact_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Omega_Fact_instToString = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Fact_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_tidy(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_combo(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2_value;
static const lean_array_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__6_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__7_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticRfl"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__8_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__8_value),LEAN_SCALAR_PTR_LITERAL(201, 188, 173, 198, 169, 252, 183, 45)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "impossible"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__3_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__4_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__5_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__6_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__1_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__2_value)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__8_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__3_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__4_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__5_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__6_value)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__9_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__7_value)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_repr___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1_value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__2_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__0_value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "isImpossible"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(102, 130, 136, 130, 117, 192, 112, 247)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__3_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "not_sat'_of_isImpossible"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__7_value),LEAN_SCALAR_PTR_LITERAL(98, 38, 67, 93, 24, 197, 229, 14)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addConstraint(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality___boxed(lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Invalid constraint, expected an equation."};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "When solving hard equality, new atom had been seen before!"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "When solving hard equality, there were unexpected new facts!"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEqualities___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "addInequality_sat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(83, 20, 9, 160, 52, 15, 198, 221)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "addEquality_sat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__4_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__10_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(28, 192, 152, 239, 193, 179, 196, 197)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(88, 42, 95, 243, 198, 248, 249, 159)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addInequalities_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequalities(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addEqualities_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEqualities(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "Fourier-Motzkin elimination data for variable "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 14, .m_data = "• irrelevant: "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 15, .m_data = "• lowerBounds: "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 15, .m_data = "• upperBounds: "};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1_value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToString___closed__1_value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringString___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2, .m_arity = 4, .m_num_fixed = 3, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__0_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__1_value),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__2_value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___closed__3_value;
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData(lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Selected variable "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1_value;
static lean_once_cell_t l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2;
static lean_once_cell_t l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3;
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__4 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__4_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__value)} };
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "Selecting variable to eliminate from (idx, size, exact) triples:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Running Fourier-Motzkin elimination on:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Running omega on:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = lean_unsigned_to_nat(3193685152u);
v___x_67_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__27_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_68_ = l_Lean_Name_num___override(v___x_67_, v___x_66_);
return v___x_68_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__29_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_71_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_, &l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__28_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_);
v___x_72_ = l_Lean_Name_str___override(v___x_71_, v___x_70_);
return v___x_72_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v___x_74_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__31_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_75_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_, &l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__30_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_);
v___x_76_ = l_Lean_Name_str___override(v___x_75_, v___x_74_);
return v___x_76_;
}
}
static lean_object* _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_77_ = lean_unsigned_to_nat(2u);
v___x_78_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_, &l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__32_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_);
v___x_79_ = l_Lean_Name_num___override(v___x_78_, v___x_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_81_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_82_ = 0;
v___x_83_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_, &l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_);
v___x_84_ = l_Lean_registerTraceClass(v___x_81_, v___x_82_, v___x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2____boxed(lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_();
return v_res_86_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_box(0);
v___x_95_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2));
v___x_96_ = l_Lean_Expr_const___override(v___x_95_, v___x_94_);
return v___x_96_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v_type_102_; 
v___x_100_ = lean_box(0);
v___x_101_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__5));
v_type_102_ = l_Lean_Expr_const___override(v___x_101_, v___x_100_);
return v_type_102_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11(void){
_start:
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; 
v___x_111_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_112_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9));
v___x_113_ = l_Lean_mkConst(v___x_112_, v___x_111_);
return v___x_113_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12(void){
_start:
{
lean_object* v_type_114_; lean_object* v___x_115_; lean_object* v_nil_116_; 
v_type_114_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_115_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11);
v_nil_116_ = l_Lean_Expr_app___override(v___x_115_, v_type_114_);
return v_nil_116_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_121_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_122_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14));
v___x_123_ = l_Lean_mkConst(v___x_122_, v___x_121_);
return v___x_123_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16(void){
_start:
{
lean_object* v_type_124_; lean_object* v___x_125_; lean_object* v_cons_126_; 
v_type_124_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_125_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15);
v_cons_126_ = l_Lean_Expr_app___override(v___x_125_, v_type_124_);
return v_cons_126_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = lean_unsigned_to_nat(0u);
v___x_128_ = lean_nat_to_int(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = lean_unsigned_to_nat(0u);
v___x_135_ = l_Lean_Level_ofNat(v___x_134_);
return v___x_135_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_136_ = lean_box(0);
v___x_137_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21);
v___x_138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_137_);
lean_ctor_set(v___x_138_, 1, v___x_136_);
return v___x_138_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_139_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22);
v___x_140_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20));
v___x_141_ = l_Lean_Expr_const___override(v___x_140_, v___x_139_);
return v___x_141_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26(void){
_start:
{
lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_146_ = lean_box(0);
v___x_147_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25));
v___x_148_ = l_Lean_Expr_const___override(v___x_147_, v___x_146_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0(lean_object* v___x_149_, lean_object* v_lc_150_){
_start:
{
lean_object* v_const_151_; lean_object* v_coeffs_152_; lean_object* v___x_153_; lean_object* v___y_155_; lean_object* v___x_161_; uint8_t v___x_162_; 
v_const_151_ = lean_ctor_get(v_lc_150_, 0);
lean_inc(v_const_151_);
v_coeffs_152_ = lean_ctor_get(v_lc_150_, 1);
lean_inc(v_coeffs_152_);
lean_dec_ref(v_lc_150_);
v___x_153_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3);
v___x_161_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_162_ = lean_int_dec_le(v___x_161_, v_const_151_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_163_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_164_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_165_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_166_ = lean_int_neg(v_const_151_);
lean_dec(v_const_151_);
v___x_167_ = l_Int_toNat(v___x_166_);
lean_dec(v___x_166_);
v___x_168_ = l_Lean_instToExprInt_mkNat(v___x_167_);
v___x_169_ = l_Lean_mkApp3(v___x_163_, v___x_164_, v___x_165_, v___x_168_);
v___y_155_ = v___x_169_;
goto v___jp_154_;
}
else
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = l_Int_toNat(v_const_151_);
lean_dec(v_const_151_);
v___x_171_ = l_Lean_instToExprInt_mkNat(v___x_170_);
v___y_155_ = v___x_171_;
goto v___jp_154_;
}
v___jp_154_:
{
lean_object* v_nil_156_; lean_object* v___x_157_; lean_object* v_cons_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v_nil_156_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v___x_157_ = l_Lean_Expr_app___override(v___x_153_, v___y_155_);
v_cons_158_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_159_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_149_, v_nil_156_, v_cons_158_, v_coeffs_152_);
v___x_160_ = l_Lean_Expr_app___override(v___x_157_, v___x_159_);
return v___x_160_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0(void){
_start:
{
lean_object* v___x_172_; lean_object* v___f_173_; 
v___x_172_ = l_Lean_instToExprInt;
v___f_173_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0), 2, 1);
lean_closure_set(v___f_173_, 0, v___x_172_);
return v___f_173_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2(void){
_start:
{
lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_178_ = lean_box(0);
v___x_179_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1));
v___x_180_ = l_Lean_Expr_const___override(v___x_179_, v___x_178_);
return v___x_180_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3(void){
_start:
{
lean_object* v___x_181_; lean_object* v___f_182_; lean_object* v___x_183_; 
v___x_181_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2);
v___f_182_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0);
v___x_183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_183_, 0, v___f_182_);
lean_ctor_set(v___x_183_, 1, v___x_181_);
return v___x_183_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo(void){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_191_ = lean_box(0);
v___x_192_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1));
v___x_193_ = l_Lean_Expr_const___override(v___x_192_, v___x_191_);
return v___x_193_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_199_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_200_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5));
v___x_201_ = l_Lean_mkConst(v___x_200_, v___x_199_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7(void){
_start:
{
lean_object* v_type_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v_type_202_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_203_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_204_ = l_Lean_Expr_app___override(v___x_203_, v_type_202_);
return v___x_204_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10(void){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_209_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_210_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9));
v___x_211_ = l_Lean_mkConst(v___x_210_, v___x_209_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0(lean_object* v_s_212_){
_start:
{
lean_object* v_lowerBound_213_; lean_object* v_upperBound_214_; lean_object* v___x_215_; lean_object* v_type_216_; lean_object* v___y_218_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_224_; 
v_lowerBound_213_ = lean_ctor_get(v_s_212_, 0);
v_upperBound_214_ = lean_ctor_get(v_s_212_, 1);
v___x_215_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_216_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_213_))
{
lean_object* v_val_241_; lean_object* v___x_242_; lean_object* v___y_244_; lean_object* v___x_246_; uint8_t v___x_247_; 
v_val_241_ = lean_ctor_get(v_lowerBound_213_, 0);
v___x_242_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_246_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_247_ = lean_int_dec_le(v___x_246_, v_val_241_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_248_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_249_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_250_ = lean_int_neg(v_val_241_);
v___x_251_ = l_Int_toNat(v___x_250_);
lean_dec(v___x_250_);
v___x_252_ = l_Lean_instToExprInt_mkNat(v___x_251_);
v___x_253_ = l_Lean_mkApp3(v___x_248_, v_type_216_, v___x_249_, v___x_252_);
v___y_244_ = v___x_253_;
goto v___jp_243_;
}
else
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = l_Int_toNat(v_val_241_);
v___x_255_ = l_Lean_instToExprInt_mkNat(v___x_254_);
v___y_244_ = v___x_255_;
goto v___jp_243_;
}
v___jp_243_:
{
lean_object* v___x_245_; 
v___x_245_ = l_Lean_mkAppB(v___x_242_, v_type_216_, v___y_244_);
v___y_224_ = v___x_245_;
goto v___jp_223_;
}
}
else
{
lean_object* v___x_240_; 
v___x_240_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_224_ = v___x_240_;
goto v___jp_223_;
}
v___jp_217_:
{
lean_object* v___x_221_; lean_object* v___x_222_; 
lean_inc_ref(v___y_218_);
v___x_221_ = l_Lean_mkAppB(v___y_218_, v_type_216_, v___y_220_);
v___x_222_ = l_Lean_Expr_app___override(v___y_219_, v___x_221_);
return v___x_222_;
}
v___jp_223_:
{
lean_object* v___x_225_; 
v___x_225_ = l_Lean_Expr_app___override(v___x_215_, v___y_224_);
if (!lean_is_scalar(v_upperBound_214_))
{
lean_object* v_val_228_; lean_object* v___x_229_; lean_object* v___x_230_; uint8_t v___x_231_; 
v_val_228_ = lean_ctor_get(v_upperBound_214_, 0);
v___x_229_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_230_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_231_ = lean_int_dec_le(v___x_230_, v_val_228_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_232_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_233_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_234_ = lean_int_neg(v_val_228_);
v___x_235_ = l_Int_toNat(v___x_234_);
lean_dec(v___x_234_);
v___x_236_ = l_Lean_instToExprInt_mkNat(v___x_235_);
v___x_237_ = l_Lean_mkApp3(v___x_232_, v_type_216_, v___x_233_, v___x_236_);
v___y_218_ = v___x_229_;
v___y_219_ = v___x_225_;
v___y_220_ = v___x_237_;
goto v___jp_217_;
}
else
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = l_Int_toNat(v_val_228_);
v___x_239_ = l_Lean_instToExprInt_mkNat(v___x_238_);
v___y_218_ = v___x_229_;
v___y_219_ = v___x_225_;
v___y_220_ = v___x_239_;
goto v___jp_217_;
}
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_227_ = l_Lean_Expr_app___override(v___x_225_, v___x_226_);
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed(lean_object* v_s_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0(v_s_256_);
lean_dec_ref(v_s_256_);
return v_res_257_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2(void){
_start:
{
lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_263_ = lean_box(0);
v___x_264_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1));
v___x_265_ = l_Lean_Expr_const___override(v___x_264_, v___x_263_);
return v___x_265_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3(void){
_start:
{
lean_object* v___x_266_; lean_object* v___f_267_; lean_object* v___x_268_; 
v___x_266_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2);
v___f_267_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__0));
v___x_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_268_, 0, v___f_267_);
lean_ctor_set(v___x_268_, 1, v___x_266_);
return v___x_268_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint(void){
_start:
{
lean_object* v___x_269_; 
v___x_269_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg(lean_object* v_x_270_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = lean_obj_tag_nat(v_x_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg___boxed(lean_object* v_x_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg(v_x_272_);
lean_dec_ref(v_x_272_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl(lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_x_276_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_obj_tag_nat(v_x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___boxed(lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_x_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl(v_a_278_, v_a_279_, v_x_280_);
lean_dec_ref(v_x_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
return v_res_281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(lean_object* v_t_282_, lean_object* v_k_283_){
_start:
{
switch(lean_ptr_tag(v_t_282_))
{
case 0:
{
lean_object* v_s_284_; lean_object* v_x_285_; lean_object* v_i_286_; lean_object* v___x_287_; 
v_s_284_ = lean_ctor_get(v_t_282_, 0);
lean_inc_ref(v_s_284_);
v_x_285_ = lean_ctor_get(v_t_282_, 1);
lean_inc(v_x_285_);
v_i_286_ = lean_ctor_get(v_t_282_, 2);
lean_inc(v_i_286_);
lean_dec_ref_known(v_t_282_, 3);
v___x_287_ = lean_apply_3(v_k_283_, v_s_284_, v_x_285_, v_i_286_);
return v___x_287_;
}
case 1:
{
lean_object* v_s_288_; lean_object* v_c_289_; lean_object* v_j_290_; lean_object* v___x_291_; 
v_s_288_ = lean_ctor_get(v_t_282_, 0);
lean_inc_ref(v_s_288_);
v_c_289_ = lean_ctor_get(v_t_282_, 1);
lean_inc(v_c_289_);
v_j_290_ = lean_ctor_get(v_t_282_, 2);
lean_inc_ref(v_j_290_);
lean_dec_ref_known(v_t_282_, 3);
v___x_291_ = lean_apply_3(v_k_283_, v_s_288_, v_c_289_, v_j_290_);
return v___x_291_;
}
case 2:
{
lean_object* v_s_292_; lean_object* v_t_293_; lean_object* v_c_294_; lean_object* v_j_295_; lean_object* v_k_296_; lean_object* v___x_297_; 
v_s_292_ = lean_ctor_get(v_t_282_, 0);
lean_inc_ref(v_s_292_);
v_t_293_ = lean_ctor_get(v_t_282_, 1);
lean_inc_ref(v_t_293_);
v_c_294_ = lean_ctor_get(v_t_282_, 2);
lean_inc(v_c_294_);
v_j_295_ = lean_ctor_get(v_t_282_, 3);
lean_inc_ref(v_j_295_);
v_k_296_ = lean_ctor_get(v_t_282_, 4);
lean_inc_ref(v_k_296_);
lean_dec_ref_known(v_t_282_, 5);
v___x_297_ = lean_apply_5(v_k_283_, v_s_292_, v_t_293_, v_c_294_, v_j_295_, v_k_296_);
return v___x_297_;
}
case 3:
{
lean_object* v_s_298_; lean_object* v_t_299_; lean_object* v_x_300_; lean_object* v_y_301_; lean_object* v_a_302_; lean_object* v_j_303_; lean_object* v_b_304_; lean_object* v_k_305_; lean_object* v___x_306_; 
v_s_298_ = lean_ctor_get(v_t_282_, 0);
lean_inc_ref(v_s_298_);
v_t_299_ = lean_ctor_get(v_t_282_, 1);
lean_inc_ref(v_t_299_);
v_x_300_ = lean_ctor_get(v_t_282_, 2);
lean_inc(v_x_300_);
v_y_301_ = lean_ctor_get(v_t_282_, 3);
lean_inc(v_y_301_);
v_a_302_ = lean_ctor_get(v_t_282_, 4);
lean_inc(v_a_302_);
v_j_303_ = lean_ctor_get(v_t_282_, 5);
lean_inc_ref(v_j_303_);
v_b_304_ = lean_ctor_get(v_t_282_, 6);
lean_inc(v_b_304_);
v_k_305_ = lean_ctor_get(v_t_282_, 7);
lean_inc_ref(v_k_305_);
lean_dec_ref_known(v_t_282_, 8);
v___x_306_ = lean_apply_8(v_k_283_, v_s_298_, v_t_299_, v_x_300_, v_y_301_, v_a_302_, v_j_303_, v_b_304_, v_k_305_);
return v___x_306_;
}
case 4:
{
lean_object* v_m_307_; lean_object* v_r_308_; lean_object* v_i_309_; lean_object* v_x_310_; lean_object* v_j_311_; lean_object* v___x_312_; 
v_m_307_ = lean_ctor_get(v_t_282_, 0);
lean_inc(v_m_307_);
v_r_308_ = lean_ctor_get(v_t_282_, 1);
lean_inc(v_r_308_);
v_i_309_ = lean_ctor_get(v_t_282_, 2);
lean_inc(v_i_309_);
v_x_310_ = lean_ctor_get(v_t_282_, 3);
lean_inc(v_x_310_);
v_j_311_ = lean_ctor_get(v_t_282_, 4);
lean_inc_ref(v_j_311_);
lean_dec_ref_known(v_t_282_, 5);
v___x_312_ = lean_apply_5(v_k_283_, v_m_307_, v_r_308_, v_i_309_, v_x_310_, v_j_311_);
return v___x_312_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim(lean_object* v_motive_313_, lean_object* v_ctorIdx_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_t_317_, lean_object* v_h_318_, lean_object* v_k_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_317_, v_k_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___boxed(lean_object* v_motive_321_, lean_object* v_ctorIdx_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_t_325_, lean_object* v_h_326_, lean_object* v_k_327_){
_start:
{
lean_object* v_res_328_; 
v_res_328_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim(v_motive_321_, v_ctorIdx_322_, v_a_323_, v_a_324_, v_t_325_, v_h_326_, v_k_327_);
lean_dec(v_a_324_);
lean_dec_ref(v_a_323_);
lean_dec(v_ctorIdx_322_);
return v_res_328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___redArg(lean_object* v_t_329_, lean_object* v_assumption_330_){
_start:
{
lean_object* v___x_331_; 
v___x_331_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_329_, v_assumption_330_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim(lean_object* v_motive_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_t_335_, lean_object* v_h_336_, lean_object* v_assumption_337_){
_start:
{
lean_object* v___x_338_; 
v___x_338_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_335_, v_assumption_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___boxed(lean_object* v_motive_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_t_342_, lean_object* v_h_343_, lean_object* v_assumption_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_Elab_Tactic_Omega_Justification_assumption_elim(v_motive_339_, v_a_340_, v_a_341_, v_t_342_, v_h_343_, v_assumption_344_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___redArg(lean_object* v_t_346_, lean_object* v_tidy_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_346_, v_tidy_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim(lean_object* v_motive_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_t_352_, lean_object* v_h_353_, lean_object* v_tidy_354_){
_start:
{
lean_object* v___x_355_; 
v___x_355_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_352_, v_tidy_354_);
return v___x_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___boxed(lean_object* v_motive_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_t_359_, lean_object* v_h_360_, lean_object* v_tidy_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = l_Lean_Elab_Tactic_Omega_Justification_tidy_elim(v_motive_356_, v_a_357_, v_a_358_, v_t_359_, v_h_360_, v_tidy_361_);
lean_dec(v_a_358_);
lean_dec_ref(v_a_357_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___redArg(lean_object* v_t_363_, lean_object* v_combine_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_363_, v_combine_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim(lean_object* v_motive_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_t_369_, lean_object* v_h_370_, lean_object* v_combine_371_){
_start:
{
lean_object* v___x_372_; 
v___x_372_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_369_, v_combine_371_);
return v___x_372_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___boxed(lean_object* v_motive_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_t_376_, lean_object* v_h_377_, lean_object* v_combine_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l_Lean_Elab_Tactic_Omega_Justification_combine_elim(v_motive_373_, v_a_374_, v_a_375_, v_t_376_, v_h_377_, v_combine_378_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___redArg(lean_object* v_t_380_, lean_object* v_combo_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_380_, v_combo_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim(lean_object* v_motive_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_t_386_, lean_object* v_h_387_, lean_object* v_combo_388_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_386_, v_combo_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___boxed(lean_object* v_motive_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_t_393_, lean_object* v_h_394_, lean_object* v_combo_395_){
_start:
{
lean_object* v_res_396_; 
v_res_396_ = l_Lean_Elab_Tactic_Omega_Justification_combo_elim(v_motive_390_, v_a_391_, v_a_392_, v_t_393_, v_h_394_, v_combo_395_);
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
return v_res_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___redArg(lean_object* v_t_397_, lean_object* v_bmod_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_397_, v_bmod_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim(lean_object* v_motive_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_t_403_, lean_object* v_h_404_, lean_object* v_bmod_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_403_, v_bmod_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___boxed(lean_object* v_motive_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_t_410_, lean_object* v_h_411_, lean_object* v_bmod_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Lean_Elab_Tactic_Omega_Justification_bmod_elim(v_motive_407_, v_a_408_, v_a_409_, v_t_410_, v_h_411_, v_bmod_412_);
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_x3f(lean_object* v_s_414_, lean_object* v_c_415_, lean_object* v_j_416_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
lean_inc(v_c_415_);
lean_inc_ref(v_s_414_);
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v_s_414_);
lean_ctor_set(v___x_417_, 1, v_c_415_);
lean_inc_ref(v___x_417_);
v___x_418_ = l_Lean_Omega_tidy_x3f(v___x_417_);
if (!lean_is_scalar(v___x_418_))
{
lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_438_; 
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_418_);
if (v_isSharedCheck_438_ == 0)
{
lean_object* v_unused_439_; 
v_unused_439_ = lean_ctor_get(v___x_418_, 0);
lean_dec(v_unused_439_);
v___x_421_ = v___x_418_;
v_isShared_422_ = v_isSharedCheck_438_;
goto v_resetjp_420_;
}
else
{
lean_dec(v___x_418_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_438_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_423_; lean_object* v_fst_424_; lean_object* v_snd_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_437_; 
v___x_423_ = l_Lean_Omega_tidy(v___x_417_);
v_fst_424_ = lean_ctor_get(v___x_423_, 0);
v_snd_425_ = lean_ctor_get(v___x_423_, 1);
v_isSharedCheck_437_ = !lean_is_exclusive(v___x_423_);
if (v_isSharedCheck_437_ == 0)
{
v___x_427_ = v___x_423_;
v_isShared_428_ = v_isSharedCheck_437_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_snd_425_);
lean_inc(v_fst_424_);
lean_dec(v___x_423_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_437_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_429_; lean_object* v___x_431_; 
v___x_429_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_429_, 0, v_s_414_);
lean_ctor_set(v___x_429_, 1, v_c_415_);
lean_ctor_set(v___x_429_, 2, v_j_416_);
if (v_isShared_428_ == 0)
{
lean_ctor_set(v___x_427_, 1, v___x_429_);
lean_ctor_set(v___x_427_, 0, v_snd_425_);
v___x_431_ = v___x_427_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_snd_425_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v___x_429_);
v___x_431_ = v_reuseFailAlloc_436_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; lean_object* v___x_434_; 
v___x_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_432_, 0, v_fst_424_);
lean_ctor_set(v___x_432_, 1, v___x_431_);
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 0, v___x_432_);
v___x_434_ = v___x_421_;
goto v_reusejp_433_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_432_);
v___x_434_ = v_reuseFailAlloc_435_;
goto v_reusejp_433_;
}
v_reusejp_433_:
{
return v___x_434_;
}
}
}
}
}
else
{
lean_object* v___x_419_; 
lean_dec_ref_known(v___x_417_, 2);
lean_dec_ref(v_j_416_);
lean_dec(v_c_415_);
lean_dec_ref(v_s_414_);
v___x_419_ = lean_box(0);
return v___x_419_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(lean_object* v_s_440_, lean_object* v_replacement_441_, lean_object* v_a_442_, lean_object* v_b_443_){
_start:
{
lean_object* v_it_445_; lean_object* v_startPos_446_; lean_object* v_endPos_447_; lean_object* v_it_456_; 
switch(lean_obj_tag(v_a_442_))
{
case 0:
{
lean_object* v_pos_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_474_; 
v_pos_462_ = lean_ctor_get(v_a_442_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v_a_442_);
if (v_isSharedCheck_474_ == 0)
{
v___x_464_ = v_a_442_;
v_isShared_465_ = v_isSharedCheck_474_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_pos_462_);
lean_dec(v_a_442_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_474_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v_startInclusive_466_; lean_object* v_endExclusive_467_; lean_object* v___x_468_; uint8_t v_decide_469_; 
v_startInclusive_466_ = lean_ctor_get(v_s_440_, 1);
v_endExclusive_467_ = lean_ctor_get(v_s_440_, 2);
v___x_468_ = lean_nat_sub(v_endExclusive_467_, v_startInclusive_466_);
v_decide_469_ = lean_nat_dec_eq(v_pos_462_, v___x_468_);
lean_dec(v___x_468_);
if (v_decide_469_ == 0)
{
lean_object* v___x_471_; 
if (v_isShared_465_ == 0)
{
lean_ctor_set_tag(v___x_464_, 1);
v___x_471_ = v___x_464_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_pos_462_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
v_it_456_ = v___x_471_;
goto v___jp_455_;
}
}
else
{
lean_object* v___x_473_; 
lean_del_object(v___x_464_);
lean_dec(v_pos_462_);
v___x_473_ = lean_box(3);
v_it_456_ = v___x_473_;
goto v___jp_455_;
}
}
}
case 1:
{
lean_object* v_pos_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_487_; 
v_pos_475_ = lean_ctor_get(v_a_442_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v_a_442_);
if (v_isSharedCheck_487_ == 0)
{
v___x_477_ = v_a_442_;
v_isShared_478_ = v_isSharedCheck_487_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_pos_475_);
lean_dec(v_a_442_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_487_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v_str_479_; lean_object* v_startInclusive_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_485_; 
v_str_479_ = lean_ctor_get(v_s_440_, 0);
v_startInclusive_480_ = lean_ctor_get(v_s_440_, 1);
v___x_481_ = lean_nat_add(v_startInclusive_480_, v_pos_475_);
v___x_482_ = lean_string_utf8_next_fast(v_str_479_, v___x_481_);
lean_dec(v___x_481_);
v___x_483_ = lean_nat_sub(v___x_482_, v_startInclusive_480_);
lean_inc(v___x_483_);
if (v_isShared_478_ == 0)
{
lean_ctor_set_tag(v___x_477_, 0);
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
v_it_445_ = v___x_485_;
v_startPos_446_ = v_pos_475_;
v_endPos_447_ = v___x_483_;
goto v___jp_444_;
}
}
}
case 2:
{
lean_object* v_needle_488_; lean_object* v_table_489_; lean_object* v_stackPos_490_; lean_object* v_needlePos_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_550_; 
v_needle_488_ = lean_ctor_get(v_a_442_, 0);
v_table_489_ = lean_ctor_get(v_a_442_, 1);
v_stackPos_490_ = lean_ctor_get(v_a_442_, 2);
v_needlePos_491_ = lean_ctor_get(v_a_442_, 3);
v_isSharedCheck_550_ = !lean_is_exclusive(v_a_442_);
if (v_isSharedCheck_550_ == 0)
{
v___x_493_ = v_a_442_;
v_isShared_494_ = v_isSharedCheck_550_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_needlePos_491_);
lean_inc(v_stackPos_490_);
lean_inc(v_table_489_);
lean_inc(v_needle_488_);
lean_dec(v_a_442_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_550_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v_str_495_; lean_object* v_startInclusive_496_; lean_object* v_endExclusive_497_; lean_object* v_str_498_; lean_object* v_startInclusive_499_; lean_object* v_endExclusive_500_; lean_object* v_basePos_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v_str_495_ = lean_ctor_get(v_needle_488_, 0);
v_startInclusive_496_ = lean_ctor_get(v_needle_488_, 1);
v_endExclusive_497_ = lean_ctor_get(v_needle_488_, 2);
v_str_498_ = lean_ctor_get(v_s_440_, 0);
v_startInclusive_499_ = lean_ctor_get(v_s_440_, 1);
v_endExclusive_500_ = lean_ctor_get(v_s_440_, 2);
v_basePos_501_ = lean_nat_sub(v_stackPos_490_, v_needlePos_491_);
v___x_502_ = lean_nat_sub(v_endExclusive_497_, v_startInclusive_496_);
v___x_503_ = lean_nat_add(v_basePos_501_, v___x_502_);
v___x_504_ = lean_nat_sub(v_endExclusive_500_, v_startInclusive_499_);
v___x_505_ = lean_nat_dec_le(v___x_503_, v___x_504_);
lean_dec(v___x_503_);
if (v___x_505_ == 0)
{
uint8_t v___x_506_; 
lean_dec(v___x_502_);
lean_del_object(v___x_493_);
lean_dec(v_needlePos_491_);
lean_dec(v_stackPos_490_);
lean_dec_ref(v_table_489_);
lean_dec_ref(v_needle_488_);
v___x_506_ = lean_nat_dec_lt(v_basePos_501_, v___x_504_);
if (v___x_506_ == 0)
{
lean_dec(v___x_504_);
lean_dec(v_basePos_501_);
lean_dec_ref(v_s_440_);
return v_b_443_;
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = l_String_Slice_pos_x21(v_s_440_, v_basePos_501_);
lean_dec(v_basePos_501_);
v___x_508_ = lean_box(3);
v_it_445_ = v___x_508_;
v_startPos_446_ = v___x_507_;
v_endPos_447_ = v___x_504_;
goto v___jp_444_;
}
}
else
{
lean_object* v___x_509_; uint8_t v_stackByte_510_; lean_object* v___x_511_; uint8_t v_patByte_512_; uint8_t v___x_513_; 
lean_dec(v___x_504_);
v___x_509_ = lean_nat_add(v_startInclusive_499_, v_stackPos_490_);
v_stackByte_510_ = lean_string_get_byte_fast(v_str_498_, v___x_509_);
v___x_511_ = lean_nat_add(v_startInclusive_496_, v_needlePos_491_);
v_patByte_512_ = lean_string_get_byte_fast(v_str_495_, v___x_511_);
v___x_513_ = lean_uint8_dec_eq(v_stackByte_510_, v_patByte_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; uint8_t v_decide_515_; 
lean_dec(v___x_502_);
v___x_514_ = lean_unsigned_to_nat(0u);
v_decide_515_ = lean_nat_dec_eq(v_needlePos_491_, v___x_514_);
if (v_decide_515_ == 0)
{
lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v_newNeedlePos_518_; uint8_t v___x_519_; 
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = lean_nat_sub(v_needlePos_491_, v___x_516_);
lean_dec(v_needlePos_491_);
v_newNeedlePos_518_ = lean_array_fget_borrowed(v_table_489_, v___x_517_);
lean_dec(v___x_517_);
v___x_519_ = lean_nat_dec_eq(v_newNeedlePos_518_, v___x_514_);
if (v___x_519_ == 0)
{
lean_object* v_oldBasePos_520_; lean_object* v___x_521_; lean_object* v_newBasePos_522_; lean_object* v___x_524_; 
lean_inc(v_newNeedlePos_518_);
v_oldBasePos_520_ = l_String_Slice_pos_x21(v_s_440_, v_basePos_501_);
lean_dec(v_basePos_501_);
v___x_521_ = lean_nat_sub(v_stackPos_490_, v_newNeedlePos_518_);
v_newBasePos_522_ = l_String_Slice_pos_x21(v_s_440_, v___x_521_);
lean_dec(v___x_521_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v_newNeedlePos_518_);
v___x_524_ = v___x_493_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v_needle_488_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v_table_489_);
lean_ctor_set(v_reuseFailAlloc_525_, 2, v_stackPos_490_);
lean_ctor_set(v_reuseFailAlloc_525_, 3, v_newNeedlePos_518_);
v___x_524_ = v_reuseFailAlloc_525_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
v_it_445_ = v___x_524_;
v_startPos_446_ = v_oldBasePos_520_;
v_endPos_447_ = v_newBasePos_522_;
goto v___jp_444_;
}
}
else
{
lean_object* v_basePos_526_; lean_object* v_nextStackPos_527_; lean_object* v___x_529_; 
v_basePos_526_ = l_String_Slice_pos_x21(v_s_440_, v_basePos_501_);
lean_dec(v_basePos_501_);
v_nextStackPos_527_ = l_String_Slice_posGE___redArg(v_s_440_, v_stackPos_490_);
lean_inc(v_nextStackPos_527_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v___x_514_);
lean_ctor_set(v___x_493_, 2, v_nextStackPos_527_);
v___x_529_ = v___x_493_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_needle_488_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_table_489_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v_nextStackPos_527_);
lean_ctor_set(v_reuseFailAlloc_530_, 3, v___x_514_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
v_it_445_ = v___x_529_;
v_startPos_446_ = v_basePos_526_;
v_endPos_447_ = v_nextStackPos_527_;
goto v___jp_444_;
}
}
}
else
{
lean_object* v_basePos_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v_nextStackPos_534_; lean_object* v___x_536_; 
lean_dec(v_basePos_501_);
lean_dec(v_needlePos_491_);
v_basePos_531_ = l_String_Slice_pos_x21(v_s_440_, v_stackPos_490_);
v___x_532_ = lean_unsigned_to_nat(1u);
v___x_533_ = lean_nat_add(v_stackPos_490_, v___x_532_);
lean_dec(v_stackPos_490_);
v_nextStackPos_534_ = l_String_Slice_posGE___redArg(v_s_440_, v___x_533_);
lean_inc(v_nextStackPos_534_);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v___x_514_);
lean_ctor_set(v___x_493_, 2, v_nextStackPos_534_);
v___x_536_ = v___x_493_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_needle_488_);
lean_ctor_set(v_reuseFailAlloc_537_, 1, v_table_489_);
lean_ctor_set(v_reuseFailAlloc_537_, 2, v_nextStackPos_534_);
lean_ctor_set(v_reuseFailAlloc_537_, 3, v___x_514_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
v_it_445_ = v___x_536_;
v_startPos_446_ = v_basePos_531_;
v_endPos_447_ = v_nextStackPos_534_;
goto v___jp_444_;
}
}
}
else
{
lean_object* v___x_538_; lean_object* v_nextStackPos_539_; lean_object* v_nextNeedlePos_540_; uint8_t v_decide_541_; 
lean_dec(v_basePos_501_);
v___x_538_ = lean_unsigned_to_nat(1u);
v_nextStackPos_539_ = lean_nat_add(v_stackPos_490_, v___x_538_);
lean_dec(v_stackPos_490_);
v_nextNeedlePos_540_ = lean_nat_add(v_needlePos_491_, v___x_538_);
lean_dec(v_needlePos_491_);
v_decide_541_ = lean_nat_dec_eq(v_nextNeedlePos_540_, v___x_502_);
lean_dec(v___x_502_);
if (v_decide_541_ == 0)
{
lean_object* v___x_543_; 
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v_nextNeedlePos_540_);
lean_ctor_set(v___x_493_, 2, v_nextStackPos_539_);
v___x_543_ = v___x_493_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v_needle_488_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v_table_489_);
lean_ctor_set(v_reuseFailAlloc_545_, 2, v_nextStackPos_539_);
lean_ctor_set(v_reuseFailAlloc_545_, 3, v_nextNeedlePos_540_);
v___x_543_ = v_reuseFailAlloc_545_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
v_a_442_ = v___x_543_;
goto _start;
}
}
else
{
lean_object* v___x_546_; lean_object* v___x_548_; 
lean_dec(v_nextNeedlePos_540_);
v___x_546_ = lean_unsigned_to_nat(0u);
if (v_isShared_494_ == 0)
{
lean_ctor_set(v___x_493_, 3, v___x_546_);
lean_ctor_set(v___x_493_, 2, v_nextStackPos_539_);
v___x_548_ = v___x_493_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_needle_488_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_table_489_);
lean_ctor_set(v_reuseFailAlloc_549_, 2, v_nextStackPos_539_);
lean_ctor_set(v_reuseFailAlloc_549_, 3, v___x_546_);
v___x_548_ = v_reuseFailAlloc_549_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
v_it_456_ = v___x_548_;
goto v___jp_455_;
}
}
}
}
}
}
case 3:
{
lean_dec_ref(v_s_440_);
return v_b_443_;
}
default: LEAN_UNREACHABLE();
}
v___jp_444_:
{
lean_object* v___x_448_; lean_object* v_str_449_; lean_object* v_startInclusive_450_; lean_object* v_endExclusive_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
lean_inc_ref(v_s_440_);
v___x_448_ = l_String_Slice_slice_x21(v_s_440_, v_startPos_446_, v_endPos_447_);
lean_dec(v_endPos_447_);
lean_dec(v_startPos_446_);
v_str_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc_ref(v_str_449_);
v_startInclusive_450_ = lean_ctor_get(v___x_448_, 1);
lean_inc(v_startInclusive_450_);
v_endExclusive_451_ = lean_ctor_get(v___x_448_, 2);
lean_inc(v_endExclusive_451_);
lean_dec_ref(v___x_448_);
v___x_452_ = lean_string_utf8_extract_fast(v_str_449_, v_startInclusive_450_, v_endExclusive_451_);
lean_dec(v_endExclusive_451_);
lean_dec(v_startInclusive_450_);
lean_dec_ref(v_str_449_);
v___x_453_ = lean_string_append(v_b_443_, v___x_452_);
lean_dec_ref(v___x_452_);
v_a_442_ = v_it_445_;
v_b_443_ = v___x_453_;
goto _start;
}
v___jp_455_:
{
lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_457_ = lean_unsigned_to_nat(0u);
v___x_458_ = lean_string_utf8_byte_size(v_replacement_441_);
v___x_459_ = lean_string_utf8_extract_fast(v_replacement_441_, v___x_457_, v___x_458_);
v___x_460_ = lean_string_append(v_b_443_, v___x_459_);
lean_dec_ref(v___x_459_);
v_a_442_ = v_it_456_;
v_b_443_ = v___x_460_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg___boxed(lean_object* v_s_551_, lean_object* v_replacement_552_, lean_object* v_a_553_, lean_object* v_b_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_551_, v_replacement_552_, v_a_553_, v_b_554_);
lean_dec_ref(v_replacement_552_);
return v_res_555_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_562_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2));
v___x_563_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_562_);
return v___x_563_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_564_ = lean_unsigned_to_nat(0u);
v___x_565_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3, &l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3_once, _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3);
v___x_566_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2));
v___x_567_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_567_, 0, v___x_566_);
lean_ctor_set(v___x_567_, 1, v___x_565_);
lean_ctor_set(v___x_567_, 2, v___x_564_);
lean_ctor_set(v___x_567_, 3, v___x_564_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(lean_object* v_s_568_, lean_object* v_replacement_569_){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_570_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_571_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4, &l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4_once, _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4);
v___x_572_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_568_, v_replacement_569_, v___x_571_, v___x_570_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___boxed(lean_object* v_s_573_, lean_object* v_replacement_574_){
_start:
{
lean_object* v_res_575_; 
v_res_575_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v_s_573_, v_replacement_574_);
lean_dec_ref(v_replacement_574_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(lean_object* v_s_578_){
_start:
{
lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_579_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__0));
v___x_580_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__1));
v___x_581_ = lean_unsigned_to_nat(0u);
v___x_582_ = lean_string_utf8_byte_size(v_s_578_);
v___x_583_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_583_, 0, v_s_578_);
lean_ctor_set(v___x_583_, 1, v___x_581_);
lean_ctor_set(v___x_583_, 2, v___x_582_);
v___x_584_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v___x_583_, v___x_580_);
v___x_585_ = lean_string_append(v___x_579_, v___x_584_);
lean_dec_ref(v___x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0(lean_object* v_s_586_, lean_object* v_pattern_587_, lean_object* v_replacement_588_){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v_s_586_, v_replacement_588_);
return v___x_589_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___boxed(lean_object* v_s_590_, lean_object* v_pattern_591_, lean_object* v_replacement_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0(v_s_590_, v_pattern_591_, v_replacement_592_);
lean_dec_ref(v_replacement_592_);
lean_dec_ref(v_pattern_591_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0(lean_object* v_s_594_, lean_object* v_replacement_595_, lean_object* v_inst_596_, lean_object* v_R_597_, lean_object* v_a_598_, lean_object* v_b_599_, lean_object* v_c_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_594_, v_replacement_595_, v_a_598_, v_b_599_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___boxed(lean_object* v_s_602_, lean_object* v_replacement_603_, lean_object* v_inst_604_, lean_object* v_R_605_, lean_object* v_a_606_, lean_object* v_b_607_, lean_object* v_c_608_){
_start:
{
lean_object* v_res_609_; 
v_res_609_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0(v_s_602_, v_replacement_603_, v_inst_604_, v_R_605_, v_a_606_, v_b_607_, v_c_608_);
lean_dec_ref(v_replacement_603_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(lean_object* v_x_611_, lean_object* v_x_612_){
_start:
{
if (!lean_is_scalar(v_x_612_))
{
lean_object* v_head_613_; lean_object* v_tail_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_head_613_ = lean_ctor_get(v_x_612_, 0);
v_tail_614_ = lean_ctor_get(v_x_612_, 1);
v___x_615_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_616_ = lean_string_append(v_x_611_, v___x_615_);
v___x_617_ = l_Int_repr(v_head_613_);
v___x_618_ = lean_string_append(v___x_616_, v___x_617_);
lean_dec_ref(v___x_617_);
v_x_611_ = v___x_618_;
v_x_612_ = v_tail_614_;
goto _start;
}
else
{
return v_x_611_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___boxed(lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(v_x_620_, v_x_621_);
lean_dec(v_x_621_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(lean_object* v_x_626_){
_start:
{
if (!lean_is_scalar(v_x_626_))
{
lean_object* v_tail_628_; 
v_tail_628_ = lean_ctor_get(v_x_626_, 1);
if (!lean_is_scalar(v_tail_628_))
{
lean_object* v_head_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint32_t v___x_640_; lean_object* v___x_641_; 
v_head_635_ = lean_ctor_get(v_x_626_, 0);
v___x_636_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v___x_637_ = l_Int_repr(v_head_635_);
v___x_638_ = lean_string_append(v___x_636_, v___x_637_);
lean_dec_ref(v___x_637_);
v___x_639_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(v___x_638_, v_tail_628_);
v___x_640_ = 93;
v___x_641_ = lean_string_push(v___x_639_, v___x_640_);
return v___x_641_;
}
else
{
lean_object* v_head_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; 
v_head_629_ = lean_ctor_get(v_x_626_, 0);
v___x_630_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v___x_631_ = l_Int_repr(v_head_629_);
v___x_632_ = lean_string_append(v___x_630_, v___x_631_);
lean_dec_ref(v___x_631_);
v___x_633_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_634_ = lean_string_append(v___x_632_, v___x_633_);
return v___x_634_;
}
}
else
{
lean_object* v___x_627_; 
v___x_627_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__0));
return v___x_627_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___boxed(lean_object* v_x_642_){
_start:
{
lean_object* v_res_643_; 
v_res_643_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_642_);
lean_dec(v_x_642_);
return v_res_643_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(lean_object* v_x_644_, lean_object* v_x_645_){
_start:
{
if (!lean_is_scalar(v_x_644_))
{
if (!lean_is_scalar(v_x_645_))
{
lean_object* v_head_649_; lean_object* v_tail_650_; lean_object* v_head_651_; lean_object* v_tail_652_; uint8_t v___x_653_; 
v_head_649_ = lean_ctor_get(v_x_644_, 0);
v_tail_650_ = lean_ctor_get(v_x_644_, 1);
v_head_651_ = lean_ctor_get(v_x_645_, 0);
v_tail_652_ = lean_ctor_get(v_x_645_, 1);
v___x_653_ = lean_int_dec_eq(v_head_649_, v_head_651_);
if (v___x_653_ == 0)
{
return v___x_653_;
}
else
{
v_x_644_ = v_tail_650_;
v_x_645_ = v_tail_652_;
goto _start;
}
}
else
{
uint8_t v___x_648_; 
v___x_648_ = 0;
return v___x_648_;
}
}
else
{
if (!lean_is_scalar(v_x_645_))
{
uint8_t v___x_647_; 
v___x_647_ = 0;
return v___x_647_;
}
else
{
uint8_t v___x_646_; 
v___x_646_ = 1;
return v___x_646_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1___boxed(lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
uint8_t v_res_657_; lean_object* v_r_658_; 
v_res_657_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_x_655_, v_x_656_);
lean_dec(v_x_656_);
lean_dec(v_x_655_);
v_r_658_ = lean_box(v_res_657_);
return v_r_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString(lean_object* v_s_676_, lean_object* v_x_677_, lean_object* v_x_678_){
_start:
{
switch(lean_ptr_tag(v_x_678_))
{
case 0:
{
lean_object* v_i_679_; lean_object* v_lowerBound_680_; lean_object* v_upperBound_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___y_686_; lean_object* v___y_693_; lean_object* v___y_694_; 
v_i_679_ = lean_ctor_get(v_x_678_, 2);
lean_inc(v_i_679_);
lean_dec_ref_known(v_x_678_, 3);
v_lowerBound_680_ = lean_ctor_get(v_s_676_, 0);
lean_inc(v_lowerBound_680_);
v_upperBound_681_ = lean_ctor_get(v_s_676_, 1);
lean_inc(v_upperBound_681_);
lean_dec_ref(v_s_676_);
v___x_682_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_677_);
lean_dec(v_x_677_);
v___x_683_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_684_ = lean_string_append(v___x_682_, v___x_683_);
if (!lean_is_scalar(v_lowerBound_680_))
{
if (!lean_is_scalar(v_upperBound_681_))
{
lean_object* v_val_735_; lean_object* v_val_736_; uint8_t v___x_737_; 
v_val_735_ = lean_ctor_get(v_lowerBound_680_, 0);
lean_inc(v_val_735_);
lean_dec_ref_known(v_lowerBound_680_, 1);
v_val_736_ = lean_ctor_get(v_upperBound_681_, 0);
lean_inc(v_val_736_);
lean_dec_ref_known(v_upperBound_681_, 1);
v___x_737_ = lean_int_dec_lt(v_val_736_, v_val_735_);
if (v___x_737_ == 0)
{
uint8_t v___x_738_; 
v___x_738_ = lean_int_dec_eq(v_val_735_, v_val_736_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; lean_object* v___y_741_; lean_object* v_intZero_756_; uint8_t v_isNeg_757_; 
v___x_739_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_756_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_757_ = lean_int_dec_lt(v_val_735_, v_intZero_756_);
if (v_isNeg_757_ == 0)
{
lean_object* v_a_758_; lean_object* v___x_759_; 
v_a_758_ = lean_nat_abs(v_val_735_);
lean_dec(v_val_735_);
v___x_759_ = l_Nat_reprFast(v_a_758_);
lean_dec(v_a_758_);
v___y_741_ = v___x_759_;
goto v___jp_740_;
}
else
{
lean_object* v_abs_760_; lean_object* v_one_761_; lean_object* v_a_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; 
v_abs_760_ = lean_nat_abs(v_val_735_);
lean_dec(v_val_735_);
v_one_761_ = lean_unsigned_to_nat(1u);
v_a_762_ = lean_nat_sub(v_abs_760_, v_one_761_);
lean_dec(v_abs_760_);
v___x_763_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_764_ = lean_nat_add(v_a_762_, v_one_761_);
lean_dec(v_a_762_);
v___x_765_ = l_Nat_reprFast(v___x_764_);
lean_dec(v___x_764_);
v___x_766_ = lean_string_append(v___x_763_, v___x_765_);
lean_dec_ref(v___x_765_);
v___y_741_ = v___x_766_;
goto v___jp_740_;
}
v___jp_740_:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v_intZero_745_; uint8_t v_isNeg_746_; 
v___x_742_ = lean_string_append(v___x_739_, v___y_741_);
lean_dec_ref(v___y_741_);
v___x_743_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_744_ = lean_string_append(v___x_742_, v___x_743_);
v_intZero_745_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_746_ = lean_int_dec_lt(v_val_736_, v_intZero_745_);
if (v_isNeg_746_ == 0)
{
lean_object* v_a_747_; lean_object* v___x_748_; 
v_a_747_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v___x_748_ = l_Nat_reprFast(v_a_747_);
lean_dec(v_a_747_);
v___y_693_ = v___x_744_;
v___y_694_ = v___x_748_;
goto v___jp_692_;
}
else
{
lean_object* v_abs_749_; lean_object* v_one_750_; lean_object* v_a_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; 
v_abs_749_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v_one_750_ = lean_unsigned_to_nat(1u);
v_a_751_ = lean_nat_sub(v_abs_749_, v_one_750_);
lean_dec(v_abs_749_);
v___x_752_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_753_ = lean_nat_add(v_a_751_, v_one_750_);
lean_dec(v_a_751_);
v___x_754_ = l_Nat_reprFast(v___x_753_);
lean_dec(v___x_753_);
v___x_755_ = lean_string_append(v___x_752_, v___x_754_);
lean_dec_ref(v___x_754_);
v___y_693_ = v___x_744_;
v___y_694_ = v___x_755_;
goto v___jp_692_;
}
}
}
else
{
lean_object* v___x_767_; lean_object* v___y_769_; lean_object* v_intZero_773_; uint8_t v_isNeg_774_; 
lean_dec(v_val_736_);
v___x_767_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_773_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_774_ = lean_int_dec_lt(v_val_735_, v_intZero_773_);
if (v_isNeg_774_ == 0)
{
lean_object* v_a_775_; lean_object* v___x_776_; 
v_a_775_ = lean_nat_abs(v_val_735_);
lean_dec(v_val_735_);
v___x_776_ = l_Nat_reprFast(v_a_775_);
lean_dec(v_a_775_);
v___y_769_ = v___x_776_;
goto v___jp_768_;
}
else
{
lean_object* v_abs_777_; lean_object* v_one_778_; lean_object* v_a_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; 
v_abs_777_ = lean_nat_abs(v_val_735_);
lean_dec(v_val_735_);
v_one_778_ = lean_unsigned_to_nat(1u);
v_a_779_ = lean_nat_sub(v_abs_777_, v_one_778_);
lean_dec(v_abs_777_);
v___x_780_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_781_ = lean_nat_add(v_a_779_, v_one_778_);
lean_dec(v_a_779_);
v___x_782_ = l_Nat_reprFast(v___x_781_);
lean_dec(v___x_781_);
v___x_783_ = lean_string_append(v___x_780_, v___x_782_);
lean_dec_ref(v___x_782_);
v___y_769_ = v___x_783_;
goto v___jp_768_;
}
v___jp_768_:
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_770_ = lean_string_append(v___x_767_, v___y_769_);
lean_dec_ref(v___y_769_);
v___x_771_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_772_ = lean_string_append(v___x_770_, v___x_771_);
v___y_686_ = v___x_772_;
goto v___jp_685_;
}
}
}
else
{
lean_object* v___x_784_; 
lean_dec(v_val_736_);
lean_dec(v_val_735_);
v___x_784_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_686_ = v___x_784_;
goto v___jp_685_;
}
}
else
{
lean_object* v_val_717_; lean_object* v___x_718_; lean_object* v___y_720_; lean_object* v_intZero_724_; uint8_t v_isNeg_725_; 
v_val_717_ = lean_ctor_get(v_lowerBound_680_, 0);
lean_inc(v_val_717_);
lean_dec_ref_known(v_lowerBound_680_, 1);
v___x_718_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_724_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_725_ = lean_int_dec_lt(v_val_717_, v_intZero_724_);
if (v_isNeg_725_ == 0)
{
lean_object* v_a_726_; lean_object* v___x_727_; 
v_a_726_ = lean_nat_abs(v_val_717_);
lean_dec(v_val_717_);
v___x_727_ = l_Nat_reprFast(v_a_726_);
lean_dec(v_a_726_);
v___y_720_ = v___x_727_;
goto v___jp_719_;
}
else
{
lean_object* v_abs_728_; lean_object* v_one_729_; lean_object* v_a_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v_abs_728_ = lean_nat_abs(v_val_717_);
lean_dec(v_val_717_);
v_one_729_ = lean_unsigned_to_nat(1u);
v_a_730_ = lean_nat_sub(v_abs_728_, v_one_729_);
lean_dec(v_abs_728_);
v___x_731_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_732_ = lean_nat_add(v_a_730_, v_one_729_);
lean_dec(v_a_730_);
v___x_733_ = l_Nat_reprFast(v___x_732_);
lean_dec(v___x_732_);
v___x_734_ = lean_string_append(v___x_731_, v___x_733_);
lean_dec_ref(v___x_733_);
v___y_720_ = v___x_734_;
goto v___jp_719_;
}
v___jp_719_:
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_721_ = lean_string_append(v___x_718_, v___y_720_);
lean_dec_ref(v___y_720_);
v___x_722_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_723_ = lean_string_append(v___x_721_, v___x_722_);
v___y_686_ = v___x_723_;
goto v___jp_685_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_681_))
{
lean_object* v_val_699_; lean_object* v___x_700_; lean_object* v___y_702_; lean_object* v_intZero_706_; uint8_t v_isNeg_707_; 
v_val_699_ = lean_ctor_get(v_upperBound_681_, 0);
lean_inc(v_val_699_);
lean_dec_ref_known(v_upperBound_681_, 1);
v___x_700_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_706_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_707_ = lean_int_dec_lt(v_val_699_, v_intZero_706_);
if (v_isNeg_707_ == 0)
{
lean_object* v_a_708_; lean_object* v___x_709_; 
v_a_708_ = lean_nat_abs(v_val_699_);
lean_dec(v_val_699_);
v___x_709_ = l_Nat_reprFast(v_a_708_);
lean_dec(v_a_708_);
v___y_702_ = v___x_709_;
goto v___jp_701_;
}
else
{
lean_object* v_abs_710_; lean_object* v_one_711_; lean_object* v_a_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v_abs_710_ = lean_nat_abs(v_val_699_);
lean_dec(v_val_699_);
v_one_711_ = lean_unsigned_to_nat(1u);
v_a_712_ = lean_nat_sub(v_abs_710_, v_one_711_);
lean_dec(v_abs_710_);
v___x_713_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_714_ = lean_nat_add(v_a_712_, v_one_711_);
lean_dec(v_a_712_);
v___x_715_ = l_Nat_reprFast(v___x_714_);
lean_dec(v___x_714_);
v___x_716_ = lean_string_append(v___x_713_, v___x_715_);
lean_dec_ref(v___x_715_);
v___y_702_ = v___x_716_;
goto v___jp_701_;
}
v___jp_701_:
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_703_ = lean_string_append(v___x_700_, v___y_702_);
lean_dec_ref(v___y_702_);
v___x_704_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_705_ = lean_string_append(v___x_703_, v___x_704_);
v___y_686_ = v___x_705_;
goto v___jp_685_;
}
}
else
{
lean_object* v___x_698_; 
v___x_698_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_686_ = v___x_698_;
goto v___jp_685_;
}
}
v___jp_685_:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; 
v___x_687_ = lean_string_append(v___x_684_, v___y_686_);
lean_dec_ref(v___y_686_);
v___x_688_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__1));
v___x_689_ = lean_string_append(v___x_687_, v___x_688_);
v___x_690_ = l_Nat_reprFast(v_i_679_);
lean_dec(v_i_679_);
v___x_691_ = lean_string_append(v___x_689_, v___x_690_);
lean_dec_ref(v___x_690_);
return v___x_691_;
}
v___jp_692_:
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = lean_string_append(v___y_693_, v___y_694_);
lean_dec_ref(v___y_694_);
v___x_696_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_697_ = lean_string_append(v___x_695_, v___x_696_);
v___y_686_ = v___x_697_;
goto v___jp_685_;
}
}
case 1:
{
lean_object* v_s_785_; lean_object* v_c_786_; lean_object* v_j_787_; lean_object* v___y_789_; lean_object* v___y_790_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_812_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_819_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; uint8_t v___x_906_; 
v_s_785_ = lean_ctor_get(v_x_678_, 0);
lean_inc_ref(v_s_785_);
v_c_786_ = lean_ctor_get(v_x_678_, 1);
lean_inc(v_c_786_);
v_j_787_ = lean_ctor_get(v_x_678_, 2);
lean_inc_ref(v_j_787_);
lean_dec_ref_known(v_x_678_, 3);
v___x_906_ = l_Lean_Omega_instBEqConstraint_beq(v_s_676_, v_s_785_);
if (v___x_906_ == 0)
{
goto v___jp_844_;
}
else
{
uint8_t v___x_907_; 
v___x_907_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_x_677_, v_c_786_);
if (v___x_907_ == 0)
{
goto v___jp_844_;
}
else
{
lean_dec(v_x_677_);
lean_dec_ref(v_s_676_);
v_s_676_ = v_s_785_;
v_x_677_ = v_c_786_;
v_x_678_ = v_j_787_;
goto _start;
}
}
v___jp_788_:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_791_ = lean_string_append(v___y_789_, v___y_790_);
lean_dec_ref(v___y_790_);
v___x_792_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__9));
v___x_793_ = lean_string_append(v___x_791_, v___x_792_);
v___x_794_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_785_, v_c_786_, v_j_787_);
v___x_795_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_794_);
v___x_796_ = lean_string_append(v___x_793_, v___x_795_);
lean_dec_ref(v___x_795_);
return v___x_796_;
}
v___jp_797_:
{
lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; 
lean_inc_ref(v___y_799_);
v___x_801_ = lean_string_append(v___y_799_, v___y_800_);
lean_dec_ref(v___y_800_);
v___x_802_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_803_ = lean_string_append(v___x_801_, v___x_802_);
v___y_789_ = v___y_798_;
v___y_790_ = v___x_803_;
goto v___jp_788_;
}
v___jp_804_:
{
lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
lean_inc_ref(v___y_805_);
v___x_808_ = lean_string_append(v___y_805_, v___y_807_);
lean_dec_ref(v___y_807_);
v___x_809_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_810_ = lean_string_append(v___x_808_, v___x_809_);
v___y_789_ = v___y_806_;
v___y_790_ = v___x_810_;
goto v___jp_788_;
}
v___jp_811_:
{
lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; 
v___x_815_ = lean_string_append(v___y_812_, v___y_814_);
lean_dec_ref(v___y_814_);
v___x_816_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_817_ = lean_string_append(v___x_815_, v___x_816_);
v___y_789_ = v___y_813_;
v___y_790_ = v___x_817_;
goto v___jp_788_;
}
v___jp_818_:
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v_intZero_826_; uint8_t v_isNeg_827_; 
lean_inc_ref(v___y_821_);
v___x_823_ = lean_string_append(v___y_821_, v___y_822_);
lean_dec_ref(v___y_822_);
v___x_824_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_825_ = lean_string_append(v___x_823_, v___x_824_);
v_intZero_826_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_827_ = lean_int_dec_lt(v___y_819_, v_intZero_826_);
if (v_isNeg_827_ == 0)
{
lean_object* v_a_828_; lean_object* v___x_829_; 
v_a_828_ = lean_nat_abs(v___y_819_);
lean_dec(v___y_819_);
v___x_829_ = l_Nat_reprFast(v_a_828_);
lean_dec(v_a_828_);
v___y_812_ = v___x_825_;
v___y_813_ = v___y_820_;
v___y_814_ = v___x_829_;
goto v___jp_811_;
}
else
{
lean_object* v_abs_830_; lean_object* v_one_831_; lean_object* v_a_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_abs_830_ = lean_nat_abs(v___y_819_);
lean_dec(v___y_819_);
v_one_831_ = lean_unsigned_to_nat(1u);
v_a_832_ = lean_nat_sub(v_abs_830_, v_one_831_);
lean_dec(v_abs_830_);
v___x_833_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_834_ = lean_nat_add(v_a_832_, v_one_831_);
lean_dec(v_a_832_);
v___x_835_ = l_Nat_reprFast(v___x_834_);
lean_dec(v___x_834_);
v___x_836_ = lean_string_append(v___x_833_, v___x_835_);
lean_dec_ref(v___x_835_);
v___y_812_ = v___x_825_;
v___y_813_ = v___y_820_;
v___y_814_ = v___x_836_;
goto v___jp_811_;
}
}
v___jp_837_:
{
lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; 
lean_inc_ref(v___y_838_);
v___x_841_ = lean_string_append(v___y_838_, v___y_840_);
lean_dec_ref(v___y_840_);
v___x_842_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_843_ = lean_string_append(v___x_841_, v___x_842_);
v___y_789_ = v___y_839_;
v___y_790_ = v___x_843_;
goto v___jp_788_;
}
v___jp_844_:
{
lean_object* v_lowerBound_845_; lean_object* v_upperBound_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; 
v_lowerBound_845_ = lean_ctor_get(v_s_676_, 0);
lean_inc(v_lowerBound_845_);
v_upperBound_846_ = lean_ctor_get(v_s_676_, 1);
lean_inc(v_upperBound_846_);
lean_dec_ref(v_s_676_);
v___x_847_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_677_);
lean_dec(v_x_677_);
v___x_848_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_849_ = lean_string_append(v___x_847_, v___x_848_);
if (!lean_is_scalar(v_lowerBound_845_))
{
if (!lean_is_scalar(v_upperBound_846_))
{
lean_object* v_val_877_; lean_object* v_val_878_; uint8_t v___x_879_; 
v_val_877_ = lean_ctor_get(v_lowerBound_845_, 0);
lean_inc(v_val_877_);
lean_dec_ref_known(v_lowerBound_845_, 1);
v_val_878_ = lean_ctor_get(v_upperBound_846_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v_upperBound_846_, 1);
v___x_879_ = lean_int_dec_lt(v_val_878_, v_val_877_);
if (v___x_879_ == 0)
{
uint8_t v___x_880_; 
v___x_880_ = lean_int_dec_eq(v_val_877_, v_val_878_);
if (v___x_880_ == 0)
{
lean_object* v___x_881_; lean_object* v_intZero_882_; uint8_t v_isNeg_883_; 
v___x_881_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_882_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_883_ = lean_int_dec_lt(v_val_877_, v_intZero_882_);
if (v_isNeg_883_ == 0)
{
lean_object* v_a_884_; lean_object* v___x_885_; 
v_a_884_ = lean_nat_abs(v_val_877_);
lean_dec(v_val_877_);
v___x_885_ = l_Nat_reprFast(v_a_884_);
lean_dec(v_a_884_);
v___y_819_ = v_val_878_;
v___y_820_ = v___x_849_;
v___y_821_ = v___x_881_;
v___y_822_ = v___x_885_;
goto v___jp_818_;
}
else
{
lean_object* v_abs_886_; lean_object* v_one_887_; lean_object* v_a_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v_abs_886_ = lean_nat_abs(v_val_877_);
lean_dec(v_val_877_);
v_one_887_ = lean_unsigned_to_nat(1u);
v_a_888_ = lean_nat_sub(v_abs_886_, v_one_887_);
lean_dec(v_abs_886_);
v___x_889_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_890_ = lean_nat_add(v_a_888_, v_one_887_);
lean_dec(v_a_888_);
v___x_891_ = l_Nat_reprFast(v___x_890_);
lean_dec(v___x_890_);
v___x_892_ = lean_string_append(v___x_889_, v___x_891_);
lean_dec_ref(v___x_891_);
v___y_819_ = v_val_878_;
v___y_820_ = v___x_849_;
v___y_821_ = v___x_881_;
v___y_822_ = v___x_892_;
goto v___jp_818_;
}
}
else
{
lean_object* v___x_893_; lean_object* v_intZero_894_; uint8_t v_isNeg_895_; 
lean_dec(v_val_878_);
v___x_893_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_894_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_895_ = lean_int_dec_lt(v_val_877_, v_intZero_894_);
if (v_isNeg_895_ == 0)
{
lean_object* v_a_896_; lean_object* v___x_897_; 
v_a_896_ = lean_nat_abs(v_val_877_);
lean_dec(v_val_877_);
v___x_897_ = l_Nat_reprFast(v_a_896_);
lean_dec(v_a_896_);
v___y_838_ = v___x_893_;
v___y_839_ = v___x_849_;
v___y_840_ = v___x_897_;
goto v___jp_837_;
}
else
{
lean_object* v_abs_898_; lean_object* v_one_899_; lean_object* v_a_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; 
v_abs_898_ = lean_nat_abs(v_val_877_);
lean_dec(v_val_877_);
v_one_899_ = lean_unsigned_to_nat(1u);
v_a_900_ = lean_nat_sub(v_abs_898_, v_one_899_);
lean_dec(v_abs_898_);
v___x_901_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_902_ = lean_nat_add(v_a_900_, v_one_899_);
lean_dec(v_a_900_);
v___x_903_ = l_Nat_reprFast(v___x_902_);
lean_dec(v___x_902_);
v___x_904_ = lean_string_append(v___x_901_, v___x_903_);
lean_dec_ref(v___x_903_);
v___y_838_ = v___x_893_;
v___y_839_ = v___x_849_;
v___y_840_ = v___x_904_;
goto v___jp_837_;
}
}
}
else
{
lean_object* v___x_905_; 
lean_dec(v_val_878_);
lean_dec(v_val_877_);
v___x_905_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_789_ = v___x_849_;
v___y_790_ = v___x_905_;
goto v___jp_788_;
}
}
else
{
lean_object* v_val_864_; lean_object* v___x_865_; lean_object* v_intZero_866_; uint8_t v_isNeg_867_; 
v_val_864_ = lean_ctor_get(v_lowerBound_845_, 0);
lean_inc(v_val_864_);
lean_dec_ref_known(v_lowerBound_845_, 1);
v___x_865_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_866_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_867_ = lean_int_dec_lt(v_val_864_, v_intZero_866_);
if (v_isNeg_867_ == 0)
{
lean_object* v_a_868_; lean_object* v___x_869_; 
v_a_868_ = lean_nat_abs(v_val_864_);
lean_dec(v_val_864_);
v___x_869_ = l_Nat_reprFast(v_a_868_);
lean_dec(v_a_868_);
v___y_805_ = v___x_865_;
v___y_806_ = v___x_849_;
v___y_807_ = v___x_869_;
goto v___jp_804_;
}
else
{
lean_object* v_abs_870_; lean_object* v_one_871_; lean_object* v_a_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v_abs_870_ = lean_nat_abs(v_val_864_);
lean_dec(v_val_864_);
v_one_871_ = lean_unsigned_to_nat(1u);
v_a_872_ = lean_nat_sub(v_abs_870_, v_one_871_);
lean_dec(v_abs_870_);
v___x_873_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_874_ = lean_nat_add(v_a_872_, v_one_871_);
lean_dec(v_a_872_);
v___x_875_ = l_Nat_reprFast(v___x_874_);
lean_dec(v___x_874_);
v___x_876_ = lean_string_append(v___x_873_, v___x_875_);
lean_dec_ref(v___x_875_);
v___y_805_ = v___x_865_;
v___y_806_ = v___x_849_;
v___y_807_ = v___x_876_;
goto v___jp_804_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_846_))
{
lean_object* v_val_851_; lean_object* v___x_852_; lean_object* v_intZero_853_; uint8_t v_isNeg_854_; 
v_val_851_ = lean_ctor_get(v_upperBound_846_, 0);
lean_inc(v_val_851_);
lean_dec_ref_known(v_upperBound_846_, 1);
v___x_852_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_853_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_854_ = lean_int_dec_lt(v_val_851_, v_intZero_853_);
if (v_isNeg_854_ == 0)
{
lean_object* v_a_855_; lean_object* v___x_856_; 
v_a_855_ = lean_nat_abs(v_val_851_);
lean_dec(v_val_851_);
v___x_856_ = l_Nat_reprFast(v_a_855_);
lean_dec(v_a_855_);
v___y_798_ = v___x_849_;
v___y_799_ = v___x_852_;
v___y_800_ = v___x_856_;
goto v___jp_797_;
}
else
{
lean_object* v_abs_857_; lean_object* v_one_858_; lean_object* v_a_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v_abs_857_ = lean_nat_abs(v_val_851_);
lean_dec(v_val_851_);
v_one_858_ = lean_unsigned_to_nat(1u);
v_a_859_ = lean_nat_sub(v_abs_857_, v_one_858_);
lean_dec(v_abs_857_);
v___x_860_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_861_ = lean_nat_add(v_a_859_, v_one_858_);
lean_dec(v_a_859_);
v___x_862_ = l_Nat_reprFast(v___x_861_);
lean_dec(v___x_861_);
v___x_863_ = lean_string_append(v___x_860_, v___x_862_);
lean_dec_ref(v___x_862_);
v___y_798_ = v___x_849_;
v___y_799_ = v___x_852_;
v___y_800_ = v___x_863_;
goto v___jp_797_;
}
}
else
{
lean_object* v___x_850_; 
v___x_850_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_789_ = v___x_849_;
v___y_790_ = v___x_850_;
goto v___jp_788_;
}
}
}
}
case 2:
{
lean_object* v_s_909_; lean_object* v_t_910_; lean_object* v_j_911_; lean_object* v_k_912_; lean_object* v_lowerBound_913_; lean_object* v_upperBound_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___y_919_; lean_object* v___y_932_; lean_object* v___y_933_; 
v_s_909_ = lean_ctor_get(v_x_678_, 0);
lean_inc_ref(v_s_909_);
v_t_910_ = lean_ctor_get(v_x_678_, 1);
lean_inc_ref(v_t_910_);
v_j_911_ = lean_ctor_get(v_x_678_, 3);
lean_inc_ref(v_j_911_);
v_k_912_ = lean_ctor_get(v_x_678_, 4);
lean_inc_ref(v_k_912_);
lean_dec_ref_known(v_x_678_, 5);
v_lowerBound_913_ = lean_ctor_get(v_s_676_, 0);
lean_inc(v_lowerBound_913_);
v_upperBound_914_ = lean_ctor_get(v_s_676_, 1);
lean_inc(v_upperBound_914_);
lean_dec_ref(v_s_676_);
v___x_915_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_677_);
v___x_916_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_917_ = lean_string_append(v___x_915_, v___x_916_);
if (!lean_is_scalar(v_lowerBound_913_))
{
if (!lean_is_scalar(v_upperBound_914_))
{
lean_object* v_val_974_; lean_object* v_val_975_; uint8_t v___x_976_; 
v_val_974_ = lean_ctor_get(v_lowerBound_913_, 0);
lean_inc(v_val_974_);
lean_dec_ref_known(v_lowerBound_913_, 1);
v_val_975_ = lean_ctor_get(v_upperBound_914_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v_upperBound_914_, 1);
v___x_976_ = lean_int_dec_lt(v_val_975_, v_val_974_);
if (v___x_976_ == 0)
{
uint8_t v___x_977_; 
v___x_977_ = lean_int_dec_eq(v_val_974_, v_val_975_);
if (v___x_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___y_980_; lean_object* v_intZero_995_; uint8_t v_isNeg_996_; 
v___x_978_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_995_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_996_ = lean_int_dec_lt(v_val_974_, v_intZero_995_);
if (v_isNeg_996_ == 0)
{
lean_object* v_a_997_; lean_object* v___x_998_; 
v_a_997_ = lean_nat_abs(v_val_974_);
lean_dec(v_val_974_);
v___x_998_ = l_Nat_reprFast(v_a_997_);
lean_dec(v_a_997_);
v___y_980_ = v___x_998_;
goto v___jp_979_;
}
else
{
lean_object* v_abs_999_; lean_object* v_one_1000_; lean_object* v_a_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v_abs_999_ = lean_nat_abs(v_val_974_);
lean_dec(v_val_974_);
v_one_1000_ = lean_unsigned_to_nat(1u);
v_a_1001_ = lean_nat_sub(v_abs_999_, v_one_1000_);
lean_dec(v_abs_999_);
v___x_1002_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1003_ = lean_nat_add(v_a_1001_, v_one_1000_);
lean_dec(v_a_1001_);
v___x_1004_ = l_Nat_reprFast(v___x_1003_);
lean_dec(v___x_1003_);
v___x_1005_ = lean_string_append(v___x_1002_, v___x_1004_);
lean_dec_ref(v___x_1004_);
v___y_980_ = v___x_1005_;
goto v___jp_979_;
}
v___jp_979_:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v_intZero_984_; uint8_t v_isNeg_985_; 
v___x_981_ = lean_string_append(v___x_978_, v___y_980_);
lean_dec_ref(v___y_980_);
v___x_982_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_983_ = lean_string_append(v___x_981_, v___x_982_);
v_intZero_984_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_985_ = lean_int_dec_lt(v_val_975_, v_intZero_984_);
if (v_isNeg_985_ == 0)
{
lean_object* v_a_986_; lean_object* v___x_987_; 
v_a_986_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v___x_987_ = l_Nat_reprFast(v_a_986_);
lean_dec(v_a_986_);
v___y_932_ = v___x_983_;
v___y_933_ = v___x_987_;
goto v___jp_931_;
}
else
{
lean_object* v_abs_988_; lean_object* v_one_989_; lean_object* v_a_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; 
v_abs_988_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v_one_989_ = lean_unsigned_to_nat(1u);
v_a_990_ = lean_nat_sub(v_abs_988_, v_one_989_);
lean_dec(v_abs_988_);
v___x_991_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_992_ = lean_nat_add(v_a_990_, v_one_989_);
lean_dec(v_a_990_);
v___x_993_ = l_Nat_reprFast(v___x_992_);
lean_dec(v___x_992_);
v___x_994_ = lean_string_append(v___x_991_, v___x_993_);
lean_dec_ref(v___x_993_);
v___y_932_ = v___x_983_;
v___y_933_ = v___x_994_;
goto v___jp_931_;
}
}
}
else
{
lean_object* v___x_1006_; lean_object* v___y_1008_; lean_object* v_intZero_1012_; uint8_t v_isNeg_1013_; 
lean_dec(v_val_975_);
v___x_1006_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1012_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1013_ = lean_int_dec_lt(v_val_974_, v_intZero_1012_);
if (v_isNeg_1013_ == 0)
{
lean_object* v_a_1014_; lean_object* v___x_1015_; 
v_a_1014_ = lean_nat_abs(v_val_974_);
lean_dec(v_val_974_);
v___x_1015_ = l_Nat_reprFast(v_a_1014_);
lean_dec(v_a_1014_);
v___y_1008_ = v___x_1015_;
goto v___jp_1007_;
}
else
{
lean_object* v_abs_1016_; lean_object* v_one_1017_; lean_object* v_a_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v_abs_1016_ = lean_nat_abs(v_val_974_);
lean_dec(v_val_974_);
v_one_1017_ = lean_unsigned_to_nat(1u);
v_a_1018_ = lean_nat_sub(v_abs_1016_, v_one_1017_);
lean_dec(v_abs_1016_);
v___x_1019_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1020_ = lean_nat_add(v_a_1018_, v_one_1017_);
lean_dec(v_a_1018_);
v___x_1021_ = l_Nat_reprFast(v___x_1020_);
lean_dec(v___x_1020_);
v___x_1022_ = lean_string_append(v___x_1019_, v___x_1021_);
lean_dec_ref(v___x_1021_);
v___y_1008_ = v___x_1022_;
goto v___jp_1007_;
}
v___jp_1007_:
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1009_ = lean_string_append(v___x_1006_, v___y_1008_);
lean_dec_ref(v___y_1008_);
v___x_1010_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1011_ = lean_string_append(v___x_1009_, v___x_1010_);
v___y_919_ = v___x_1011_;
goto v___jp_918_;
}
}
}
else
{
lean_object* v___x_1023_; 
lean_dec(v_val_975_);
lean_dec(v_val_974_);
v___x_1023_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_919_ = v___x_1023_;
goto v___jp_918_;
}
}
else
{
lean_object* v_val_956_; lean_object* v___x_957_; lean_object* v___y_959_; lean_object* v_intZero_963_; uint8_t v_isNeg_964_; 
v_val_956_ = lean_ctor_get(v_lowerBound_913_, 0);
lean_inc(v_val_956_);
lean_dec_ref_known(v_lowerBound_913_, 1);
v___x_957_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_963_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_964_ = lean_int_dec_lt(v_val_956_, v_intZero_963_);
if (v_isNeg_964_ == 0)
{
lean_object* v_a_965_; lean_object* v___x_966_; 
v_a_965_ = lean_nat_abs(v_val_956_);
lean_dec(v_val_956_);
v___x_966_ = l_Nat_reprFast(v_a_965_);
lean_dec(v_a_965_);
v___y_959_ = v___x_966_;
goto v___jp_958_;
}
else
{
lean_object* v_abs_967_; lean_object* v_one_968_; lean_object* v_a_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_abs_967_ = lean_nat_abs(v_val_956_);
lean_dec(v_val_956_);
v_one_968_ = lean_unsigned_to_nat(1u);
v_a_969_ = lean_nat_sub(v_abs_967_, v_one_968_);
lean_dec(v_abs_967_);
v___x_970_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_971_ = lean_nat_add(v_a_969_, v_one_968_);
lean_dec(v_a_969_);
v___x_972_ = l_Nat_reprFast(v___x_971_);
lean_dec(v___x_971_);
v___x_973_ = lean_string_append(v___x_970_, v___x_972_);
lean_dec_ref(v___x_972_);
v___y_959_ = v___x_973_;
goto v___jp_958_;
}
v___jp_958_:
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v___x_960_ = lean_string_append(v___x_957_, v___y_959_);
lean_dec_ref(v___y_959_);
v___x_961_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_962_ = lean_string_append(v___x_960_, v___x_961_);
v___y_919_ = v___x_962_;
goto v___jp_918_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_914_))
{
lean_object* v_val_938_; lean_object* v___x_939_; lean_object* v___y_941_; lean_object* v_intZero_945_; uint8_t v_isNeg_946_; 
v_val_938_ = lean_ctor_get(v_upperBound_914_, 0);
lean_inc(v_val_938_);
lean_dec_ref_known(v_upperBound_914_, 1);
v___x_939_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_945_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_946_ = lean_int_dec_lt(v_val_938_, v_intZero_945_);
if (v_isNeg_946_ == 0)
{
lean_object* v_a_947_; lean_object* v___x_948_; 
v_a_947_ = lean_nat_abs(v_val_938_);
lean_dec(v_val_938_);
v___x_948_ = l_Nat_reprFast(v_a_947_);
lean_dec(v_a_947_);
v___y_941_ = v___x_948_;
goto v___jp_940_;
}
else
{
lean_object* v_abs_949_; lean_object* v_one_950_; lean_object* v_a_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v_abs_949_ = lean_nat_abs(v_val_938_);
lean_dec(v_val_938_);
v_one_950_ = lean_unsigned_to_nat(1u);
v_a_951_ = lean_nat_sub(v_abs_949_, v_one_950_);
lean_dec(v_abs_949_);
v___x_952_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_953_ = lean_nat_add(v_a_951_, v_one_950_);
lean_dec(v_a_951_);
v___x_954_ = l_Nat_reprFast(v___x_953_);
lean_dec(v___x_953_);
v___x_955_ = lean_string_append(v___x_952_, v___x_954_);
lean_dec_ref(v___x_954_);
v___y_941_ = v___x_955_;
goto v___jp_940_;
}
v___jp_940_:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_942_ = lean_string_append(v___x_939_, v___y_941_);
lean_dec_ref(v___y_941_);
v___x_943_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_944_ = lean_string_append(v___x_942_, v___x_943_);
v___y_919_ = v___x_944_;
goto v___jp_918_;
}
}
else
{
lean_object* v___x_937_; 
v___x_937_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_919_ = v___x_937_;
goto v___jp_918_;
}
}
v___jp_918_:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_920_ = lean_string_append(v___x_917_, v___y_919_);
lean_dec_ref(v___y_919_);
v___x_921_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__10));
v___x_922_ = lean_string_append(v___x_920_, v___x_921_);
lean_inc(v_x_677_);
v___x_923_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_909_, v_x_677_, v_j_911_);
v___x_924_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_923_);
v___x_925_ = lean_string_append(v___x_922_, v___x_924_);
lean_dec_ref(v___x_924_);
v___x_926_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_927_ = lean_string_append(v___x_925_, v___x_926_);
v___x_928_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_t_910_, v_x_677_, v_k_912_);
v___x_929_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_928_);
v___x_930_ = lean_string_append(v___x_927_, v___x_929_);
lean_dec_ref(v___x_929_);
return v___x_930_;
}
v___jp_931_:
{
lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_934_ = lean_string_append(v___y_932_, v___y_933_);
lean_dec_ref(v___y_933_);
v___x_935_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_936_ = lean_string_append(v___x_934_, v___x_935_);
v___y_919_ = v___x_936_;
goto v___jp_918_;
}
}
case 3:
{
lean_object* v_s_1024_; lean_object* v_t_1025_; lean_object* v_x_1026_; lean_object* v_y_1027_; lean_object* v_a_1028_; lean_object* v_j_1029_; lean_object* v_b_1030_; lean_object* v_k_1031_; lean_object* v_lowerBound_1032_; lean_object* v_upperBound_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___y_1038_; lean_object* v___y_1059_; lean_object* v___y_1060_; 
v_s_1024_ = lean_ctor_get(v_x_678_, 0);
lean_inc_ref(v_s_1024_);
v_t_1025_ = lean_ctor_get(v_x_678_, 1);
lean_inc_ref(v_t_1025_);
v_x_1026_ = lean_ctor_get(v_x_678_, 2);
lean_inc(v_x_1026_);
v_y_1027_ = lean_ctor_get(v_x_678_, 3);
lean_inc(v_y_1027_);
v_a_1028_ = lean_ctor_get(v_x_678_, 4);
lean_inc(v_a_1028_);
v_j_1029_ = lean_ctor_get(v_x_678_, 5);
lean_inc_ref(v_j_1029_);
v_b_1030_ = lean_ctor_get(v_x_678_, 6);
lean_inc(v_b_1030_);
v_k_1031_ = lean_ctor_get(v_x_678_, 7);
lean_inc_ref(v_k_1031_);
lean_dec_ref_known(v_x_678_, 8);
v_lowerBound_1032_ = lean_ctor_get(v_s_676_, 0);
lean_inc(v_lowerBound_1032_);
v_upperBound_1033_ = lean_ctor_get(v_s_676_, 1);
lean_inc(v_upperBound_1033_);
lean_dec_ref(v_s_676_);
v___x_1034_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_677_);
lean_dec(v_x_677_);
v___x_1035_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_1036_ = lean_string_append(v___x_1034_, v___x_1035_);
if (!lean_is_scalar(v_lowerBound_1032_))
{
if (!lean_is_scalar(v_upperBound_1033_))
{
lean_object* v_val_1101_; lean_object* v_val_1102_; uint8_t v___x_1103_; 
v_val_1101_ = lean_ctor_get(v_lowerBound_1032_, 0);
lean_inc(v_val_1101_);
lean_dec_ref_known(v_lowerBound_1032_, 1);
v_val_1102_ = lean_ctor_get(v_upperBound_1033_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v_upperBound_1033_, 1);
v___x_1103_ = lean_int_dec_lt(v_val_1102_, v_val_1101_);
if (v___x_1103_ == 0)
{
uint8_t v___x_1104_; 
v___x_1104_ = lean_int_dec_eq(v_val_1101_, v_val_1102_);
if (v___x_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___y_1107_; lean_object* v_intZero_1122_; uint8_t v_isNeg_1123_; 
v___x_1105_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1122_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1123_ = lean_int_dec_lt(v_val_1101_, v_intZero_1122_);
if (v_isNeg_1123_ == 0)
{
lean_object* v_a_1124_; lean_object* v___x_1125_; 
v_a_1124_ = lean_nat_abs(v_val_1101_);
lean_dec(v_val_1101_);
v___x_1125_ = l_Nat_reprFast(v_a_1124_);
lean_dec(v_a_1124_);
v___y_1107_ = v___x_1125_;
goto v___jp_1106_;
}
else
{
lean_object* v_abs_1126_; lean_object* v_one_1127_; lean_object* v_a_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v_abs_1126_ = lean_nat_abs(v_val_1101_);
lean_dec(v_val_1101_);
v_one_1127_ = lean_unsigned_to_nat(1u);
v_a_1128_ = lean_nat_sub(v_abs_1126_, v_one_1127_);
lean_dec(v_abs_1126_);
v___x_1129_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1130_ = lean_nat_add(v_a_1128_, v_one_1127_);
lean_dec(v_a_1128_);
v___x_1131_ = l_Nat_reprFast(v___x_1130_);
lean_dec(v___x_1130_);
v___x_1132_ = lean_string_append(v___x_1129_, v___x_1131_);
lean_dec_ref(v___x_1131_);
v___y_1107_ = v___x_1132_;
goto v___jp_1106_;
}
v___jp_1106_:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v_intZero_1111_; uint8_t v_isNeg_1112_; 
v___x_1108_ = lean_string_append(v___x_1105_, v___y_1107_);
lean_dec_ref(v___y_1107_);
v___x_1109_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_1110_ = lean_string_append(v___x_1108_, v___x_1109_);
v_intZero_1111_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1112_ = lean_int_dec_lt(v_val_1102_, v_intZero_1111_);
if (v_isNeg_1112_ == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1114_; 
v_a_1113_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v___x_1114_ = l_Nat_reprFast(v_a_1113_);
lean_dec(v_a_1113_);
v___y_1059_ = v___x_1110_;
v___y_1060_ = v___x_1114_;
goto v___jp_1058_;
}
else
{
lean_object* v_abs_1115_; lean_object* v_one_1116_; lean_object* v_a_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v_abs_1115_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v_one_1116_ = lean_unsigned_to_nat(1u);
v_a_1117_ = lean_nat_sub(v_abs_1115_, v_one_1116_);
lean_dec(v_abs_1115_);
v___x_1118_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1119_ = lean_nat_add(v_a_1117_, v_one_1116_);
lean_dec(v_a_1117_);
v___x_1120_ = l_Nat_reprFast(v___x_1119_);
lean_dec(v___x_1119_);
v___x_1121_ = lean_string_append(v___x_1118_, v___x_1120_);
lean_dec_ref(v___x_1120_);
v___y_1059_ = v___x_1110_;
v___y_1060_ = v___x_1121_;
goto v___jp_1058_;
}
}
}
else
{
lean_object* v___x_1133_; lean_object* v___y_1135_; lean_object* v_intZero_1139_; uint8_t v_isNeg_1140_; 
lean_dec(v_val_1102_);
v___x_1133_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1139_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1140_ = lean_int_dec_lt(v_val_1101_, v_intZero_1139_);
if (v_isNeg_1140_ == 0)
{
lean_object* v_a_1141_; lean_object* v___x_1142_; 
v_a_1141_ = lean_nat_abs(v_val_1101_);
lean_dec(v_val_1101_);
v___x_1142_ = l_Nat_reprFast(v_a_1141_);
lean_dec(v_a_1141_);
v___y_1135_ = v___x_1142_;
goto v___jp_1134_;
}
else
{
lean_object* v_abs_1143_; lean_object* v_one_1144_; lean_object* v_a_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v_abs_1143_ = lean_nat_abs(v_val_1101_);
lean_dec(v_val_1101_);
v_one_1144_ = lean_unsigned_to_nat(1u);
v_a_1145_ = lean_nat_sub(v_abs_1143_, v_one_1144_);
lean_dec(v_abs_1143_);
v___x_1146_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1147_ = lean_nat_add(v_a_1145_, v_one_1144_);
lean_dec(v_a_1145_);
v___x_1148_ = l_Nat_reprFast(v___x_1147_);
lean_dec(v___x_1147_);
v___x_1149_ = lean_string_append(v___x_1146_, v___x_1148_);
lean_dec_ref(v___x_1148_);
v___y_1135_ = v___x_1149_;
goto v___jp_1134_;
}
v___jp_1134_:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1136_ = lean_string_append(v___x_1133_, v___y_1135_);
lean_dec_ref(v___y_1135_);
v___x_1137_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1138_ = lean_string_append(v___x_1136_, v___x_1137_);
v___y_1038_ = v___x_1138_;
goto v___jp_1037_;
}
}
}
else
{
lean_object* v___x_1150_; 
lean_dec(v_val_1102_);
lean_dec(v_val_1101_);
v___x_1150_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_1038_ = v___x_1150_;
goto v___jp_1037_;
}
}
else
{
lean_object* v_val_1083_; lean_object* v___x_1084_; lean_object* v___y_1086_; lean_object* v_intZero_1090_; uint8_t v_isNeg_1091_; 
v_val_1083_ = lean_ctor_get(v_lowerBound_1032_, 0);
lean_inc(v_val_1083_);
lean_dec_ref_known(v_lowerBound_1032_, 1);
v___x_1084_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1090_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1091_ = lean_int_dec_lt(v_val_1083_, v_intZero_1090_);
if (v_isNeg_1091_ == 0)
{
lean_object* v_a_1092_; lean_object* v___x_1093_; 
v_a_1092_ = lean_nat_abs(v_val_1083_);
lean_dec(v_val_1083_);
v___x_1093_ = l_Nat_reprFast(v_a_1092_);
lean_dec(v_a_1092_);
v___y_1086_ = v___x_1093_;
goto v___jp_1085_;
}
else
{
lean_object* v_abs_1094_; lean_object* v_one_1095_; lean_object* v_a_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v_abs_1094_ = lean_nat_abs(v_val_1083_);
lean_dec(v_val_1083_);
v_one_1095_ = lean_unsigned_to_nat(1u);
v_a_1096_ = lean_nat_sub(v_abs_1094_, v_one_1095_);
lean_dec(v_abs_1094_);
v___x_1097_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1098_ = lean_nat_add(v_a_1096_, v_one_1095_);
lean_dec(v_a_1096_);
v___x_1099_ = l_Nat_reprFast(v___x_1098_);
lean_dec(v___x_1098_);
v___x_1100_ = lean_string_append(v___x_1097_, v___x_1099_);
lean_dec_ref(v___x_1099_);
v___y_1086_ = v___x_1100_;
goto v___jp_1085_;
}
v___jp_1085_:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1087_ = lean_string_append(v___x_1084_, v___y_1086_);
lean_dec_ref(v___y_1086_);
v___x_1088_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_1089_ = lean_string_append(v___x_1087_, v___x_1088_);
v___y_1038_ = v___x_1089_;
goto v___jp_1037_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_1033_))
{
lean_object* v_val_1065_; lean_object* v___x_1066_; lean_object* v___y_1068_; lean_object* v_intZero_1072_; uint8_t v_isNeg_1073_; 
v_val_1065_ = lean_ctor_get(v_upperBound_1033_, 0);
lean_inc(v_val_1065_);
lean_dec_ref_known(v_upperBound_1033_, 1);
v___x_1066_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_1072_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1073_ = lean_int_dec_lt(v_val_1065_, v_intZero_1072_);
if (v_isNeg_1073_ == 0)
{
lean_object* v_a_1074_; lean_object* v___x_1075_; 
v_a_1074_ = lean_nat_abs(v_val_1065_);
lean_dec(v_val_1065_);
v___x_1075_ = l_Nat_reprFast(v_a_1074_);
lean_dec(v_a_1074_);
v___y_1068_ = v___x_1075_;
goto v___jp_1067_;
}
else
{
lean_object* v_abs_1076_; lean_object* v_one_1077_; lean_object* v_a_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_abs_1076_ = lean_nat_abs(v_val_1065_);
lean_dec(v_val_1065_);
v_one_1077_ = lean_unsigned_to_nat(1u);
v_a_1078_ = lean_nat_sub(v_abs_1076_, v_one_1077_);
lean_dec(v_abs_1076_);
v___x_1079_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1080_ = lean_nat_add(v_a_1078_, v_one_1077_);
lean_dec(v_a_1078_);
v___x_1081_ = l_Nat_reprFast(v___x_1080_);
lean_dec(v___x_1080_);
v___x_1082_ = lean_string_append(v___x_1079_, v___x_1081_);
lean_dec_ref(v___x_1081_);
v___y_1068_ = v___x_1082_;
goto v___jp_1067_;
}
v___jp_1067_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1069_ = lean_string_append(v___x_1066_, v___y_1068_);
lean_dec_ref(v___y_1068_);
v___x_1070_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1071_ = lean_string_append(v___x_1069_, v___x_1070_);
v___y_1038_ = v___x_1071_;
goto v___jp_1037_;
}
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_1038_ = v___x_1064_;
goto v___jp_1037_;
}
}
v___jp_1037_:
{
lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1039_ = lean_string_append(v___x_1036_, v___y_1038_);
lean_dec_ref(v___y_1038_);
v___x_1040_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__11));
v___x_1041_ = lean_string_append(v___x_1039_, v___x_1040_);
v___x_1042_ = l_Int_repr(v_a_1028_);
lean_dec(v_a_1028_);
v___x_1043_ = lean_string_append(v___x_1041_, v___x_1042_);
lean_dec_ref(v___x_1042_);
v___x_1044_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__12));
v___x_1045_ = lean_string_append(v___x_1043_, v___x_1044_);
v___x_1046_ = l_Int_repr(v_b_1030_);
lean_dec(v_b_1030_);
v___x_1047_ = lean_string_append(v___x_1045_, v___x_1046_);
lean_dec_ref(v___x_1046_);
v___x_1048_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__13));
v___x_1049_ = lean_string_append(v___x_1047_, v___x_1048_);
v___x_1050_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_1024_, v_x_1026_, v_j_1029_);
v___x_1051_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1050_);
v___x_1052_ = lean_string_append(v___x_1049_, v___x_1051_);
lean_dec_ref(v___x_1051_);
v___x_1053_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_1054_ = lean_string_append(v___x_1052_, v___x_1053_);
v___x_1055_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_t_1025_, v_y_1027_, v_k_1031_);
v___x_1056_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1055_);
v___x_1057_ = lean_string_append(v___x_1054_, v___x_1056_);
lean_dec_ref(v___x_1056_);
return v___x_1057_;
}
v___jp_1058_:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = lean_string_append(v___y_1059_, v___y_1060_);
lean_dec_ref(v___y_1060_);
v___x_1062_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1063_ = lean_string_append(v___x_1061_, v___x_1062_);
v___y_1038_ = v___x_1063_;
goto v___jp_1037_;
}
}
case 4:
{
lean_object* v_m_1151_; lean_object* v_r_1152_; lean_object* v_i_1153_; lean_object* v_x_1154_; lean_object* v_j_1155_; lean_object* v_lowerBound_1156_; lean_object* v_upperBound_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___y_1162_; lean_object* v___y_1179_; lean_object* v___y_1180_; 
v_m_1151_ = lean_ctor_get(v_x_678_, 0);
lean_inc(v_m_1151_);
v_r_1152_ = lean_ctor_get(v_x_678_, 1);
lean_inc(v_r_1152_);
v_i_1153_ = lean_ctor_get(v_x_678_, 2);
lean_inc(v_i_1153_);
v_x_1154_ = lean_ctor_get(v_x_678_, 3);
lean_inc(v_x_1154_);
v_j_1155_ = lean_ctor_get(v_x_678_, 4);
lean_inc_ref(v_j_1155_);
lean_dec_ref_known(v_x_678_, 5);
v_lowerBound_1156_ = lean_ctor_get(v_s_676_, 0);
lean_inc(v_lowerBound_1156_);
v_upperBound_1157_ = lean_ctor_get(v_s_676_, 1);
lean_inc(v_upperBound_1157_);
lean_dec_ref(v_s_676_);
v___x_1158_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_677_);
lean_dec(v_x_677_);
v___x_1159_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_1160_ = lean_string_append(v___x_1158_, v___x_1159_);
if (!lean_is_scalar(v_lowerBound_1156_))
{
if (!lean_is_scalar(v_upperBound_1157_))
{
lean_object* v_val_1221_; lean_object* v_val_1222_; uint8_t v___x_1223_; 
v_val_1221_ = lean_ctor_get(v_lowerBound_1156_, 0);
lean_inc(v_val_1221_);
lean_dec_ref_known(v_lowerBound_1156_, 1);
v_val_1222_ = lean_ctor_get(v_upperBound_1157_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v_upperBound_1157_, 1);
v___x_1223_ = lean_int_dec_lt(v_val_1222_, v_val_1221_);
if (v___x_1223_ == 0)
{
uint8_t v___x_1224_; 
v___x_1224_ = lean_int_dec_eq(v_val_1221_, v_val_1222_);
if (v___x_1224_ == 0)
{
lean_object* v___x_1225_; lean_object* v___y_1227_; lean_object* v_intZero_1242_; uint8_t v_isNeg_1243_; 
v___x_1225_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1242_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1243_ = lean_int_dec_lt(v_val_1221_, v_intZero_1242_);
if (v_isNeg_1243_ == 0)
{
lean_object* v_a_1244_; lean_object* v___x_1245_; 
v_a_1244_ = lean_nat_abs(v_val_1221_);
lean_dec(v_val_1221_);
v___x_1245_ = l_Nat_reprFast(v_a_1244_);
lean_dec(v_a_1244_);
v___y_1227_ = v___x_1245_;
goto v___jp_1226_;
}
else
{
lean_object* v_abs_1246_; lean_object* v_one_1247_; lean_object* v_a_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v_abs_1246_ = lean_nat_abs(v_val_1221_);
lean_dec(v_val_1221_);
v_one_1247_ = lean_unsigned_to_nat(1u);
v_a_1248_ = lean_nat_sub(v_abs_1246_, v_one_1247_);
lean_dec(v_abs_1246_);
v___x_1249_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1250_ = lean_nat_add(v_a_1248_, v_one_1247_);
lean_dec(v_a_1248_);
v___x_1251_ = l_Nat_reprFast(v___x_1250_);
lean_dec(v___x_1250_);
v___x_1252_ = lean_string_append(v___x_1249_, v___x_1251_);
lean_dec_ref(v___x_1251_);
v___y_1227_ = v___x_1252_;
goto v___jp_1226_;
}
v___jp_1226_:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v_intZero_1231_; uint8_t v_isNeg_1232_; 
v___x_1228_ = lean_string_append(v___x_1225_, v___y_1227_);
lean_dec_ref(v___y_1227_);
v___x_1229_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_1230_ = lean_string_append(v___x_1228_, v___x_1229_);
v_intZero_1231_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1232_ = lean_int_dec_lt(v_val_1222_, v_intZero_1231_);
if (v_isNeg_1232_ == 0)
{
lean_object* v_a_1233_; lean_object* v___x_1234_; 
v_a_1233_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v___x_1234_ = l_Nat_reprFast(v_a_1233_);
lean_dec(v_a_1233_);
v___y_1179_ = v___x_1230_;
v___y_1180_ = v___x_1234_;
goto v___jp_1178_;
}
else
{
lean_object* v_abs_1235_; lean_object* v_one_1236_; lean_object* v_a_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v_abs_1235_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v_one_1236_ = lean_unsigned_to_nat(1u);
v_a_1237_ = lean_nat_sub(v_abs_1235_, v_one_1236_);
lean_dec(v_abs_1235_);
v___x_1238_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1239_ = lean_nat_add(v_a_1237_, v_one_1236_);
lean_dec(v_a_1237_);
v___x_1240_ = l_Nat_reprFast(v___x_1239_);
lean_dec(v___x_1239_);
v___x_1241_ = lean_string_append(v___x_1238_, v___x_1240_);
lean_dec_ref(v___x_1240_);
v___y_1179_ = v___x_1230_;
v___y_1180_ = v___x_1241_;
goto v___jp_1178_;
}
}
}
else
{
lean_object* v___x_1253_; lean_object* v___y_1255_; lean_object* v_intZero_1259_; uint8_t v_isNeg_1260_; 
lean_dec(v_val_1222_);
v___x_1253_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1259_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1260_ = lean_int_dec_lt(v_val_1221_, v_intZero_1259_);
if (v_isNeg_1260_ == 0)
{
lean_object* v_a_1261_; lean_object* v___x_1262_; 
v_a_1261_ = lean_nat_abs(v_val_1221_);
lean_dec(v_val_1221_);
v___x_1262_ = l_Nat_reprFast(v_a_1261_);
lean_dec(v_a_1261_);
v___y_1255_ = v___x_1262_;
goto v___jp_1254_;
}
else
{
lean_object* v_abs_1263_; lean_object* v_one_1264_; lean_object* v_a_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; 
v_abs_1263_ = lean_nat_abs(v_val_1221_);
lean_dec(v_val_1221_);
v_one_1264_ = lean_unsigned_to_nat(1u);
v_a_1265_ = lean_nat_sub(v_abs_1263_, v_one_1264_);
lean_dec(v_abs_1263_);
v___x_1266_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1267_ = lean_nat_add(v_a_1265_, v_one_1264_);
lean_dec(v_a_1265_);
v___x_1268_ = l_Nat_reprFast(v___x_1267_);
lean_dec(v___x_1267_);
v___x_1269_ = lean_string_append(v___x_1266_, v___x_1268_);
lean_dec_ref(v___x_1268_);
v___y_1255_ = v___x_1269_;
goto v___jp_1254_;
}
v___jp_1254_:
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1256_ = lean_string_append(v___x_1253_, v___y_1255_);
lean_dec_ref(v___y_1255_);
v___x_1257_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1258_ = lean_string_append(v___x_1256_, v___x_1257_);
v___y_1162_ = v___x_1258_;
goto v___jp_1161_;
}
}
}
else
{
lean_object* v___x_1270_; 
lean_dec(v_val_1222_);
lean_dec(v_val_1221_);
v___x_1270_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_1162_ = v___x_1270_;
goto v___jp_1161_;
}
}
else
{
lean_object* v_val_1203_; lean_object* v___x_1204_; lean_object* v___y_1206_; lean_object* v_intZero_1210_; uint8_t v_isNeg_1211_; 
v_val_1203_ = lean_ctor_get(v_lowerBound_1156_, 0);
lean_inc(v_val_1203_);
lean_dec_ref_known(v_lowerBound_1156_, 1);
v___x_1204_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1210_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1211_ = lean_int_dec_lt(v_val_1203_, v_intZero_1210_);
if (v_isNeg_1211_ == 0)
{
lean_object* v_a_1212_; lean_object* v___x_1213_; 
v_a_1212_ = lean_nat_abs(v_val_1203_);
lean_dec(v_val_1203_);
v___x_1213_ = l_Nat_reprFast(v_a_1212_);
lean_dec(v_a_1212_);
v___y_1206_ = v___x_1213_;
goto v___jp_1205_;
}
else
{
lean_object* v_abs_1214_; lean_object* v_one_1215_; lean_object* v_a_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; 
v_abs_1214_ = lean_nat_abs(v_val_1203_);
lean_dec(v_val_1203_);
v_one_1215_ = lean_unsigned_to_nat(1u);
v_a_1216_ = lean_nat_sub(v_abs_1214_, v_one_1215_);
lean_dec(v_abs_1214_);
v___x_1217_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1218_ = lean_nat_add(v_a_1216_, v_one_1215_);
lean_dec(v_a_1216_);
v___x_1219_ = l_Nat_reprFast(v___x_1218_);
lean_dec(v___x_1218_);
v___x_1220_ = lean_string_append(v___x_1217_, v___x_1219_);
lean_dec_ref(v___x_1219_);
v___y_1206_ = v___x_1220_;
goto v___jp_1205_;
}
v___jp_1205_:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1207_ = lean_string_append(v___x_1204_, v___y_1206_);
lean_dec_ref(v___y_1206_);
v___x_1208_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_1209_ = lean_string_append(v___x_1207_, v___x_1208_);
v___y_1162_ = v___x_1209_;
goto v___jp_1161_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_1157_))
{
lean_object* v_val_1185_; lean_object* v___x_1186_; lean_object* v___y_1188_; lean_object* v_intZero_1192_; uint8_t v_isNeg_1193_; 
v_val_1185_ = lean_ctor_get(v_upperBound_1157_, 0);
lean_inc(v_val_1185_);
lean_dec_ref_known(v_upperBound_1157_, 1);
v___x_1186_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_1192_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1193_ = lean_int_dec_lt(v_val_1185_, v_intZero_1192_);
if (v_isNeg_1193_ == 0)
{
lean_object* v_a_1194_; lean_object* v___x_1195_; 
v_a_1194_ = lean_nat_abs(v_val_1185_);
lean_dec(v_val_1185_);
v___x_1195_ = l_Nat_reprFast(v_a_1194_);
lean_dec(v_a_1194_);
v___y_1188_ = v___x_1195_;
goto v___jp_1187_;
}
else
{
lean_object* v_abs_1196_; lean_object* v_one_1197_; lean_object* v_a_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; 
v_abs_1196_ = lean_nat_abs(v_val_1185_);
lean_dec(v_val_1185_);
v_one_1197_ = lean_unsigned_to_nat(1u);
v_a_1198_ = lean_nat_sub(v_abs_1196_, v_one_1197_);
lean_dec(v_abs_1196_);
v___x_1199_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1200_ = lean_nat_add(v_a_1198_, v_one_1197_);
lean_dec(v_a_1198_);
v___x_1201_ = l_Nat_reprFast(v___x_1200_);
lean_dec(v___x_1200_);
v___x_1202_ = lean_string_append(v___x_1199_, v___x_1201_);
lean_dec_ref(v___x_1201_);
v___y_1188_ = v___x_1202_;
goto v___jp_1187_;
}
v___jp_1187_:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1189_ = lean_string_append(v___x_1186_, v___y_1188_);
lean_dec_ref(v___y_1188_);
v___x_1190_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1191_ = lean_string_append(v___x_1189_, v___x_1190_);
v___y_1162_ = v___x_1191_;
goto v___jp_1161_;
}
}
else
{
lean_object* v___x_1184_; 
v___x_1184_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_1162_ = v___x_1184_;
goto v___jp_1161_;
}
}
v___jp_1161_:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v___x_1163_ = lean_string_append(v___x_1160_, v___y_1162_);
lean_dec_ref(v___y_1162_);
v___x_1164_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__14));
v___x_1165_ = lean_string_append(v___x_1163_, v___x_1164_);
v___x_1166_ = l_Nat_reprFast(v_m_1151_);
lean_dec(v_m_1151_);
v___x_1167_ = lean_string_append(v___x_1165_, v___x_1166_);
lean_dec_ref(v___x_1166_);
v___x_1168_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__15));
v___x_1169_ = lean_string_append(v___x_1167_, v___x_1168_);
v___x_1170_ = l_Nat_reprFast(v_i_1153_);
lean_dec(v_i_1153_);
v___x_1171_ = lean_string_append(v___x_1169_, v___x_1170_);
lean_dec_ref(v___x_1170_);
v___x_1172_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__16));
v___x_1173_ = lean_string_append(v___x_1171_, v___x_1172_);
v___x_1174_ = l_Lean_Omega_Constraint_exact(v_r_1152_);
v___x_1175_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v___x_1174_, v_x_1154_, v_j_1155_);
v___x_1176_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1175_);
v___x_1177_ = lean_string_append(v___x_1173_, v___x_1176_);
lean_dec_ref(v___x_1176_);
return v___x_1177_;
}
v___jp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1181_ = lean_string_append(v___y_1179_, v___y_1180_);
lean_dec_ref(v___y_1180_);
v___x_1182_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1183_ = lean_string_append(v___x_1181_, v___x_1182_);
v___y_1162_ = v___x_1183_;
goto v___jp_1161_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_instToString(lean_object* v_s_1271_, lean_object* v_x_1272_){
_start:
{
lean_object* v___x_1273_; 
v___x_1273_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Justification_toString), 3, 2);
lean_closure_set(v___x_1273_, 0, v_s_1271_);
lean_closure_set(v___x_1273_, 1, v_x_1272_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(lean_object* v_nilFn_1274_, lean_object* v_consFn_1275_, lean_object* v_x_1276_){
_start:
{
if (!lean_is_scalar(v_x_1276_))
{
lean_object* v_head_1277_; lean_object* v_tail_1278_; lean_object* v___y_1280_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
v_head_1277_ = lean_ctor_get(v_x_1276_, 0);
v_tail_1278_ = lean_ctor_get(v_x_1276_, 1);
v___x_1283_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1284_ = lean_int_dec_le(v___x_1283_, v_head_1277_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1285_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1286_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1287_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1288_ = lean_int_neg(v_head_1277_);
v___x_1289_ = l_Int_toNat(v___x_1288_);
lean_dec(v___x_1288_);
v___x_1290_ = l_Lean_instToExprInt_mkNat(v___x_1289_);
v___x_1291_ = l_Lean_mkApp3(v___x_1285_, v___x_1286_, v___x_1287_, v___x_1290_);
v___y_1280_ = v___x_1291_;
goto v___jp_1279_;
}
else
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1292_ = l_Int_toNat(v_head_1277_);
v___x_1293_ = l_Lean_instToExprInt_mkNat(v___x_1292_);
v___y_1280_ = v___x_1293_;
goto v___jp_1279_;
}
v___jp_1279_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
lean_inc_ref(v_consFn_1275_);
v___x_1281_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nilFn_1274_, v_consFn_1275_, v_tail_1278_);
v___x_1282_ = l_Lean_mkAppB(v_consFn_1275_, v___y_1280_, v___x_1281_);
return v___x_1282_;
}
}
else
{
lean_dec_ref(v_consFn_1275_);
lean_inc_ref(v_nilFn_1274_);
return v_nilFn_1274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0___boxed(lean_object* v_nilFn_1294_, lean_object* v_consFn_1295_, lean_object* v_x_1296_){
_start:
{
lean_object* v_res_1297_; 
v_res_1297_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nilFn_1294_, v_consFn_1295_, v_x_1296_);
lean_dec(v_x_1296_);
lean_dec_ref(v_nilFn_1294_);
return v_res_1297_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2(void){
_start:
{
lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1303_ = lean_box(0);
v___x_1304_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1));
v___x_1305_ = l_Lean_Expr_const___override(v___x_1304_, v___x_1303_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof(lean_object* v_s_1306_, lean_object* v_x_1307_, lean_object* v_v_1308_, lean_object* v_prf_1309_){
_start:
{
lean_object* v___x_1310_; lean_object* v___y_1312_; lean_object* v_lowerBound_1317_; lean_object* v_upperBound_1318_; lean_object* v___x_1319_; lean_object* v_type_1320_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1328_; 
v___x_1310_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2);
v_lowerBound_1317_ = lean_ctor_get(v_s_1306_, 0);
v_upperBound_1318_ = lean_ctor_get(v_s_1306_, 1);
v___x_1319_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1320_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1317_))
{
lean_object* v_val_1345_; lean_object* v___x_1346_; lean_object* v___y_1348_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v_val_1345_ = lean_ctor_get(v_lowerBound_1317_, 0);
v___x_1346_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1350_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1351_ = lean_int_dec_le(v___x_1350_, v_val_1345_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1352_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1353_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1354_ = lean_int_neg(v_val_1345_);
v___x_1355_ = l_Int_toNat(v___x_1354_);
lean_dec(v___x_1354_);
v___x_1356_ = l_Lean_instToExprInt_mkNat(v___x_1355_);
v___x_1357_ = l_Lean_mkApp3(v___x_1352_, v_type_1320_, v___x_1353_, v___x_1356_);
v___y_1348_ = v___x_1357_;
goto v___jp_1347_;
}
else
{
lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = l_Int_toNat(v_val_1345_);
v___x_1359_ = l_Lean_instToExprInt_mkNat(v___x_1358_);
v___y_1348_ = v___x_1359_;
goto v___jp_1347_;
}
v___jp_1347_:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_mkAppB(v___x_1346_, v_type_1320_, v___y_1348_);
v___y_1328_ = v___x_1349_;
goto v___jp_1327_;
}
}
else
{
lean_object* v___x_1344_; 
v___x_1344_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1328_ = v___x_1344_;
goto v___jp_1327_;
}
v___jp_1311_:
{
lean_object* v_nil_1313_; lean_object* v_cons_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_nil_1313_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1314_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1315_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1313_, v_cons_1314_, v_x_1307_);
v___x_1316_ = l_Lean_mkApp4(v___x_1310_, v___y_1312_, v___x_1315_, v_v_1308_, v_prf_1309_);
return v___x_1316_;
}
v___jp_1321_:
{
lean_object* v___x_1325_; lean_object* v___x_1326_; 
lean_inc_ref(v___y_1322_);
v___x_1325_ = l_Lean_mkAppB(v___y_1322_, v_type_1320_, v___y_1324_);
v___x_1326_ = l_Lean_Expr_app___override(v___y_1323_, v___x_1325_);
v___y_1312_ = v___x_1326_;
goto v___jp_1311_;
}
v___jp_1327_:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_Expr_app___override(v___x_1319_, v___y_1328_);
if (!lean_is_scalar(v_upperBound_1318_))
{
lean_object* v_val_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v_val_1332_ = lean_ctor_get(v_upperBound_1318_, 0);
v___x_1333_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1334_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1335_ = lean_int_dec_le(v___x_1334_, v_val_1332_);
if (v___x_1335_ == 0)
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1336_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1337_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1338_ = lean_int_neg(v_val_1332_);
v___x_1339_ = l_Int_toNat(v___x_1338_);
lean_dec(v___x_1338_);
v___x_1340_ = l_Lean_instToExprInt_mkNat(v___x_1339_);
v___x_1341_ = l_Lean_mkApp3(v___x_1336_, v_type_1320_, v___x_1337_, v___x_1340_);
v___y_1322_ = v___x_1333_;
v___y_1323_ = v___x_1329_;
v___y_1324_ = v___x_1341_;
goto v___jp_1321_;
}
else
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = l_Int_toNat(v_val_1332_);
v___x_1343_ = l_Lean_instToExprInt_mkNat(v___x_1342_);
v___y_1322_ = v___x_1333_;
v___y_1323_ = v___x_1329_;
v___y_1324_ = v___x_1343_;
goto v___jp_1321_;
}
}
else
{
lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1330_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1331_ = l_Lean_Expr_app___override(v___x_1329_, v___x_1330_);
v___y_1312_ = v___x_1331_;
goto v___jp_1311_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___boxed(lean_object* v_s_1360_, lean_object* v_x_1361_, lean_object* v_v_1362_, lean_object* v_prf_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_Elab_Tactic_Omega_Justification_tidyProof(v_s_1360_, v_x_1361_, v_v_1362_, v_prf_1363_);
lean_dec(v_x_1361_);
lean_dec_ref(v_s_1360_);
return v_res_1364_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1371_ = lean_box(0);
v___x_1372_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1));
v___x_1373_ = l_Lean_Expr_const___override(v___x_1372_, v___x_1371_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof(lean_object* v_s_1374_, lean_object* v_t_1375_, lean_object* v_x_1376_, lean_object* v_v_1377_, lean_object* v_ps_1378_, lean_object* v_pt_1379_){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1431_; lean_object* v_lowerBound_1449_; lean_object* v_upperBound_1450_; lean_object* v___x_1451_; lean_object* v_type_1452_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1460_; 
v___x_1380_ = lean_box(0);
v___x_1381_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2);
v_lowerBound_1449_ = lean_ctor_get(v_s_1374_, 0);
v_upperBound_1450_ = lean_ctor_get(v_s_1374_, 1);
v___x_1451_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1452_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1449_))
{
lean_object* v_val_1477_; lean_object* v___x_1478_; lean_object* v___y_1480_; lean_object* v___x_1482_; uint8_t v___x_1483_; 
v_val_1477_ = lean_ctor_get(v_lowerBound_1449_, 0);
v___x_1478_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1482_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1483_ = lean_int_dec_le(v___x_1482_, v_val_1477_);
if (v___x_1483_ == 0)
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1484_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1485_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1486_ = lean_int_neg(v_val_1477_);
v___x_1487_ = l_Int_toNat(v___x_1486_);
lean_dec(v___x_1486_);
v___x_1488_ = l_Lean_instToExprInt_mkNat(v___x_1487_);
v___x_1489_ = l_Lean_mkApp3(v___x_1484_, v_type_1452_, v___x_1485_, v___x_1488_);
v___y_1480_ = v___x_1489_;
goto v___jp_1479_;
}
else
{
lean_object* v___x_1490_; lean_object* v___x_1491_; 
v___x_1490_ = l_Int_toNat(v_val_1477_);
v___x_1491_ = l_Lean_instToExprInt_mkNat(v___x_1490_);
v___y_1480_ = v___x_1491_;
goto v___jp_1479_;
}
v___jp_1479_:
{
lean_object* v___x_1481_; 
v___x_1481_ = l_Lean_mkAppB(v___x_1478_, v_type_1452_, v___y_1480_);
v___y_1460_ = v___x_1481_;
goto v___jp_1459_;
}
}
else
{
lean_object* v___x_1476_; 
v___x_1476_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1460_ = v___x_1476_;
goto v___jp_1459_;
}
v___jp_1382_:
{
lean_object* v_nil_1385_; lean_object* v_cons_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v_nil_1385_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1386_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1387_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1385_, v_cons_1386_, v_x_1376_);
v___x_1388_ = l_Lean_mkApp6(v___x_1381_, v___y_1383_, v___y_1384_, v___x_1387_, v_v_1377_, v_ps_1378_, v_pt_1379_);
return v___x_1388_;
}
v___jp_1389_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_inc_ref(v___y_1392_);
v___x_1395_ = l_Lean_mkAppB(v___y_1392_, v___y_1393_, v___y_1394_);
v___x_1396_ = l_Lean_Expr_app___override(v___y_1391_, v___x_1395_);
v___y_1383_ = v___y_1390_;
v___y_1384_ = v___x_1396_;
goto v___jp_1382_;
}
v___jp_1397_:
{
lean_object* v_upperBound_1403_; lean_object* v___x_1404_; 
v_upperBound_1403_ = lean_ctor_get(v_t_1375_, 1);
lean_inc_ref(v___y_1398_);
v___x_1404_ = l_Lean_Expr_app___override(v___y_1398_, v___y_1402_);
if (!lean_is_scalar(v_upperBound_1403_))
{
lean_object* v_val_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; uint8_t v___x_1411_; 
v_val_1408_ = lean_ctor_get(v_upperBound_1403_, 0);
v___x_1409_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1410_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1411_ = lean_int_dec_le(v___x_1410_, v_val_1408_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1412_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1413_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24));
lean_inc_ref(v___y_1399_);
v___x_1414_ = l_Lean_Name_mkStr2(v___y_1399_, v___x_1413_);
v___x_1415_ = l_Lean_Expr_const___override(v___x_1414_, v___x_1380_);
v___x_1416_ = lean_int_neg(v_val_1408_);
v___x_1417_ = l_Int_toNat(v___x_1416_);
lean_dec(v___x_1416_);
v___x_1418_ = l_Lean_instToExprInt_mkNat(v___x_1417_);
lean_inc_ref(v___y_1401_);
v___x_1419_ = l_Lean_mkApp3(v___x_1412_, v___y_1401_, v___x_1415_, v___x_1418_);
v___y_1390_ = v___y_1400_;
v___y_1391_ = v___x_1404_;
v___y_1392_ = v___x_1409_;
v___y_1393_ = v___y_1401_;
v___y_1394_ = v___x_1419_;
goto v___jp_1389_;
}
else
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = l_Int_toNat(v_val_1408_);
v___x_1421_ = l_Lean_instToExprInt_mkNat(v___x_1420_);
v___y_1390_ = v___y_1400_;
v___y_1391_ = v___x_1404_;
v___y_1392_ = v___x_1409_;
v___y_1393_ = v___y_1401_;
v___y_1394_ = v___x_1421_;
goto v___jp_1389_;
}
}
else
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v___x_1405_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_1406_ = l_Lean_Expr_app___override(v___x_1405_, v___y_1401_);
v___x_1407_ = l_Lean_Expr_app___override(v___x_1404_, v___x_1406_);
v___y_1383_ = v___y_1400_;
v___y_1384_ = v___x_1407_;
goto v___jp_1382_;
}
}
v___jp_1422_:
{
lean_object* v___x_1429_; 
lean_inc_ref(v___y_1427_);
lean_inc_ref(v___y_1424_);
v___x_1429_ = l_Lean_mkAppB(v___y_1424_, v___y_1427_, v___y_1428_);
v___y_1398_ = v___y_1423_;
v___y_1399_ = v___y_1426_;
v___y_1400_ = v___y_1425_;
v___y_1401_ = v___y_1427_;
v___y_1402_ = v___x_1429_;
goto v___jp_1397_;
}
v___jp_1430_:
{
lean_object* v_lowerBound_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v_type_1435_; 
v_lowerBound_1432_ = lean_ctor_get(v_t_1375_, 0);
v___x_1433_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v___x_1434_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4));
v_type_1435_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1432_))
{
lean_object* v_val_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; uint8_t v___x_1440_; 
v_val_1437_ = lean_ctor_get(v_lowerBound_1432_, 0);
v___x_1438_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1439_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1440_ = lean_int_dec_le(v___x_1439_, v_val_1437_);
if (v___x_1440_ == 0)
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1441_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1442_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1443_ = lean_int_neg(v_val_1437_);
v___x_1444_ = l_Int_toNat(v___x_1443_);
lean_dec(v___x_1443_);
v___x_1445_ = l_Lean_instToExprInt_mkNat(v___x_1444_);
v___x_1446_ = l_Lean_mkApp3(v___x_1441_, v_type_1435_, v___x_1442_, v___x_1445_);
v___y_1423_ = v___x_1433_;
v___y_1424_ = v___x_1438_;
v___y_1425_ = v___y_1431_;
v___y_1426_ = v___x_1434_;
v___y_1427_ = v_type_1435_;
v___y_1428_ = v___x_1446_;
goto v___jp_1422_;
}
else
{
lean_object* v___x_1447_; lean_object* v___x_1448_; 
v___x_1447_ = l_Int_toNat(v_val_1437_);
v___x_1448_ = l_Lean_instToExprInt_mkNat(v___x_1447_);
v___y_1423_ = v___x_1433_;
v___y_1424_ = v___x_1438_;
v___y_1425_ = v___y_1431_;
v___y_1426_ = v___x_1434_;
v___y_1427_ = v_type_1435_;
v___y_1428_ = v___x_1448_;
goto v___jp_1422_;
}
}
else
{
lean_object* v___x_1436_; 
v___x_1436_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1398_ = v___x_1433_;
v___y_1399_ = v___x_1434_;
v___y_1400_ = v___y_1431_;
v___y_1401_ = v_type_1435_;
v___y_1402_ = v___x_1436_;
goto v___jp_1397_;
}
}
v___jp_1453_:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
lean_inc_ref(v___y_1455_);
v___x_1457_ = l_Lean_mkAppB(v___y_1455_, v_type_1452_, v___y_1456_);
v___x_1458_ = l_Lean_Expr_app___override(v___y_1454_, v___x_1457_);
v___y_1431_ = v___x_1458_;
goto v___jp_1430_;
}
v___jp_1459_:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Lean_Expr_app___override(v___x_1451_, v___y_1460_);
if (!lean_is_scalar(v_upperBound_1450_))
{
lean_object* v_val_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; uint8_t v___x_1467_; 
v_val_1464_ = lean_ctor_get(v_upperBound_1450_, 0);
v___x_1465_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1466_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1467_ = lean_int_dec_le(v___x_1466_, v_val_1464_);
if (v___x_1467_ == 0)
{
lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1468_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1469_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1470_ = lean_int_neg(v_val_1464_);
v___x_1471_ = l_Int_toNat(v___x_1470_);
lean_dec(v___x_1470_);
v___x_1472_ = l_Lean_instToExprInt_mkNat(v___x_1471_);
v___x_1473_ = l_Lean_mkApp3(v___x_1468_, v_type_1452_, v___x_1469_, v___x_1472_);
v___y_1454_ = v___x_1461_;
v___y_1455_ = v___x_1465_;
v___y_1456_ = v___x_1473_;
goto v___jp_1453_;
}
else
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = l_Int_toNat(v_val_1464_);
v___x_1475_ = l_Lean_instToExprInt_mkNat(v___x_1474_);
v___y_1454_ = v___x_1461_;
v___y_1455_ = v___x_1465_;
v___y_1456_ = v___x_1475_;
goto v___jp_1453_;
}
}
else
{
lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1462_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1463_ = l_Lean_Expr_app___override(v___x_1461_, v___x_1462_);
v___y_1431_ = v___x_1463_;
goto v___jp_1430_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___boxed(lean_object* v_s_1492_, lean_object* v_t_1493_, lean_object* v_x_1494_, lean_object* v_v_1495_, lean_object* v_ps_1496_, lean_object* v_pt_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Lean_Elab_Tactic_Omega_Justification_combineProof(v_s_1492_, v_t_1493_, v_x_1494_, v_v_1495_, v_ps_1496_, v_pt_1497_);
lean_dec(v_x_1494_);
lean_dec_ref(v_t_1493_);
lean_dec_ref(v_s_1492_);
return v_res_1498_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2(void){
_start:
{
lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1504_ = lean_box(0);
v___x_1505_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1));
v___x_1506_ = l_Lean_Expr_const___override(v___x_1505_, v___x_1504_);
return v___x_1506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof(lean_object* v_s_1507_, lean_object* v_t_1508_, lean_object* v_a_1509_, lean_object* v_x_1510_, lean_object* v_b_1511_, lean_object* v_y_1512_, lean_object* v_v_1513_, lean_object* v_px_1514_, lean_object* v_py_1515_){
_start:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1602_; lean_object* v_lowerBound_1620_; lean_object* v_upperBound_1621_; lean_object* v___x_1622_; lean_object* v_type_1623_; lean_object* v___y_1625_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1631_; 
v___x_1516_ = lean_box(0);
v___x_1517_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2);
v_lowerBound_1620_ = lean_ctor_get(v_s_1507_, 0);
v_upperBound_1621_ = lean_ctor_get(v_s_1507_, 1);
v___x_1622_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1623_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1620_))
{
lean_object* v_val_1648_; lean_object* v___x_1649_; lean_object* v___y_1651_; lean_object* v___x_1653_; uint8_t v___x_1654_; 
v_val_1648_ = lean_ctor_get(v_lowerBound_1620_, 0);
v___x_1649_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1653_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1654_ = lean_int_dec_le(v___x_1653_, v_val_1648_);
if (v___x_1654_ == 0)
{
lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1655_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1656_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1657_ = lean_int_neg(v_val_1648_);
v___x_1658_ = l_Int_toNat(v___x_1657_);
lean_dec(v___x_1657_);
v___x_1659_ = l_Lean_instToExprInt_mkNat(v___x_1658_);
v___x_1660_ = l_Lean_mkApp3(v___x_1655_, v_type_1623_, v___x_1656_, v___x_1659_);
v___y_1651_ = v___x_1660_;
goto v___jp_1650_;
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1661_ = l_Int_toNat(v_val_1648_);
v___x_1662_ = l_Lean_instToExprInt_mkNat(v___x_1661_);
v___y_1651_ = v___x_1662_;
goto v___jp_1650_;
}
v___jp_1650_:
{
lean_object* v___x_1652_; 
v___x_1652_ = l_Lean_mkAppB(v___x_1649_, v_type_1623_, v___y_1651_);
v___y_1631_ = v___x_1652_;
goto v___jp_1630_;
}
}
else
{
lean_object* v___x_1647_; 
v___x_1647_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1631_ = v___x_1647_;
goto v___jp_1630_;
}
v___jp_1518_:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; 
v___x_1526_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v___y_1524_, v___y_1523_, v_y_1512_);
v___x_1527_ = l_Lean_mkApp9(v___x_1517_, v___y_1522_, v___y_1519_, v___y_1521_, v___y_1520_, v___y_1525_, v___x_1526_, v_v_1513_, v_px_1514_, v_py_1515_);
return v___x_1527_;
}
v___jp_1528_:
{
lean_object* v_type_1532_; lean_object* v_nil_1533_; lean_object* v_cons_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; uint8_t v___x_1537_; 
v_type_1532_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v_nil_1533_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1534_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1535_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1533_, v_cons_1534_, v_x_1510_);
v___x_1536_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1537_ = lean_int_dec_le(v___x_1536_, v_b_1511_);
if (v___x_1537_ == 0)
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; 
v___x_1538_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1539_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1540_ = lean_int_neg(v_b_1511_);
v___x_1541_ = l_Int_toNat(v___x_1540_);
lean_dec(v___x_1540_);
v___x_1542_ = l_Lean_instToExprInt_mkNat(v___x_1541_);
v___x_1543_ = l_Lean_mkApp3(v___x_1538_, v_type_1532_, v___x_1539_, v___x_1542_);
v___y_1519_ = v___y_1529_;
v___y_1520_ = v___x_1535_;
v___y_1521_ = v___y_1531_;
v___y_1522_ = v___y_1530_;
v___y_1523_ = v_cons_1534_;
v___y_1524_ = v_nil_1533_;
v___y_1525_ = v___x_1543_;
goto v___jp_1518_;
}
else
{
lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1544_ = l_Int_toNat(v_b_1511_);
v___x_1545_ = l_Lean_instToExprInt_mkNat(v___x_1544_);
v___y_1519_ = v___y_1529_;
v___y_1520_ = v___x_1535_;
v___y_1521_ = v___y_1531_;
v___y_1522_ = v___y_1530_;
v___y_1523_ = v_cons_1534_;
v___y_1524_ = v_nil_1533_;
v___y_1525_ = v___x_1545_;
goto v___jp_1518_;
}
}
v___jp_1546_:
{
lean_object* v___x_1549_; uint8_t v___x_1550_; 
v___x_1549_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1550_ = lean_int_dec_le(v___x_1549_, v_a_1509_);
if (v___x_1550_ == 0)
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; 
v___x_1551_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1552_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1553_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1554_ = lean_int_neg(v_a_1509_);
v___x_1555_ = l_Int_toNat(v___x_1554_);
lean_dec(v___x_1554_);
v___x_1556_ = l_Lean_instToExprInt_mkNat(v___x_1555_);
v___x_1557_ = l_Lean_mkApp3(v___x_1551_, v___x_1552_, v___x_1553_, v___x_1556_);
v___y_1529_ = v___y_1548_;
v___y_1530_ = v___y_1547_;
v___y_1531_ = v___x_1557_;
goto v___jp_1528_;
}
else
{
lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1558_ = l_Int_toNat(v_a_1509_);
v___x_1559_ = l_Lean_instToExprInt_mkNat(v___x_1558_);
v___y_1529_ = v___y_1548_;
v___y_1530_ = v___y_1547_;
v___y_1531_ = v___x_1559_;
goto v___jp_1528_;
}
}
v___jp_1560_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
lean_inc_ref(v___y_1561_);
v___x_1566_ = l_Lean_mkAppB(v___y_1561_, v___y_1562_, v___y_1565_);
v___x_1567_ = l_Lean_Expr_app___override(v___y_1564_, v___x_1566_);
v___y_1547_ = v___y_1563_;
v___y_1548_ = v___x_1567_;
goto v___jp_1546_;
}
v___jp_1568_:
{
lean_object* v_upperBound_1574_; lean_object* v___x_1575_; 
v_upperBound_1574_ = lean_ctor_get(v_t_1508_, 1);
lean_inc_ref(v___y_1572_);
v___x_1575_ = l_Lean_Expr_app___override(v___y_1572_, v___y_1573_);
if (!lean_is_scalar(v_upperBound_1574_))
{
lean_object* v_val_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; uint8_t v___x_1582_; 
v_val_1579_ = lean_ctor_get(v_upperBound_1574_, 0);
v___x_1580_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1581_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1582_ = lean_int_dec_le(v___x_1581_, v_val_1579_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1583_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1584_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24));
lean_inc_ref(v___y_1569_);
v___x_1585_ = l_Lean_Name_mkStr2(v___y_1569_, v___x_1584_);
v___x_1586_ = l_Lean_Expr_const___override(v___x_1585_, v___x_1516_);
v___x_1587_ = lean_int_neg(v_val_1579_);
v___x_1588_ = l_Int_toNat(v___x_1587_);
lean_dec(v___x_1587_);
v___x_1589_ = l_Lean_instToExprInt_mkNat(v___x_1588_);
lean_inc_ref(v___y_1570_);
v___x_1590_ = l_Lean_mkApp3(v___x_1583_, v___y_1570_, v___x_1586_, v___x_1589_);
v___y_1561_ = v___x_1580_;
v___y_1562_ = v___y_1570_;
v___y_1563_ = v___y_1571_;
v___y_1564_ = v___x_1575_;
v___y_1565_ = v___x_1590_;
goto v___jp_1560_;
}
else
{
lean_object* v___x_1591_; lean_object* v___x_1592_; 
v___x_1591_ = l_Int_toNat(v_val_1579_);
v___x_1592_ = l_Lean_instToExprInt_mkNat(v___x_1591_);
v___y_1561_ = v___x_1580_;
v___y_1562_ = v___y_1570_;
v___y_1563_ = v___y_1571_;
v___y_1564_ = v___x_1575_;
v___y_1565_ = v___x_1592_;
goto v___jp_1560_;
}
}
else
{
lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1576_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_1577_ = l_Lean_Expr_app___override(v___x_1576_, v___y_1570_);
v___x_1578_ = l_Lean_Expr_app___override(v___x_1575_, v___x_1577_);
v___y_1547_ = v___y_1571_;
v___y_1548_ = v___x_1578_;
goto v___jp_1546_;
}
}
v___jp_1593_:
{
lean_object* v___x_1600_; 
lean_inc_ref(v___y_1596_);
lean_inc_ref(v___y_1595_);
v___x_1600_ = l_Lean_mkAppB(v___y_1595_, v___y_1596_, v___y_1599_);
v___y_1569_ = v___y_1594_;
v___y_1570_ = v___y_1596_;
v___y_1571_ = v___y_1598_;
v___y_1572_ = v___y_1597_;
v___y_1573_ = v___x_1600_;
goto v___jp_1568_;
}
v___jp_1601_:
{
lean_object* v_lowerBound_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v_type_1606_; 
v_lowerBound_1603_ = lean_ctor_get(v_t_1508_, 0);
v___x_1604_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v___x_1605_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4));
v_type_1606_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1603_))
{
lean_object* v_val_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; uint8_t v___x_1611_; 
v_val_1608_ = lean_ctor_get(v_lowerBound_1603_, 0);
v___x_1609_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1610_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1611_ = lean_int_dec_le(v___x_1610_, v_val_1608_);
if (v___x_1611_ == 0)
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1612_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1613_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1614_ = lean_int_neg(v_val_1608_);
v___x_1615_ = l_Int_toNat(v___x_1614_);
lean_dec(v___x_1614_);
v___x_1616_ = l_Lean_instToExprInt_mkNat(v___x_1615_);
v___x_1617_ = l_Lean_mkApp3(v___x_1612_, v_type_1606_, v___x_1613_, v___x_1616_);
v___y_1594_ = v___x_1605_;
v___y_1595_ = v___x_1609_;
v___y_1596_ = v_type_1606_;
v___y_1597_ = v___x_1604_;
v___y_1598_ = v___y_1602_;
v___y_1599_ = v___x_1617_;
goto v___jp_1593_;
}
else
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = l_Int_toNat(v_val_1608_);
v___x_1619_ = l_Lean_instToExprInt_mkNat(v___x_1618_);
v___y_1594_ = v___x_1605_;
v___y_1595_ = v___x_1609_;
v___y_1596_ = v_type_1606_;
v___y_1597_ = v___x_1604_;
v___y_1598_ = v___y_1602_;
v___y_1599_ = v___x_1619_;
goto v___jp_1593_;
}
}
else
{
lean_object* v___x_1607_; 
v___x_1607_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1569_ = v___x_1605_;
v___y_1570_ = v_type_1606_;
v___y_1571_ = v___y_1602_;
v___y_1572_ = v___x_1604_;
v___y_1573_ = v___x_1607_;
goto v___jp_1568_;
}
}
v___jp_1624_:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
lean_inc_ref(v___y_1625_);
v___x_1628_ = l_Lean_mkAppB(v___y_1625_, v_type_1623_, v___y_1627_);
v___x_1629_ = l_Lean_Expr_app___override(v___y_1626_, v___x_1628_);
v___y_1602_ = v___x_1629_;
goto v___jp_1601_;
}
v___jp_1630_:
{
lean_object* v___x_1632_; 
v___x_1632_ = l_Lean_Expr_app___override(v___x_1622_, v___y_1631_);
if (!lean_is_scalar(v_upperBound_1621_))
{
lean_object* v_val_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; 
v_val_1635_ = lean_ctor_get(v_upperBound_1621_, 0);
v___x_1636_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1637_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1638_ = lean_int_dec_le(v___x_1637_, v_val_1635_);
if (v___x_1638_ == 0)
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; 
v___x_1639_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1640_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1641_ = lean_int_neg(v_val_1635_);
v___x_1642_ = l_Int_toNat(v___x_1641_);
lean_dec(v___x_1641_);
v___x_1643_ = l_Lean_instToExprInt_mkNat(v___x_1642_);
v___x_1644_ = l_Lean_mkApp3(v___x_1639_, v_type_1623_, v___x_1640_, v___x_1643_);
v___y_1625_ = v___x_1636_;
v___y_1626_ = v___x_1632_;
v___y_1627_ = v___x_1644_;
goto v___jp_1624_;
}
else
{
lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1645_ = l_Int_toNat(v_val_1635_);
v___x_1646_ = l_Lean_instToExprInt_mkNat(v___x_1645_);
v___y_1625_ = v___x_1636_;
v___y_1626_ = v___x_1632_;
v___y_1627_ = v___x_1646_;
goto v___jp_1624_;
}
}
else
{
lean_object* v___x_1633_; lean_object* v___x_1634_; 
v___x_1633_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1634_ = l_Lean_Expr_app___override(v___x_1632_, v___x_1633_);
v___y_1602_ = v___x_1634_;
goto v___jp_1601_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___boxed(lean_object* v_s_1663_, lean_object* v_t_1664_, lean_object* v_a_1665_, lean_object* v_x_1666_, lean_object* v_b_1667_, lean_object* v_y_1668_, lean_object* v_v_1669_, lean_object* v_px_1670_, lean_object* v_py_1671_){
_start:
{
lean_object* v_res_1672_; 
v_res_1672_ = l_Lean_Elab_Tactic_Omega_Justification_comboProof(v_s_1663_, v_t_1664_, v_a_1665_, v_x_1666_, v_b_1667_, v_y_1668_, v_v_1669_, v_px_1670_, v_py_1671_);
lean_dec(v_y_1668_);
lean_dec(v_b_1667_);
lean_dec(v_x_1666_);
lean_dec(v_a_1665_);
lean_dec_ref(v_t_1664_);
lean_dec_ref(v_s_1663_);
return v_res_1672_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3(void){
_start:
{
lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; 
v___x_1678_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_1679_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2));
v___x_1680_ = l_Lean_Expr_const___override(v___x_1679_, v___x_1678_);
return v___x_1680_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6(void){
_start:
{
lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; 
v___x_1684_ = lean_box(0);
v___x_1685_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__5));
v___x_1686_ = l_Lean_Expr_const___override(v___x_1685_, v___x_1684_);
return v___x_1686_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = lean_box(0);
v___x_1691_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__8));
v___x_1692_ = l_Lean_Expr_const___override(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13(void){
_start:
{
lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; 
v___x_1700_ = lean_box(0);
v___x_1701_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12));
v___x_1702_ = l_Lean_Expr_const___override(v___x_1701_, v___x_1700_);
return v___x_1702_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16(void){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1709_ = lean_box(0);
v___x_1710_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15));
v___x_1711_ = l_Lean_Expr_const___override(v___x_1710_, v___x_1709_);
return v___x_1711_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1717_ = lean_box(0);
v___x_1718_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18));
v___x_1719_ = l_Lean_Expr_const___override(v___x_1718_, v___x_1717_);
return v___x_1719_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22(void){
_start:
{
lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; 
v___x_1725_ = lean_box(0);
v___x_1726_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21));
v___x_1727_ = l_Lean_Expr_const___override(v___x_1726_, v___x_1725_);
return v___x_1727_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof(lean_object* v_m_1728_, lean_object* v_r_1729_, lean_object* v_i_1730_, lean_object* v_x_1731_, lean_object* v_v_1732_, lean_object* v_w_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v_m_1739_; lean_object* v___y_1741_; lean_object* v___x_1769_; uint8_t v___x_1770_; 
v_m_1739_ = l_Lean_mkNatLit(v_m_1728_);
v___x_1769_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1770_ = lean_int_dec_le(v___x_1769_, v_r_1729_);
if (v___x_1770_ == 0)
{
lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1771_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1772_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1773_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1774_ = lean_int_neg(v_r_1729_);
v___x_1775_ = l_Int_toNat(v___x_1774_);
lean_dec(v___x_1774_);
v___x_1776_ = l_Lean_instToExprInt_mkNat(v___x_1775_);
v___x_1777_ = l_Lean_mkApp3(v___x_1771_, v___x_1772_, v___x_1773_, v___x_1776_);
v___y_1741_ = v___x_1777_;
goto v___jp_1740_;
}
else
{
lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1778_ = l_Int_toNat(v_r_1729_);
v___x_1779_ = l_Lean_instToExprInt_mkNat(v___x_1778_);
v___y_1741_ = v___x_1779_;
goto v___jp_1740_;
}
v___jp_1740_:
{
lean_object* v_i_1742_; lean_object* v_nil_1743_; lean_object* v_cons_1744_; lean_object* v_x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v_i_1742_ = l_Lean_mkNatLit(v_i_1730_);
v_nil_1743_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1744_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v_x_1745_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1743_, v_cons_1744_, v_x_1731_);
v___x_1746_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3);
v___x_1747_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6);
v___x_1748_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9);
v___x_1749_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13);
lean_inc_ref(v_x_1745_);
v___x_1750_ = l_Lean_Expr_app___override(v___x_1749_, v_x_1745_);
lean_inc_ref(v_i_1742_);
v___x_1751_ = l_Lean_mkApp4(v___x_1746_, v___x_1747_, v___x_1748_, v___x_1750_, v_i_1742_);
v___x_1752_ = l_Lean_Meta_mkDecideProof(v___x_1751_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_);
if (lean_ptr_tag(v___x_1752_) == 0)
{
lean_object* v_a_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_a_1753_ = lean_ctor_get(v___x_1752_, 0);
lean_inc(v_a_1753_);
lean_dec_ref_known(v___x_1752_, 1);
v___x_1754_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16);
lean_inc_ref(v_i_1742_);
lean_inc_ref_n(v_v_1732_, 2);
v___x_1755_ = l_Lean_mkAppB(v___x_1754_, v_v_1732_, v_i_1742_);
v___x_1756_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19);
lean_inc_ref(v_x_1745_);
lean_inc_ref(v_m_1739_);
v___x_1757_ = l_Lean_mkApp3(v___x_1756_, v_m_1739_, v_x_1745_, v_v_1732_);
v___x_1758_ = l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(v___x_1755_, v___x_1757_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_);
if (lean_ptr_tag(v___x_1758_) == 0)
{
lean_object* v_a_1759_; lean_object* v___x_1761_; uint8_t v_isShared_1762_; uint8_t v_isSharedCheck_1768_; 
v_a_1759_ = lean_ctor_get(v___x_1758_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1758_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1761_ = v___x_1758_;
v_isShared_1762_ = v_isSharedCheck_1768_;
goto v_resetjp_1760_;
}
else
{
lean_inc(v_a_1759_);
lean_dec(v___x_1758_);
v___x_1761_ = lean_box(0);
v_isShared_1762_ = v_isSharedCheck_1768_;
goto v_resetjp_1760_;
}
v_resetjp_1760_:
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1766_; 
v___x_1763_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22);
v___x_1764_ = l_Lean_mkApp8(v___x_1763_, v_m_1739_, v___y_1741_, v_i_1742_, v_x_1745_, v_v_1732_, v_a_1753_, v_a_1759_, v_w_1733_);
if (v_isShared_1762_ == 0)
{
lean_ctor_set(v___x_1761_, 0, v___x_1764_);
v___x_1766_ = v___x_1761_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v___x_1764_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
else
{
lean_dec(v_a_1753_);
lean_dec_ref(v_x_1745_);
lean_dec_ref(v_i_1742_);
lean_dec_ref(v___y_1741_);
lean_dec_ref(v_m_1739_);
lean_dec_ref(v_w_1733_);
lean_dec_ref(v_v_1732_);
return v___x_1758_;
}
}
else
{
lean_dec_ref(v_x_1745_);
lean_dec_ref(v_i_1742_);
lean_dec_ref(v___y_1741_);
lean_dec_ref(v_m_1739_);
lean_dec_ref(v_w_1733_);
lean_dec_ref(v_v_1732_);
return v___x_1752_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___boxed(lean_object* v_m_1780_, lean_object* v_r_1781_, lean_object* v_i_1782_, lean_object* v_x_1783_, lean_object* v_v_1784_, lean_object* v_w_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
lean_object* v_res_1791_; 
v_res_1791_ = l_Lean_Elab_Tactic_Omega_Justification_bmodProof(v_m_1780_, v_r_1781_, v_i_1782_, v_x_1783_, v_v_1784_, v_w_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
lean_dec(v_a_1789_);
lean_dec_ref(v_a_1788_);
lean_dec(v_a_1787_);
lean_dec_ref(v_a_1786_);
lean_dec(v_x_1783_);
lean_dec(v_r_1781_);
return v_res_1791_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0(void){
_start:
{
lean_object* v___x_1792_; 
v___x_1792_ = l_instMonadEIO___redArg();
return v___x_1792_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1(void){
_start:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1793_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0, &l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0);
v___x_1794_ = l_StateRefT_x27_instMonad___redArg(v___x_1793_);
return v___x_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(lean_object* v_c_1799_, lean_object* v_v_1800_, lean_object* v_assumptions_1801_, lean_object* v_x_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, uint8_t v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v___x_1813_; lean_object* v_toApplicative_1814_; lean_object* v_toFunctor_1815_; lean_object* v_toSeq_1816_; lean_object* v_toSeqLeft_1817_; lean_object* v_toSeqRight_1818_; lean_object* v___f_1819_; lean_object* v___f_1820_; lean_object* v___f_1821_; lean_object* v___f_1822_; lean_object* v___x_1823_; lean_object* v___f_1824_; lean_object* v___f_1825_; lean_object* v___f_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v_toApplicative_1830_; lean_object* v___x_1832_; uint8_t v_isShared_1833_; uint8_t v_isSharedCheck_1925_; 
v___x_1813_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1);
v_toApplicative_1814_ = lean_ctor_get(v___x_1813_, 0);
v_toFunctor_1815_ = lean_ctor_get(v_toApplicative_1814_, 0);
v_toSeq_1816_ = lean_ctor_get(v_toApplicative_1814_, 2);
v_toSeqLeft_1817_ = lean_ctor_get(v_toApplicative_1814_, 3);
v_toSeqRight_1818_ = lean_ctor_get(v_toApplicative_1814_, 4);
v___f_1819_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__2));
v___f_1820_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1815_, 2);
v___f_1821_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1821_, 0, v_toFunctor_1815_);
v___f_1822_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1822_, 0, v_toFunctor_1815_);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___f_1821_);
lean_ctor_set(v___x_1823_, 1, v___f_1822_);
lean_inc(v_toSeqRight_1818_);
v___f_1824_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1824_, 0, v_toSeqRight_1818_);
lean_inc(v_toSeqLeft_1817_);
v___f_1825_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1825_, 0, v_toSeqLeft_1817_);
lean_inc(v_toSeq_1816_);
v___f_1826_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1826_, 0, v_toSeq_1816_);
v___x_1827_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1827_, 0, v___x_1823_);
lean_ctor_set(v___x_1827_, 1, v___f_1819_);
lean_ctor_set(v___x_1827_, 2, v___f_1826_);
lean_ctor_set(v___x_1827_, 3, v___f_1825_);
lean_ctor_set(v___x_1827_, 4, v___f_1824_);
v___x_1828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1827_);
lean_ctor_set(v___x_1828_, 1, v___f_1820_);
v___x_1829_ = l_StateRefT_x27_instMonad___redArg(v___x_1828_);
v_toApplicative_1830_ = lean_ctor_get(v___x_1829_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v___x_1829_);
if (v_isSharedCheck_1925_ == 0)
{
lean_object* v_unused_1926_; 
v_unused_1926_ = lean_ctor_get(v___x_1829_, 1);
lean_dec(v_unused_1926_);
v___x_1832_ = v___x_1829_;
v_isShared_1833_ = v_isSharedCheck_1925_;
goto v_resetjp_1831_;
}
else
{
lean_inc(v_toApplicative_1830_);
lean_dec(v___x_1829_);
v___x_1832_ = lean_box(0);
v_isShared_1833_ = v_isSharedCheck_1925_;
goto v_resetjp_1831_;
}
v_resetjp_1831_:
{
lean_object* v_toFunctor_1834_; lean_object* v_toSeq_1835_; lean_object* v_toSeqLeft_1836_; lean_object* v_toSeqRight_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1923_; 
v_toFunctor_1834_ = lean_ctor_get(v_toApplicative_1830_, 0);
v_toSeq_1835_ = lean_ctor_get(v_toApplicative_1830_, 2);
v_toSeqLeft_1836_ = lean_ctor_get(v_toApplicative_1830_, 3);
v_toSeqRight_1837_ = lean_ctor_get(v_toApplicative_1830_, 4);
v_isSharedCheck_1923_ = !lean_is_exclusive(v_toApplicative_1830_);
if (v_isSharedCheck_1923_ == 0)
{
lean_object* v_unused_1924_; 
v_unused_1924_ = lean_ctor_get(v_toApplicative_1830_, 1);
lean_dec(v_unused_1924_);
v___x_1839_ = v_toApplicative_1830_;
v_isShared_1840_ = v_isSharedCheck_1923_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_toSeqRight_1837_);
lean_inc(v_toSeqLeft_1836_);
lean_inc(v_toSeq_1835_);
lean_inc(v_toFunctor_1834_);
lean_dec(v_toApplicative_1830_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1923_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___f_1841_; lean_object* v___f_1842_; lean_object* v___f_1843_; lean_object* v___f_1844_; lean_object* v___x_1845_; lean_object* v___f_1846_; lean_object* v___f_1847_; lean_object* v___f_1848_; lean_object* v___x_1850_; 
v___f_1841_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__4));
v___f_1842_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__5));
lean_inc_ref(v_toFunctor_1834_);
v___f_1843_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1843_, 0, v_toFunctor_1834_);
v___f_1844_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1844_, 0, v_toFunctor_1834_);
v___x_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___f_1843_);
lean_ctor_set(v___x_1845_, 1, v___f_1844_);
v___f_1846_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1846_, 0, v_toSeqRight_1837_);
v___f_1847_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1847_, 0, v_toSeqLeft_1836_);
v___f_1848_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1848_, 0, v_toSeq_1835_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 4, v___f_1846_);
lean_ctor_set(v___x_1839_, 3, v___f_1847_);
lean_ctor_set(v___x_1839_, 2, v___f_1848_);
lean_ctor_set(v___x_1839_, 1, v___f_1841_);
lean_ctor_set(v___x_1839_, 0, v___x_1845_);
v___x_1850_ = v___x_1839_;
goto v_reusejp_1849_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v___x_1845_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v___f_1841_);
lean_ctor_set(v_reuseFailAlloc_1922_, 2, v___f_1848_);
lean_ctor_set(v_reuseFailAlloc_1922_, 3, v___f_1847_);
lean_ctor_set(v_reuseFailAlloc_1922_, 4, v___f_1846_);
v___x_1850_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1849_;
}
v_reusejp_1849_:
{
lean_object* v___x_1852_; 
if (v_isShared_1833_ == 0)
{
lean_ctor_set(v___x_1832_, 1, v___f_1842_);
lean_ctor_set(v___x_1832_, 0, v___x_1850_);
v___x_1852_ = v___x_1832_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v___x_1850_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v___f_1842_);
v___x_1852_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1853_ = l_StateRefT_x27_instMonad___redArg(v___x_1852_);
v___x_1854_ = l_ReaderT_instMonad___redArg(v___x_1853_);
v___x_1855_ = l_ReaderT_instMonad___redArg(v___x_1854_);
v___x_1856_ = l_StateRefT_x27_instMonad___redArg(v___x_1855_);
v___x_1857_ = l_StateRefT_x27_instMonad___redArg(v___x_1856_);
switch(lean_ptr_tag(v_x_1802_))
{
case 0:
{
lean_object* v_i_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_2679__overap_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
lean_dec_ref(v_v_1800_);
v_i_1858_ = lean_ctor_get(v_x_1802_, 2);
lean_inc(v_i_1858_);
lean_dec_ref_known(v_x_1802_, 3);
v___x_1859_ = l_Lean_instInhabitedExpr;
v___x_1860_ = l_instInhabitedOfMonad___redArg(v___x_1857_, v___x_1859_);
v___x_2679__overap_1861_ = lean_array_get(v___x_1860_, v_assumptions_1801_, v_i_1858_);
lean_dec(v_i_1858_);
lean_dec(v___x_1860_);
v___x_1862_ = lean_box(v_a_1806_);
lean_inc(v_a_1811_);
lean_inc_ref(v_a_1810_);
lean_inc(v_a_1809_);
lean_inc_ref(v_a_1808_);
lean_inc(v_a_1807_);
lean_inc_ref(v_a_1805_);
lean_inc(v_a_1804_);
lean_inc(v_a_1803_);
v___x_1863_ = lean_apply_10(v___x_2679__overap_1861_, v_a_1803_, v_a_1804_, v_a_1805_, v___x_1862_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, lean_box(0));
return v___x_1863_;
}
case 1:
{
lean_object* v_s_1864_; lean_object* v_c_1865_; lean_object* v_j_1866_; lean_object* v___x_1867_; 
lean_dec_ref(v___x_1857_);
v_s_1864_ = lean_ctor_get(v_x_1802_, 0);
lean_inc_ref(v_s_1864_);
v_c_1865_ = lean_ctor_get(v_x_1802_, 1);
lean_inc(v_c_1865_);
v_j_1866_ = lean_ctor_get(v_x_1802_, 2);
lean_inc_ref(v_j_1866_);
lean_dec_ref_known(v_x_1802_, 3);
lean_inc_ref(v_v_1800_);
v___x_1867_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1865_, v_v_1800_, v_assumptions_1801_, v_j_1866_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1867_) == 0)
{
lean_object* v_a_1868_; lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1876_; 
v_a_1868_ = lean_ctor_get(v___x_1867_, 0);
v_isSharedCheck_1876_ = !lean_is_exclusive(v___x_1867_);
if (v_isSharedCheck_1876_ == 0)
{
v___x_1870_ = v___x_1867_;
v_isShared_1871_ = v_isSharedCheck_1876_;
goto v_resetjp_1869_;
}
else
{
lean_inc(v_a_1868_);
lean_dec(v___x_1867_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1876_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
lean_object* v___x_1872_; lean_object* v___x_1874_; 
v___x_1872_ = l_Lean_Elab_Tactic_Omega_Justification_tidyProof(v_s_1864_, v_c_1865_, v_v_1800_, v_a_1868_);
lean_dec(v_c_1865_);
lean_dec_ref(v_s_1864_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 0, v___x_1872_);
v___x_1874_ = v___x_1870_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
return v___x_1874_;
}
}
}
else
{
lean_dec(v_c_1865_);
lean_dec_ref(v_s_1864_);
lean_dec_ref(v_v_1800_);
return v___x_1867_;
}
}
case 2:
{
lean_object* v_s_1877_; lean_object* v_t_1878_; lean_object* v_j_1879_; lean_object* v_k_1880_; lean_object* v___x_1881_; 
lean_dec_ref(v___x_1857_);
v_s_1877_ = lean_ctor_get(v_x_1802_, 0);
lean_inc_ref(v_s_1877_);
v_t_1878_ = lean_ctor_get(v_x_1802_, 1);
lean_inc_ref(v_t_1878_);
v_j_1879_ = lean_ctor_get(v_x_1802_, 3);
lean_inc_ref(v_j_1879_);
v_k_1880_ = lean_ctor_get(v_x_1802_, 4);
lean_inc_ref(v_k_1880_);
lean_dec_ref_known(v_x_1802_, 5);
lean_inc_ref(v_v_1800_);
v___x_1881_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1799_, v_v_1800_, v_assumptions_1801_, v_j_1879_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v_a_1882_; lean_object* v___x_1883_; 
v_a_1882_ = lean_ctor_get(v___x_1881_, 0);
lean_inc(v_a_1882_);
lean_dec_ref_known(v___x_1881_, 1);
lean_inc_ref(v_v_1800_);
v___x_1883_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1799_, v_v_1800_, v_assumptions_1801_, v_k_1880_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1883_) == 0)
{
lean_object* v_a_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1892_; 
v_a_1884_ = lean_ctor_get(v___x_1883_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1883_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1886_ = v___x_1883_;
v_isShared_1887_ = v_isSharedCheck_1892_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_a_1884_);
lean_dec(v___x_1883_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1892_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1888_; lean_object* v___x_1890_; 
v___x_1888_ = l_Lean_Elab_Tactic_Omega_Justification_combineProof(v_s_1877_, v_t_1878_, v_c_1799_, v_v_1800_, v_a_1882_, v_a_1884_);
lean_dec_ref(v_t_1878_);
lean_dec_ref(v_s_1877_);
if (v_isShared_1887_ == 0)
{
lean_ctor_set(v___x_1886_, 0, v___x_1888_);
v___x_1890_ = v___x_1886_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1888_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
else
{
lean_dec(v_a_1882_);
lean_dec_ref(v_t_1878_);
lean_dec_ref(v_s_1877_);
lean_dec_ref(v_v_1800_);
return v___x_1883_;
}
}
else
{
lean_dec_ref(v_k_1880_);
lean_dec_ref(v_t_1878_);
lean_dec_ref(v_s_1877_);
lean_dec_ref(v_v_1800_);
return v___x_1881_;
}
}
case 3:
{
lean_object* v_s_1893_; lean_object* v_t_1894_; lean_object* v_x_1895_; lean_object* v_y_1896_; lean_object* v_a_1897_; lean_object* v_j_1898_; lean_object* v_b_1899_; lean_object* v_k_1900_; lean_object* v___x_1901_; 
lean_dec_ref(v___x_1857_);
v_s_1893_ = lean_ctor_get(v_x_1802_, 0);
lean_inc_ref(v_s_1893_);
v_t_1894_ = lean_ctor_get(v_x_1802_, 1);
lean_inc_ref(v_t_1894_);
v_x_1895_ = lean_ctor_get(v_x_1802_, 2);
lean_inc(v_x_1895_);
v_y_1896_ = lean_ctor_get(v_x_1802_, 3);
lean_inc(v_y_1896_);
v_a_1897_ = lean_ctor_get(v_x_1802_, 4);
lean_inc(v_a_1897_);
v_j_1898_ = lean_ctor_get(v_x_1802_, 5);
lean_inc_ref(v_j_1898_);
v_b_1899_ = lean_ctor_get(v_x_1802_, 6);
lean_inc(v_b_1899_);
v_k_1900_ = lean_ctor_get(v_x_1802_, 7);
lean_inc_ref(v_k_1900_);
lean_dec_ref_known(v_x_1802_, 8);
lean_inc_ref(v_v_1800_);
v___x_1901_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_1895_, v_v_1800_, v_assumptions_1801_, v_j_1898_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1901_) == 0)
{
lean_object* v_a_1902_; lean_object* v___x_1903_; 
v_a_1902_ = lean_ctor_get(v___x_1901_, 0);
lean_inc(v_a_1902_);
lean_dec_ref_known(v___x_1901_, 1);
lean_inc_ref(v_v_1800_);
v___x_1903_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_y_1896_, v_v_1800_, v_assumptions_1801_, v_k_1900_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1903_) == 0)
{
lean_object* v_a_1904_; lean_object* v___x_1906_; uint8_t v_isShared_1907_; uint8_t v_isSharedCheck_1912_; 
v_a_1904_ = lean_ctor_get(v___x_1903_, 0);
v_isSharedCheck_1912_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1912_ == 0)
{
v___x_1906_ = v___x_1903_;
v_isShared_1907_ = v_isSharedCheck_1912_;
goto v_resetjp_1905_;
}
else
{
lean_inc(v_a_1904_);
lean_dec(v___x_1903_);
v___x_1906_ = lean_box(0);
v_isShared_1907_ = v_isSharedCheck_1912_;
goto v_resetjp_1905_;
}
v_resetjp_1905_:
{
lean_object* v___x_1908_; lean_object* v___x_1910_; 
v___x_1908_ = l_Lean_Elab_Tactic_Omega_Justification_comboProof(v_s_1893_, v_t_1894_, v_a_1897_, v_x_1895_, v_b_1899_, v_y_1896_, v_v_1800_, v_a_1902_, v_a_1904_);
lean_dec(v_y_1896_);
lean_dec(v_b_1899_);
lean_dec(v_x_1895_);
lean_dec(v_a_1897_);
lean_dec_ref(v_t_1894_);
lean_dec_ref(v_s_1893_);
if (v_isShared_1907_ == 0)
{
lean_ctor_set(v___x_1906_, 0, v___x_1908_);
v___x_1910_ = v___x_1906_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1911_; 
v_reuseFailAlloc_1911_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1911_, 0, v___x_1908_);
v___x_1910_ = v_reuseFailAlloc_1911_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
return v___x_1910_;
}
}
}
else
{
lean_dec(v_a_1902_);
lean_dec(v_b_1899_);
lean_dec(v_a_1897_);
lean_dec(v_y_1896_);
lean_dec(v_x_1895_);
lean_dec_ref(v_t_1894_);
lean_dec_ref(v_s_1893_);
lean_dec_ref(v_v_1800_);
return v___x_1903_;
}
}
else
{
lean_dec_ref(v_k_1900_);
lean_dec(v_b_1899_);
lean_dec(v_a_1897_);
lean_dec(v_y_1896_);
lean_dec(v_x_1895_);
lean_dec_ref(v_t_1894_);
lean_dec_ref(v_s_1893_);
lean_dec_ref(v_v_1800_);
return v___x_1901_;
}
}
case 4:
{
lean_object* v_m_1913_; lean_object* v_r_1914_; lean_object* v_i_1915_; lean_object* v_x_1916_; lean_object* v_j_1917_; lean_object* v___x_1918_; 
lean_dec_ref(v___x_1857_);
v_m_1913_ = lean_ctor_get(v_x_1802_, 0);
lean_inc(v_m_1913_);
v_r_1914_ = lean_ctor_get(v_x_1802_, 1);
lean_inc(v_r_1914_);
v_i_1915_ = lean_ctor_get(v_x_1802_, 2);
lean_inc(v_i_1915_);
v_x_1916_ = lean_ctor_get(v_x_1802_, 3);
lean_inc(v_x_1916_);
v_j_1917_ = lean_ctor_get(v_x_1802_, 4);
lean_inc_ref(v_j_1917_);
lean_dec_ref_known(v_x_1802_, 5);
lean_inc_ref(v_v_1800_);
v___x_1918_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_1916_, v_v_1800_, v_assumptions_1801_, v_j_1917_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1918_) == 0)
{
lean_object* v_a_1919_; lean_object* v___x_1920_; 
v_a_1919_ = lean_ctor_get(v___x_1918_, 0);
lean_inc(v_a_1919_);
lean_dec_ref_known(v___x_1918_, 1);
v___x_1920_ = l_Lean_Elab_Tactic_Omega_Justification_bmodProof(v_m_1913_, v_r_1914_, v_i_1915_, v_x_1916_, v_v_1800_, v_a_1919_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
lean_dec(v_x_1916_);
lean_dec(v_r_1914_);
return v___x_1920_;
}
else
{
lean_dec(v_x_1916_);
lean_dec(v_i_1915_);
lean_dec(v_r_1914_);
lean_dec(v_m_1913_);
lean_dec_ref(v_v_1800_);
return v___x_1918_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___boxed(lean_object* v_c_1927_, lean_object* v_v_1928_, lean_object* v_assumptions_1929_, lean_object* v_x_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
uint8_t v_a_boxed_1941_; lean_object* v_res_1942_; 
v_a_boxed_1941_ = lean_unbox(v_a_1934_);
v_res_1942_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1927_, v_v_1928_, v_assumptions_1929_, v_x_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_boxed_1941_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
lean_dec(v_a_1939_);
lean_dec_ref(v_a_1938_);
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec(v_a_1935_);
lean_dec_ref(v_a_1933_);
lean_dec(v_a_1932_);
lean_dec(v_a_1931_);
lean_dec_ref(v_assumptions_1929_);
lean_dec(v_c_1927_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof(lean_object* v_s_1943_, lean_object* v_c_1944_, lean_object* v_v_1945_, lean_object* v_assumptions_1946_, lean_object* v_x_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, uint8_t v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1944_, v_v_1945_, v_assumptions_1946_, v_x_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___boxed(lean_object* v_s_1959_, lean_object* v_c_1960_, lean_object* v_v_1961_, lean_object* v_assumptions_1962_, lean_object* v_x_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
uint8_t v_a_boxed_1974_; lean_object* v_res_1975_; 
v_a_boxed_1974_ = lean_unbox(v_a_1967_);
v_res_1975_ = l_Lean_Elab_Tactic_Omega_Justification_proof(v_s_1959_, v_c_1960_, v_v_1961_, v_assumptions_1962_, v_x_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_boxed_1974_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_);
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec(v_a_1964_);
lean_dec_ref(v_assumptions_1962_);
lean_dec(v_c_1960_);
lean_dec_ref(v_s_1959_);
return v_res_1975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0(lean_object* v_f_1976_){
_start:
{
lean_object* v_coeffs_1977_; lean_object* v_constraint_1978_; lean_object* v_justification_1979_; lean_object* v___x_1980_; 
v_coeffs_1977_ = lean_ctor_get(v_f_1976_, 0);
lean_inc(v_coeffs_1977_);
v_constraint_1978_ = lean_ctor_get(v_f_1976_, 1);
lean_inc_ref(v_constraint_1978_);
v_justification_1979_ = lean_ctor_get(v_f_1976_, 2);
lean_inc_ref(v_justification_1979_);
lean_dec_ref(v_f_1976_);
v___x_1980_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_constraint_1978_, v_coeffs_1977_, v_justification_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_tidy(lean_object* v_f_1983_){
_start:
{
lean_object* v_coeffs_1984_; lean_object* v_constraint_1985_; lean_object* v_justification_1986_; lean_object* v___x_1987_; 
v_coeffs_1984_ = lean_ctor_get(v_f_1983_, 0);
v_constraint_1985_ = lean_ctor_get(v_f_1983_, 1);
v_justification_1986_ = lean_ctor_get(v_f_1983_, 2);
lean_inc_ref(v_justification_1986_);
lean_inc(v_coeffs_1984_);
lean_inc_ref(v_constraint_1985_);
v___x_1987_ = l_Lean_Elab_Tactic_Omega_Justification_tidy_x3f(v_constraint_1985_, v_coeffs_1984_, v_justification_1986_);
if (!lean_is_scalar(v___x_1987_))
{
lean_object* v___x_1989_; uint8_t v_isShared_1990_; uint8_t v_isSharedCheck_1999_; 
v_isSharedCheck_1999_ = !lean_is_exclusive(v_f_1983_);
if (v_isSharedCheck_1999_ == 0)
{
lean_object* v_unused_2000_; lean_object* v_unused_2001_; lean_object* v_unused_2002_; 
v_unused_2000_ = lean_ctor_get(v_f_1983_, 2);
lean_dec(v_unused_2000_);
v_unused_2001_ = lean_ctor_get(v_f_1983_, 1);
lean_dec(v_unused_2001_);
v_unused_2002_ = lean_ctor_get(v_f_1983_, 0);
lean_dec(v_unused_2002_);
v___x_1989_ = v_f_1983_;
v_isShared_1990_ = v_isSharedCheck_1999_;
goto v_resetjp_1988_;
}
else
{
lean_dec(v_f_1983_);
v___x_1989_ = lean_box(0);
v_isShared_1990_ = v_isSharedCheck_1999_;
goto v_resetjp_1988_;
}
v_resetjp_1988_:
{
lean_object* v_val_1991_; lean_object* v_snd_1992_; lean_object* v_fst_1993_; lean_object* v_fst_1994_; lean_object* v_snd_1995_; lean_object* v___x_1997_; 
v_val_1991_ = lean_ctor_get(v___x_1987_, 0);
lean_inc(v_val_1991_);
lean_dec_ref_known(v___x_1987_, 1);
v_snd_1992_ = lean_ctor_get(v_val_1991_, 1);
lean_inc(v_snd_1992_);
v_fst_1993_ = lean_ctor_get(v_val_1991_, 0);
lean_inc(v_fst_1993_);
lean_dec(v_val_1991_);
v_fst_1994_ = lean_ctor_get(v_snd_1992_, 0);
lean_inc(v_fst_1994_);
v_snd_1995_ = lean_ctor_get(v_snd_1992_, 1);
lean_inc(v_snd_1995_);
lean_dec(v_snd_1992_);
if (v_isShared_1990_ == 0)
{
lean_ctor_set(v___x_1989_, 2, v_snd_1995_);
lean_ctor_set(v___x_1989_, 1, v_fst_1993_);
lean_ctor_set(v___x_1989_, 0, v_fst_1994_);
v___x_1997_ = v___x_1989_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v_fst_1994_);
lean_ctor_set(v_reuseFailAlloc_1998_, 1, v_fst_1993_);
lean_ctor_set(v_reuseFailAlloc_1998_, 2, v_snd_1995_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
else
{
return v_f_1983_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_combo(lean_object* v_a_2003_, lean_object* v_f_2004_, lean_object* v_b_2005_, lean_object* v_g_2006_){
_start:
{
lean_object* v_coeffs_2007_; lean_object* v_constraint_2008_; lean_object* v_justification_2009_; lean_object* v_coeffs_2010_; lean_object* v_constraint_2011_; lean_object* v_justification_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2022_; 
v_coeffs_2007_ = lean_ctor_get(v_f_2004_, 0);
lean_inc(v_coeffs_2007_);
v_constraint_2008_ = lean_ctor_get(v_f_2004_, 1);
lean_inc_ref(v_constraint_2008_);
v_justification_2009_ = lean_ctor_get(v_f_2004_, 2);
lean_inc_ref(v_justification_2009_);
lean_dec_ref(v_f_2004_);
v_coeffs_2010_ = lean_ctor_get(v_g_2006_, 0);
v_constraint_2011_ = lean_ctor_get(v_g_2006_, 1);
v_justification_2012_ = lean_ctor_get(v_g_2006_, 2);
v_isSharedCheck_2022_ = !lean_is_exclusive(v_g_2006_);
if (v_isSharedCheck_2022_ == 0)
{
v___x_2014_ = v_g_2006_;
v_isShared_2015_ = v_isSharedCheck_2022_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_justification_2012_);
lean_inc(v_constraint_2011_);
lean_inc(v_coeffs_2010_);
lean_dec(v_g_2006_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2022_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2020_; 
lean_inc(v_coeffs_2010_);
lean_inc(v_coeffs_2007_);
v___x_2016_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_2003_, v_b_2005_, v_coeffs_2007_, v_coeffs_2010_);
lean_inc_ref(v_constraint_2011_);
lean_inc(v_b_2005_);
lean_inc_ref(v_constraint_2008_);
lean_inc(v_a_2003_);
v___x_2017_ = l_Lean_Omega_Constraint_combo(v_a_2003_, v_constraint_2008_, v_b_2005_, v_constraint_2011_);
v___x_2018_ = lean_alloc_ctor(3, 8, 0);
lean_ctor_set(v___x_2018_, 0, v_constraint_2008_);
lean_ctor_set(v___x_2018_, 1, v_constraint_2011_);
lean_ctor_set(v___x_2018_, 2, v_coeffs_2007_);
lean_ctor_set(v___x_2018_, 3, v_coeffs_2010_);
lean_ctor_set(v___x_2018_, 4, v_a_2003_);
lean_ctor_set(v___x_2018_, 5, v_justification_2009_);
lean_ctor_set(v___x_2018_, 6, v_b_2005_);
lean_ctor_set(v___x_2018_, 7, v_justification_2012_);
if (v_isShared_2015_ == 0)
{
lean_ctor_set(v___x_2014_, 2, v___x_2018_);
lean_ctor_set(v___x_2014_, 1, v___x_2017_);
lean_ctor_set(v___x_2014_, 0, v___x_2016_);
v___x_2020_ = v___x_2014_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2021_; 
v_reuseFailAlloc_2021_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2021_, 0, v___x_2016_);
lean_ctor_set(v_reuseFailAlloc_2021_, 1, v___x_2017_);
lean_ctor_set(v_reuseFailAlloc_2021_, 2, v___x_2018_);
v___x_2020_ = v_reuseFailAlloc_2021_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
return v___x_2020_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11(void){
_start:
{
lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2048_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__10));
v___x_2049_ = l_Lean_mkAtom(v___x_2048_);
return v___x_2049_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12(void){
_start:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2050_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11);
v___x_2051_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2052_ = lean_array_push(v___x_2051_, v___x_2050_);
return v___x_2052_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13(void){
_start:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2053_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12);
v___x_2054_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9));
v___x_2055_ = lean_box(2);
v___x_2056_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2055_);
lean_ctor_set(v___x_2056_, 1, v___x_2054_);
lean_ctor_set(v___x_2056_, 2, v___x_2053_);
return v___x_2056_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; 
v___x_2057_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13);
v___x_2058_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2059_ = lean_array_push(v___x_2058_, v___x_2057_);
return v___x_2059_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15(void){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2060_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14);
v___x_2061_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__7));
v___x_2062_ = lean_box(2);
v___x_2063_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
lean_ctor_set(v___x_2063_, 1, v___x_2061_);
lean_ctor_set(v___x_2063_, 2, v___x_2060_);
return v___x_2063_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16(void){
_start:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2064_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15);
v___x_2065_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2066_ = lean_array_push(v___x_2065_, v___x_2064_);
return v___x_2066_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2067_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16);
v___x_2068_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5));
v___x_2069_ = lean_box(2);
v___x_2070_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
lean_ctor_set(v___x_2070_, 1, v___x_2068_);
lean_ctor_set(v___x_2070_, 2, v___x_2067_);
return v___x_2070_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18(void){
_start:
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v___x_2071_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17);
v___x_2072_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2073_ = lean_array_push(v___x_2072_, v___x_2071_);
return v___x_2073_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19(void){
_start:
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2074_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18);
v___x_2075_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2));
v___x_2076_ = lean_box(2);
v___x_2077_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2077_, 0, v___x_2076_);
lean_ctor_set(v___x_2077_, 1, v___x_2075_);
lean_ctor_set(v___x_2077_, 2, v___x_2074_);
return v___x_2077_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam(void){
_start:
{
lean_object* v___x_2078_; 
v___x_2078_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19);
return v___x_2078_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_isEmpty(lean_object* v_p_2079_){
_start:
{
lean_object* v_constraints_2080_; lean_object* v_size_2081_; lean_object* v___x_2082_; uint8_t v___x_2083_; 
v_constraints_2080_ = lean_ctor_get(v_p_2079_, 2);
v_size_2081_ = lean_ctor_get(v_constraints_2080_, 0);
v___x_2082_ = lean_unsigned_to_nat(0u);
v___x_2083_ = lean_nat_dec_eq(v_size_2081_, v___x_2082_);
return v___x_2083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_isEmpty___boxed(lean_object* v_p_2084_){
_start:
{
uint8_t v_res_2085_; lean_object* v_r_2086_; 
v_res_2085_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_2084_);
lean_dec_ref(v_p_2084_);
v_r_2086_ = lean_box(v_res_2085_);
return v_r_2086_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__0(lean_object* v_a_2087_, lean_object* v_b_2088_, lean_object* v_d_2089_){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2090_, 0, v_a_2087_);
lean_ctor_set(v___x_2090_, 1, v_b_2088_);
v___x_2091_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2090_);
lean_ctor_set(v___x_2091_, 1, v_d_2089_);
return v___x_2091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__1(lean_object* v___x_2092_, lean_object* v_x_2093_){
_start:
{
lean_object* v_snd_2094_; lean_object* v_constraint_2095_; lean_object* v_fst_2096_; lean_object* v_lowerBound_2097_; lean_object* v_upperBound_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___y_2103_; lean_object* v___y_2104_; 
v_snd_2094_ = lean_ctor_get(v_x_2093_, 1);
v_constraint_2095_ = lean_ctor_get(v_snd_2094_, 1);
lean_inc_ref(v_constraint_2095_);
v_fst_2096_ = lean_ctor_get(v_x_2093_, 0);
lean_inc(v_fst_2096_);
lean_dec_ref(v_x_2093_);
v_lowerBound_2097_ = lean_ctor_get(v_constraint_2095_, 0);
lean_inc(v_lowerBound_2097_);
v_upperBound_2098_ = lean_ctor_get(v_constraint_2095_, 1);
lean_inc(v_upperBound_2098_);
lean_dec_ref(v_constraint_2095_);
v___x_2099_ = l_List_toString___redArg(v___x_2092_, v_fst_2096_);
v___x_2100_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_2101_ = lean_string_append(v___x_2099_, v___x_2100_);
if (!lean_is_scalar(v_lowerBound_2097_))
{
if (!lean_is_scalar(v_upperBound_2098_))
{
lean_object* v_val_2149_; lean_object* v_val_2150_; uint8_t v___x_2151_; 
v_val_2149_ = lean_ctor_get(v_lowerBound_2097_, 0);
lean_inc(v_val_2149_);
lean_dec_ref_known(v_lowerBound_2097_, 1);
v_val_2150_ = lean_ctor_get(v_upperBound_2098_, 0);
lean_inc(v_val_2150_);
lean_dec_ref_known(v_upperBound_2098_, 1);
v___x_2151_ = lean_int_dec_lt(v_val_2150_, v_val_2149_);
if (v___x_2151_ == 0)
{
uint8_t v___x_2152_; 
v___x_2152_ = lean_int_dec_eq(v_val_2149_, v_val_2150_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; lean_object* v___y_2155_; lean_object* v_intZero_2170_; uint8_t v_isNeg_2171_; 
v___x_2153_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_2170_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2171_ = lean_int_dec_lt(v_val_2149_, v_intZero_2170_);
if (v_isNeg_2171_ == 0)
{
lean_object* v_a_2172_; lean_object* v___x_2173_; 
v_a_2172_ = lean_nat_abs(v_val_2149_);
lean_dec(v_val_2149_);
v___x_2173_ = l_Nat_reprFast(v_a_2172_);
lean_dec(v_a_2172_);
v___y_2155_ = v___x_2173_;
goto v___jp_2154_;
}
else
{
lean_object* v_abs_2174_; lean_object* v_one_2175_; lean_object* v_a_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; 
v_abs_2174_ = lean_nat_abs(v_val_2149_);
lean_dec(v_val_2149_);
v_one_2175_ = lean_unsigned_to_nat(1u);
v_a_2176_ = lean_nat_sub(v_abs_2174_, v_one_2175_);
lean_dec(v_abs_2174_);
v___x_2177_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2178_ = lean_nat_add(v_a_2176_, v_one_2175_);
lean_dec(v_a_2176_);
v___x_2179_ = l_Nat_reprFast(v___x_2178_);
lean_dec(v___x_2178_);
v___x_2180_ = lean_string_append(v___x_2177_, v___x_2179_);
lean_dec_ref(v___x_2179_);
v___y_2155_ = v___x_2180_;
goto v___jp_2154_;
}
v___jp_2154_:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v_intZero_2159_; uint8_t v_isNeg_2160_; 
v___x_2156_ = lean_string_append(v___x_2153_, v___y_2155_);
lean_dec_ref(v___y_2155_);
v___x_2157_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_2158_ = lean_string_append(v___x_2156_, v___x_2157_);
v_intZero_2159_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2160_ = lean_int_dec_lt(v_val_2150_, v_intZero_2159_);
if (v_isNeg_2160_ == 0)
{
lean_object* v_a_2161_; lean_object* v___x_2162_; 
v_a_2161_ = lean_nat_abs(v_val_2150_);
lean_dec(v_val_2150_);
v___x_2162_ = l_Nat_reprFast(v_a_2161_);
lean_dec(v_a_2161_);
v___y_2103_ = v___x_2158_;
v___y_2104_ = v___x_2162_;
goto v___jp_2102_;
}
else
{
lean_object* v_abs_2163_; lean_object* v_one_2164_; lean_object* v_a_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v_abs_2163_ = lean_nat_abs(v_val_2150_);
lean_dec(v_val_2150_);
v_one_2164_ = lean_unsigned_to_nat(1u);
v_a_2165_ = lean_nat_sub(v_abs_2163_, v_one_2164_);
lean_dec(v_abs_2163_);
v___x_2166_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2167_ = lean_nat_add(v_a_2165_, v_one_2164_);
lean_dec(v_a_2165_);
v___x_2168_ = l_Nat_reprFast(v___x_2167_);
lean_dec(v___x_2167_);
v___x_2169_ = lean_string_append(v___x_2166_, v___x_2168_);
lean_dec_ref(v___x_2168_);
v___y_2103_ = v___x_2158_;
v___y_2104_ = v___x_2169_;
goto v___jp_2102_;
}
}
}
else
{
lean_object* v___x_2181_; lean_object* v___y_2183_; lean_object* v_intZero_2188_; uint8_t v_isNeg_2189_; 
lean_dec(v_val_2150_);
v___x_2181_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_2188_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2189_ = lean_int_dec_lt(v_val_2149_, v_intZero_2188_);
if (v_isNeg_2189_ == 0)
{
lean_object* v_a_2190_; lean_object* v___x_2191_; 
v_a_2190_ = lean_nat_abs(v_val_2149_);
lean_dec(v_val_2149_);
v___x_2191_ = l_Nat_reprFast(v_a_2190_);
lean_dec(v_a_2190_);
v___y_2183_ = v___x_2191_;
goto v___jp_2182_;
}
else
{
lean_object* v_abs_2192_; lean_object* v_one_2193_; lean_object* v_a_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; 
v_abs_2192_ = lean_nat_abs(v_val_2149_);
lean_dec(v_val_2149_);
v_one_2193_ = lean_unsigned_to_nat(1u);
v_a_2194_ = lean_nat_sub(v_abs_2192_, v_one_2193_);
lean_dec(v_abs_2192_);
v___x_2195_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2196_ = lean_nat_add(v_a_2194_, v_one_2193_);
lean_dec(v_a_2194_);
v___x_2197_ = l_Nat_reprFast(v___x_2196_);
lean_dec(v___x_2196_);
v___x_2198_ = lean_string_append(v___x_2195_, v___x_2197_);
lean_dec_ref(v___x_2197_);
v___y_2183_ = v___x_2198_;
goto v___jp_2182_;
}
v___jp_2182_:
{
lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2184_ = lean_string_append(v___x_2181_, v___y_2183_);
lean_dec_ref(v___y_2183_);
v___x_2185_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_2186_ = lean_string_append(v___x_2184_, v___x_2185_);
v___x_2187_ = lean_string_append(v___x_2101_, v___x_2186_);
lean_dec_ref(v___x_2186_);
return v___x_2187_;
}
}
}
else
{
lean_object* v___x_2199_; lean_object* v___x_2200_; 
lean_dec(v_val_2150_);
lean_dec(v_val_2149_);
v___x_2199_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_2200_ = lean_string_append(v___x_2101_, v___x_2199_);
return v___x_2200_;
}
}
else
{
lean_object* v_val_2130_; lean_object* v___x_2131_; lean_object* v___y_2133_; lean_object* v_intZero_2138_; uint8_t v_isNeg_2139_; 
v_val_2130_ = lean_ctor_get(v_lowerBound_2097_, 0);
lean_inc(v_val_2130_);
lean_dec_ref_known(v_lowerBound_2097_, 1);
v___x_2131_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_2138_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2139_ = lean_int_dec_lt(v_val_2130_, v_intZero_2138_);
if (v_isNeg_2139_ == 0)
{
lean_object* v_a_2140_; lean_object* v___x_2141_; 
v_a_2140_ = lean_nat_abs(v_val_2130_);
lean_dec(v_val_2130_);
v___x_2141_ = l_Nat_reprFast(v_a_2140_);
lean_dec(v_a_2140_);
v___y_2133_ = v___x_2141_;
goto v___jp_2132_;
}
else
{
lean_object* v_abs_2142_; lean_object* v_one_2143_; lean_object* v_a_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v_abs_2142_ = lean_nat_abs(v_val_2130_);
lean_dec(v_val_2130_);
v_one_2143_ = lean_unsigned_to_nat(1u);
v_a_2144_ = lean_nat_sub(v_abs_2142_, v_one_2143_);
lean_dec(v_abs_2142_);
v___x_2145_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2146_ = lean_nat_add(v_a_2144_, v_one_2143_);
lean_dec(v_a_2144_);
v___x_2147_ = l_Nat_reprFast(v___x_2146_);
lean_dec(v___x_2146_);
v___x_2148_ = lean_string_append(v___x_2145_, v___x_2147_);
lean_dec_ref(v___x_2147_);
v___y_2133_ = v___x_2148_;
goto v___jp_2132_;
}
v___jp_2132_:
{
lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; 
v___x_2134_ = lean_string_append(v___x_2131_, v___y_2133_);
lean_dec_ref(v___y_2133_);
v___x_2135_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_2136_ = lean_string_append(v___x_2134_, v___x_2135_);
v___x_2137_ = lean_string_append(v___x_2101_, v___x_2136_);
lean_dec_ref(v___x_2136_);
return v___x_2137_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_2098_))
{
lean_object* v_val_2111_; lean_object* v___x_2112_; lean_object* v___y_2114_; lean_object* v_intZero_2119_; uint8_t v_isNeg_2120_; 
v_val_2111_ = lean_ctor_get(v_upperBound_2098_, 0);
lean_inc(v_val_2111_);
lean_dec_ref_known(v_upperBound_2098_, 1);
v___x_2112_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_2119_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2120_ = lean_int_dec_lt(v_val_2111_, v_intZero_2119_);
if (v_isNeg_2120_ == 0)
{
lean_object* v_a_2121_; lean_object* v___x_2122_; 
v_a_2121_ = lean_nat_abs(v_val_2111_);
lean_dec(v_val_2111_);
v___x_2122_ = l_Nat_reprFast(v_a_2121_);
lean_dec(v_a_2121_);
v___y_2114_ = v___x_2122_;
goto v___jp_2113_;
}
else
{
lean_object* v_abs_2123_; lean_object* v_one_2124_; lean_object* v_a_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; 
v_abs_2123_ = lean_nat_abs(v_val_2111_);
lean_dec(v_val_2111_);
v_one_2124_ = lean_unsigned_to_nat(1u);
v_a_2125_ = lean_nat_sub(v_abs_2123_, v_one_2124_);
lean_dec(v_abs_2123_);
v___x_2126_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2127_ = lean_nat_add(v_a_2125_, v_one_2124_);
lean_dec(v_a_2125_);
v___x_2128_ = l_Nat_reprFast(v___x_2127_);
lean_dec(v___x_2127_);
v___x_2129_ = lean_string_append(v___x_2126_, v___x_2128_);
lean_dec_ref(v___x_2128_);
v___y_2114_ = v___x_2129_;
goto v___jp_2113_;
}
v___jp_2113_:
{
lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; 
v___x_2115_ = lean_string_append(v___x_2112_, v___y_2114_);
lean_dec_ref(v___y_2114_);
v___x_2116_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_2117_ = lean_string_append(v___x_2115_, v___x_2116_);
v___x_2118_ = lean_string_append(v___x_2101_, v___x_2117_);
lean_dec_ref(v___x_2117_);
return v___x_2118_;
}
}
else
{
lean_object* v___x_2109_; lean_object* v___x_2110_; 
v___x_2109_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_2110_ = lean_string_append(v___x_2101_, v___x_2109_);
return v___x_2110_;
}
}
v___jp_2102_:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v___x_2105_ = lean_string_append(v___y_2103_, v___y_2104_);
lean_dec_ref(v___y_2104_);
v___x_2106_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_2107_ = lean_string_append(v___x_2105_, v___x_2106_);
v___x_2108_ = lean_string_append(v___x_2101_, v___x_2107_);
lean_dec_ref(v___x_2107_);
return v___x_2108_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__2(lean_object* v___x_2201_, lean_object* v___f_2202_, lean_object* v_l_2203_, lean_object* v_acc_2204_){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = l_Std_DHashMap_Internal_AssocList_foldrM___redArg(v___x_2201_, v___f_2202_, v_acc_2204_, v_l_2203_);
return v___x_2205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3(lean_object* v___f_2227_, lean_object* v___f_2228_, lean_object* v_p_2229_){
_start:
{
uint8_t v_possible_2230_; 
v_possible_2230_ = lean_ctor_get_uint8(v_p_2229_, sizeof(void*)*7);
if (v_possible_2230_ == 0)
{
lean_object* v___x_2231_; 
lean_dec_ref(v_p_2229_);
lean_dec_ref(v___f_2228_);
lean_dec_ref(v___f_2227_);
v___x_2231_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0));
return v___x_2231_;
}
else
{
lean_object* v_constraints_2232_; uint8_t v___x_2233_; 
v_constraints_2232_ = lean_ctor_get(v_p_2229_, 2);
lean_inc_ref(v_constraints_2232_);
v___x_2233_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_2229_);
lean_dec_ref(v_p_2229_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; lean_object* v_buckets_2235_; lean_object* v___x_2236_; lean_object* v___y_2238_; lean_object* v___x_2242_; lean_object* v___x_2243_; lean_object* v___x_2244_; uint8_t v___x_2245_; 
v___x_2234_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__10));
v_buckets_2235_ = lean_ctor_get(v_constraints_2232_, 1);
lean_inc_ref(v_buckets_2235_);
lean_dec_ref(v_constraints_2232_);
v___x_2236_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_2242_ = lean_box(0);
v___x_2243_ = lean_array_get_size(v_buckets_2235_);
v___x_2244_ = lean_unsigned_to_nat(0u);
v___x_2245_ = lean_nat_dec_lt(v___x_2244_, v___x_2243_);
if (v___x_2245_ == 0)
{
lean_dec_ref(v_buckets_2235_);
lean_dec_ref(v___f_2228_);
v___y_2238_ = v___x_2242_;
goto v___jp_2237_;
}
else
{
lean_object* v___f_2246_; size_t v___x_2247_; size_t v___x_2248_; lean_object* v___x_2249_; 
v___f_2246_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__2), 4, 2);
lean_closure_set(v___f_2246_, 0, v___x_2234_);
lean_closure_set(v___f_2246_, 1, v___f_2228_);
v___x_2247_ = lean_usize_of_nat(v___x_2243_);
v___x_2248_ = ((size_t)0ULL);
v___x_2249_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2234_, v___f_2246_, v_buckets_2235_, v___x_2247_, v___x_2248_, v___x_2242_);
v___y_2238_ = v___x_2249_;
goto v___jp_2237_;
}
v___jp_2237_:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; 
v___x_2239_ = lean_box(0);
v___x_2240_ = l_List_mapTR_loop___redArg(v___f_2227_, v___y_2238_, v___x_2239_);
v___x_2241_ = l_String_intercalate(v___x_2236_, v___x_2240_);
return v___x_2241_;
}
}
else
{
lean_object* v___x_2250_; 
lean_dec_ref(v_constraints_2232_);
lean_dec_ref(v___f_2228_);
lean_dec_ref(v___f_2227_);
v___x_2250_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11));
return v___x_2250_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2(void){
_start:
{
lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; 
v___x_2265_ = lean_box(0);
v___x_2266_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1));
v___x_2267_ = l_Lean_Expr_const___override(v___x_2266_, v___x_2265_);
return v___x_2267_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6(void){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2273_ = lean_box(0);
v___x_2274_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5));
v___x_2275_ = l_Lean_Expr_const___override(v___x_2274_, v___x_2273_);
return v___x_2275_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9(void){
_start:
{
lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; 
v___x_2282_ = lean_box(0);
v___x_2283_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8));
v___x_2284_ = l_Lean_Expr_const___override(v___x_2283_, v___x_2282_);
return v___x_2284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse(lean_object* v_s_2285_, lean_object* v_x_2286_, lean_object* v_j_2287_, lean_object* v_assumptions_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, uint8_t v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v___x_2299_; 
v___x_2299_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_2290_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
if (lean_ptr_tag(v___x_2299_) == 0)
{
lean_object* v_a_2300_; lean_object* v___x_2301_; 
v_a_2300_ = lean_ctor_get(v___x_2299_, 0);
lean_inc_n(v_a_2300_, 2);
lean_dec_ref_known(v___x_2299_, 1);
v___x_2301_ = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_2286_, v_a_2300_, v_assumptions_2288_, v_j_2287_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
if (lean_ptr_tag(v___x_2301_) == 0)
{
lean_object* v_a_2302_; lean_object* v___x_2303_; lean_object* v_lowerBound_2304_; lean_object* v_upperBound_2305_; lean_object* v_nil_2306_; lean_object* v_cons_2307_; lean_object* v___x_2308_; lean_object* v___y_2310_; lean_object* v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___x_2333_; lean_object* v___y_2335_; 
v_a_2302_ = lean_ctor_get(v___x_2301_, 0);
lean_inc(v_a_2302_);
lean_dec_ref_known(v___x_2301_, 1);
v___x_2303_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v_lowerBound_2304_ = lean_ctor_get(v_s_2285_, 0);
v_upperBound_2305_ = lean_ctor_get(v_s_2285_, 1);
v_nil_2306_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_2307_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_2308_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_2306_, v_cons_2307_, v_x_2286_);
v___x_2333_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
if (!lean_is_scalar(v_lowerBound_2304_))
{
lean_object* v_val_2352_; lean_object* v___x_2353_; lean_object* v___y_2355_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v_val_2352_ = lean_ctor_get(v_lowerBound_2304_, 0);
v___x_2353_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_2357_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2358_ = lean_int_dec_le(v___x_2357_, v_val_2352_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
v___x_2359_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_2360_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_2361_ = lean_int_neg(v_val_2352_);
v___x_2362_ = l_Int_toNat(v___x_2361_);
lean_dec(v___x_2361_);
v___x_2363_ = l_Lean_instToExprInt_mkNat(v___x_2362_);
v___x_2364_ = l_Lean_mkApp3(v___x_2359_, v___x_2303_, v___x_2360_, v___x_2363_);
v___y_2355_ = v___x_2364_;
goto v___jp_2354_;
}
else
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = l_Int_toNat(v_val_2352_);
v___x_2366_ = l_Lean_instToExprInt_mkNat(v___x_2365_);
v___y_2355_ = v___x_2366_;
goto v___jp_2354_;
}
v___jp_2354_:
{
lean_object* v___x_2356_; 
v___x_2356_ = l_Lean_mkAppB(v___x_2353_, v___x_2303_, v___y_2355_);
v___y_2335_ = v___x_2356_;
goto v___jp_2334_;
}
}
else
{
lean_object* v___x_2351_; 
v___x_2351_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_2335_ = v___x_2351_;
goto v___jp_2334_;
}
v___jp_2309_:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2311_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2);
lean_inc_ref(v___y_2310_);
v___x_2312_ = l_Lean_Expr_app___override(v___x_2311_, v___y_2310_);
v___x_2313_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6);
v___x_2314_ = l_Lean_Meta_mkEq(v___x_2312_, v___x_2313_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
if (lean_ptr_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v___x_2316_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2315_);
lean_dec_ref_known(v___x_2314_, 1);
v___x_2316_ = l_Lean_Meta_mkDecideProof(v_a_2315_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
if (lean_ptr_tag(v___x_2316_) == 0)
{
lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2326_; 
v_a_2317_ = lean_ctor_get(v___x_2316_, 0);
v_isSharedCheck_2326_ = !lean_is_exclusive(v___x_2316_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2319_ = v___x_2316_;
v_isShared_2320_ = v_isSharedCheck_2326_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_dec(v___x_2316_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2326_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2324_; 
v___x_2321_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9);
v___x_2322_ = l_Lean_mkApp5(v___x_2321_, v___y_2310_, v_a_2317_, v___x_2308_, v_a_2300_, v_a_2302_);
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 0, v___x_2322_);
v___x_2324_ = v___x_2319_;
goto v_reusejp_2323_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v___x_2322_);
v___x_2324_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2323_;
}
v_reusejp_2323_:
{
return v___x_2324_;
}
}
}
else
{
lean_dec_ref(v___y_2310_);
lean_dec_ref(v___x_2308_);
lean_dec(v_a_2302_);
lean_dec(v_a_2300_);
return v___x_2316_;
}
}
else
{
lean_dec_ref(v___y_2310_);
lean_dec_ref(v___x_2308_);
lean_dec(v_a_2302_);
lean_dec(v_a_2300_);
return v___x_2314_;
}
}
v___jp_2327_:
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
lean_inc_ref(v___y_2329_);
v___x_2331_ = l_Lean_mkAppB(v___y_2329_, v___x_2303_, v___y_2330_);
v___x_2332_ = l_Lean_Expr_app___override(v___y_2328_, v___x_2331_);
v___y_2310_ = v___x_2332_;
goto v___jp_2309_;
}
v___jp_2334_:
{
lean_object* v___x_2336_; 
v___x_2336_ = l_Lean_Expr_app___override(v___x_2333_, v___y_2335_);
if (!lean_is_scalar(v_upperBound_2305_))
{
lean_object* v_val_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; uint8_t v___x_2342_; 
v_val_2339_ = lean_ctor_get(v_upperBound_2305_, 0);
v___x_2340_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_2341_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2342_ = lean_int_dec_le(v___x_2341_, v_val_2339_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; 
v___x_2343_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_2344_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_2345_ = lean_int_neg(v_val_2339_);
v___x_2346_ = l_Int_toNat(v___x_2345_);
lean_dec(v___x_2345_);
v___x_2347_ = l_Lean_instToExprInt_mkNat(v___x_2346_);
v___x_2348_ = l_Lean_mkApp3(v___x_2343_, v___x_2303_, v___x_2344_, v___x_2347_);
v___y_2328_ = v___x_2336_;
v___y_2329_ = v___x_2340_;
v___y_2330_ = v___x_2348_;
goto v___jp_2327_;
}
else
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2349_ = l_Int_toNat(v_val_2339_);
v___x_2350_ = l_Lean_instToExprInt_mkNat(v___x_2349_);
v___y_2328_ = v___x_2336_;
v___y_2329_ = v___x_2340_;
v___y_2330_ = v___x_2350_;
goto v___jp_2327_;
}
}
else
{
lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2337_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_2338_ = l_Lean_Expr_app___override(v___x_2336_, v___x_2337_);
v___y_2310_ = v___x_2338_;
goto v___jp_2309_;
}
}
}
else
{
lean_dec(v_a_2300_);
return v___x_2301_;
}
}
else
{
lean_dec_ref(v_j_2287_);
return v___x_2299_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___boxed(lean_object* v_s_2367_, lean_object* v_x_2368_, lean_object* v_j_2369_, lean_object* v_assumptions_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_){
_start:
{
uint8_t v_a_boxed_2381_; lean_object* v_res_2382_; 
v_a_boxed_2381_ = lean_unbox(v_a_2374_);
v_res_2382_ = l_Lean_Elab_Tactic_Omega_Problem_proveFalse(v_s_2367_, v_x_2368_, v_j_2369_, v_assumptions_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_boxed_2381_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_, v_a_2379_);
lean_dec(v_a_2379_);
lean_dec_ref(v_a_2378_);
lean_dec(v_a_2377_);
lean_dec_ref(v_a_2376_);
lean_dec(v_a_2375_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec(v_a_2371_);
lean_dec_ref(v_assumptions_2370_);
lean_dec(v_x_2368_);
lean_dec_ref(v_s_2367_);
return v_res_2382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint___lam__0(lean_object* v_constraint_2383_, lean_object* v_coeffs_2384_, lean_object* v_justification_2385_, lean_object* v_x_2386_){
_start:
{
lean_object* v___x_2387_; 
v___x_2387_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_constraint_2383_, v_coeffs_2384_, v_justification_2385_);
return v___x_2387_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(lean_object* v_a_2388_, lean_object* v_x_2389_){
_start:
{
if (!lean_is_scalar(v_x_2389_))
{
lean_object* v_key_2391_; lean_object* v_tail_2392_; uint8_t v___x_2393_; 
v_key_2391_ = lean_ctor_get(v_x_2389_, 0);
v_tail_2392_ = lean_ctor_get(v_x_2389_, 2);
v___x_2393_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2391_, v_a_2388_);
if (v___x_2393_ == 0)
{
v_x_2389_ = v_tail_2392_;
goto _start;
}
else
{
return v___x_2393_;
}
}
else
{
uint8_t v___x_2390_; 
v___x_2390_ = 0;
return v___x_2390_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg___boxed(lean_object* v_a_2395_, lean_object* v_x_2396_){
_start:
{
uint8_t v_res_2397_; lean_object* v_r_2398_; 
v_res_2397_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2395_, v_x_2396_);
lean_dec(v_x_2396_);
lean_dec(v_a_2395_);
v_r_2398_ = lean_box(v_res_2397_);
return v_r_2398_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(uint64_t v_x_2399_, lean_object* v_x_2400_){
_start:
{
if (!lean_is_scalar(v_x_2400_))
{
lean_object* v_head_2401_; lean_object* v_tail_2402_; lean_object* v_intZero_2403_; uint8_t v_isNeg_2404_; 
v_head_2401_ = lean_ctor_get(v_x_2400_, 0);
v_tail_2402_ = lean_ctor_get(v_x_2400_, 1);
v_intZero_2403_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2404_ = lean_int_dec_lt(v_head_2401_, v_intZero_2403_);
if (v_isNeg_2404_ == 0)
{
lean_object* v_a_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; uint64_t v___x_2408_; uint64_t v___x_2409_; 
v_a_2405_ = lean_nat_abs(v_head_2401_);
v___x_2406_ = lean_unsigned_to_nat(2u);
v___x_2407_ = lean_nat_mul(v___x_2406_, v_a_2405_);
lean_dec(v_a_2405_);
v___x_2408_ = lean_uint64_of_nat(v___x_2407_);
lean_dec(v___x_2407_);
v___x_2409_ = lean_uint64_mix_hash(v_x_2399_, v___x_2408_);
v_x_2399_ = v___x_2409_;
v_x_2400_ = v_tail_2402_;
goto _start;
}
else
{
lean_object* v_abs_2411_; lean_object* v_one_2412_; lean_object* v_a_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; uint64_t v___x_2417_; uint64_t v___x_2418_; 
v_abs_2411_ = lean_nat_abs(v_head_2401_);
v_one_2412_ = lean_unsigned_to_nat(1u);
v_a_2413_ = lean_nat_sub(v_abs_2411_, v_one_2412_);
lean_dec(v_abs_2411_);
v___x_2414_ = lean_unsigned_to_nat(2u);
v___x_2415_ = lean_nat_mul(v___x_2414_, v_a_2413_);
lean_dec(v_a_2413_);
v___x_2416_ = lean_nat_add(v___x_2415_, v_one_2412_);
lean_dec(v___x_2415_);
v___x_2417_ = lean_uint64_of_nat(v___x_2416_);
lean_dec(v___x_2416_);
v___x_2418_ = lean_uint64_mix_hash(v_x_2399_, v___x_2417_);
v_x_2399_ = v___x_2418_;
v_x_2400_ = v_tail_2402_;
goto _start;
}
}
else
{
return v_x_2399_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0___boxed(lean_object* v_x_2420_, lean_object* v_x_2421_){
_start:
{
uint64_t v_x_743__boxed_2422_; uint64_t v_res_2423_; lean_object* v_r_2424_; 
v_x_743__boxed_2422_ = lean_unbox_uint64(v_x_2420_);
lean_dec_ref(v_x_2420_);
v_res_2423_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v_x_743__boxed_2422_, v_x_2421_);
lean_dec(v_x_2421_);
v_r_2424_ = lean_box_uint64(v_res_2423_);
return v_r_2424_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_x_2425_, lean_object* v_x_2426_){
_start:
{
if (!lean_is_scalar(v_x_2426_))
{
lean_object* v_key_2427_; lean_object* v_value_2428_; lean_object* v_tail_2429_; lean_object* v___x_2431_; uint8_t v_isShared_2432_; uint8_t v_isSharedCheck_2453_; 
v_key_2427_ = lean_ctor_get(v_x_2426_, 0);
v_value_2428_ = lean_ctor_get(v_x_2426_, 1);
v_tail_2429_ = lean_ctor_get(v_x_2426_, 2);
v_isSharedCheck_2453_ = !lean_is_exclusive(v_x_2426_);
if (v_isSharedCheck_2453_ == 0)
{
v___x_2431_ = v_x_2426_;
v_isShared_2432_ = v_isSharedCheck_2453_;
goto v_resetjp_2430_;
}
else
{
lean_inc(v_tail_2429_);
lean_inc(v_value_2428_);
lean_inc(v_key_2427_);
lean_dec(v_x_2426_);
v___x_2431_ = lean_box(0);
v_isShared_2432_ = v_isSharedCheck_2453_;
goto v_resetjp_2430_;
}
v_resetjp_2430_:
{
lean_object* v___x_2433_; uint64_t v___x_2434_; uint64_t v___x_2435_; uint64_t v___x_2436_; uint64_t v___x_2437_; uint64_t v_fold_2438_; uint64_t v___x_2439_; uint64_t v___x_2440_; uint64_t v___x_2441_; size_t v___x_2442_; size_t v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; size_t v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2449_; 
v___x_2433_ = lean_array_get_size(v_x_2425_);
v___x_2434_ = 7ULL;
v___x_2435_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2434_, v_key_2427_);
v___x_2436_ = 32ULL;
v___x_2437_ = lean_uint64_shift_right(v___x_2435_, v___x_2436_);
v_fold_2438_ = lean_uint64_xor(v___x_2435_, v___x_2437_);
v___x_2439_ = 16ULL;
v___x_2440_ = lean_uint64_shift_right(v_fold_2438_, v___x_2439_);
v___x_2441_ = lean_uint64_xor(v_fold_2438_, v___x_2440_);
v___x_2442_ = lean_uint64_to_usize(v___x_2441_);
v___x_2443_ = lean_usize_of_nat(v___x_2433_);
v___x_2444_ = ((size_t)1ULL);
v___x_2445_ = lean_usize_sub(v___x_2443_, v___x_2444_);
v___x_2446_ = lean_usize_land(v___x_2442_, v___x_2445_);
v___x_2447_ = lean_array_uget_borrowed(v_x_2425_, v___x_2446_);
lean_inc(v___x_2447_);
if (v_isShared_2432_ == 0)
{
lean_ctor_set(v___x_2431_, 2, v___x_2447_);
v___x_2449_ = v___x_2431_;
goto v_reusejp_2448_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v_key_2427_);
lean_ctor_set(v_reuseFailAlloc_2452_, 1, v_value_2428_);
lean_ctor_set(v_reuseFailAlloc_2452_, 2, v___x_2447_);
v___x_2449_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2448_;
}
v_reusejp_2448_:
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_array_uset(v_x_2425_, v___x_2446_, v___x_2449_);
v_x_2425_ = v___x_2450_;
v_x_2426_ = v_tail_2429_;
goto _start;
}
}
}
else
{
return v_x_2425_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(lean_object* v_i_2454_, lean_object* v_source_2455_, lean_object* v_target_2456_){
_start:
{
lean_object* v___x_2457_; uint8_t v___x_2458_; 
v___x_2457_ = lean_array_get_size(v_source_2455_);
v___x_2458_ = lean_nat_dec_lt(v_i_2454_, v___x_2457_);
if (v___x_2458_ == 0)
{
lean_dec_ref(v_source_2455_);
lean_dec(v_i_2454_);
return v_target_2456_;
}
else
{
lean_object* v_xs_2459_; lean_object* v_es_2460_; lean_object* v___x_2461_; lean_object* v_source_2462_; lean_object* v_target_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; 
v_xs_2459_ = lean_ensure_exclusive_array(v_source_2455_);
v_es_2460_ = lean_array_fget_borrowed(v_xs_2459_, v_i_2454_);
v___x_2461_ = lean_box(0);
v_source_2462_ = lean_array_fset_exclusive_no_dec(v_xs_2459_, v_i_2454_, v___x_2461_);
v_target_2463_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(v_target_2456_, v_es_2460_);
v___x_2464_ = lean_unsigned_to_nat(1u);
v___x_2465_ = lean_nat_add(v_i_2454_, v___x_2464_);
lean_dec(v_i_2454_);
v_i_2454_ = v___x_2465_;
v_source_2455_ = v_source_2462_;
v_target_2456_ = v_target_2463_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(lean_object* v_data_2467_){
_start:
{
lean_object* v___x_2468_; lean_object* v___x_2469_; lean_object* v_nbuckets_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2468_ = lean_array_get_size(v_data_2467_);
v___x_2469_ = lean_unsigned_to_nat(2u);
v_nbuckets_2470_ = lean_nat_mul(v___x_2468_, v___x_2469_);
v___x_2471_ = lean_unsigned_to_nat(0u);
v___x_2472_ = lean_box(0);
v___x_2473_ = lean_mk_array(v_nbuckets_2470_, v___x_2472_);
v___x_2474_ = lean_array_propagate_mark(v_data_2467_, v___x_2473_);
v___x_2475_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(v___x_2471_, v_data_2467_, v___x_2474_);
return v___x_2475_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(lean_object* v_m_2476_, lean_object* v_a_2477_, lean_object* v_b_2478_){
_start:
{
lean_object* v_size_2479_; lean_object* v_buckets_2480_; lean_object* v___x_2481_; uint64_t v___x_2482_; uint64_t v___x_2483_; uint64_t v___x_2484_; uint64_t v___x_2485_; uint64_t v_fold_2486_; uint64_t v___x_2487_; uint64_t v___x_2488_; uint64_t v___x_2489_; size_t v___x_2490_; size_t v___x_2491_; size_t v___x_2492_; size_t v___x_2493_; size_t v___x_2494_; lean_object* v_bkt_2495_; uint8_t v___x_2496_; 
v_size_2479_ = lean_ctor_get(v_m_2476_, 0);
v_buckets_2480_ = lean_ctor_get(v_m_2476_, 1);
v___x_2481_ = lean_array_get_size(v_buckets_2480_);
v___x_2482_ = 7ULL;
v___x_2483_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2482_, v_a_2477_);
v___x_2484_ = 32ULL;
v___x_2485_ = lean_uint64_shift_right(v___x_2483_, v___x_2484_);
v_fold_2486_ = lean_uint64_xor(v___x_2483_, v___x_2485_);
v___x_2487_ = 16ULL;
v___x_2488_ = lean_uint64_shift_right(v_fold_2486_, v___x_2487_);
v___x_2489_ = lean_uint64_xor(v_fold_2486_, v___x_2488_);
v___x_2490_ = lean_uint64_to_usize(v___x_2489_);
v___x_2491_ = lean_usize_of_nat(v___x_2481_);
v___x_2492_ = ((size_t)1ULL);
v___x_2493_ = lean_usize_sub(v___x_2491_, v___x_2492_);
v___x_2494_ = lean_usize_land(v___x_2490_, v___x_2493_);
v_bkt_2495_ = lean_array_uget_borrowed(v_buckets_2480_, v___x_2494_);
v___x_2496_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2477_, v_bkt_2495_);
if (v___x_2496_ == 0)
{
lean_object* v___x_2498_; uint8_t v_isShared_2499_; uint8_t v_isSharedCheck_2517_; 
lean_inc_ref(v_buckets_2480_);
lean_inc(v_size_2479_);
v_isSharedCheck_2517_ = !lean_is_exclusive(v_m_2476_);
if (v_isSharedCheck_2517_ == 0)
{
lean_object* v_unused_2518_; lean_object* v_unused_2519_; 
v_unused_2518_ = lean_ctor_get(v_m_2476_, 1);
lean_dec(v_unused_2518_);
v_unused_2519_ = lean_ctor_get(v_m_2476_, 0);
lean_dec(v_unused_2519_);
v___x_2498_ = v_m_2476_;
v_isShared_2499_ = v_isSharedCheck_2517_;
goto v_resetjp_2497_;
}
else
{
lean_dec(v_m_2476_);
v___x_2498_ = lean_box(0);
v_isShared_2499_ = v_isSharedCheck_2517_;
goto v_resetjp_2497_;
}
v_resetjp_2497_:
{
lean_object* v___x_2500_; lean_object* v_size_x27_2501_; lean_object* v___x_2502_; lean_object* v_buckets_x27_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; uint8_t v___x_2509_; 
v___x_2500_ = lean_unsigned_to_nat(1u);
v_size_x27_2501_ = lean_nat_add(v_size_2479_, v___x_2500_);
lean_dec(v_size_2479_);
lean_inc(v_bkt_2495_);
v___x_2502_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2502_, 0, v_a_2477_);
lean_ctor_set(v___x_2502_, 1, v_b_2478_);
lean_ctor_set(v___x_2502_, 2, v_bkt_2495_);
v_buckets_x27_2503_ = lean_array_uset(v_buckets_2480_, v___x_2494_, v___x_2502_);
v___x_2504_ = lean_unsigned_to_nat(4u);
v___x_2505_ = lean_nat_mul(v_size_x27_2501_, v___x_2504_);
v___x_2506_ = lean_unsigned_to_nat(3u);
v___x_2507_ = lean_nat_div(v___x_2505_, v___x_2506_);
lean_dec(v___x_2505_);
v___x_2508_ = lean_array_get_size(v_buckets_x27_2503_);
v___x_2509_ = lean_nat_dec_le(v___x_2507_, v___x_2508_);
lean_dec(v___x_2507_);
if (v___x_2509_ == 0)
{
lean_object* v_val_2510_; lean_object* v___x_2512_; 
v_val_2510_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_buckets_x27_2503_);
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 1, v_val_2510_);
lean_ctor_set(v___x_2498_, 0, v_size_x27_2501_);
v___x_2512_ = v___x_2498_;
goto v_reusejp_2511_;
}
else
{
lean_object* v_reuseFailAlloc_2513_; 
v_reuseFailAlloc_2513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2513_, 0, v_size_x27_2501_);
lean_ctor_set(v_reuseFailAlloc_2513_, 1, v_val_2510_);
v___x_2512_ = v_reuseFailAlloc_2513_;
goto v_reusejp_2511_;
}
v_reusejp_2511_:
{
return v___x_2512_;
}
}
else
{
lean_object* v___x_2515_; 
if (v_isShared_2499_ == 0)
{
lean_ctor_set(v___x_2498_, 1, v_buckets_x27_2503_);
lean_ctor_set(v___x_2498_, 0, v_size_x27_2501_);
v___x_2515_ = v___x_2498_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2516_; 
v_reuseFailAlloc_2516_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2516_, 0, v_size_x27_2501_);
lean_ctor_set(v_reuseFailAlloc_2516_, 1, v_buckets_x27_2503_);
v___x_2515_ = v_reuseFailAlloc_2516_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
return v___x_2515_;
}
}
}
}
else
{
lean_dec(v_b_2478_);
lean_dec(v_a_2477_);
return v_m_2476_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(lean_object* v_a_2520_, lean_object* v_b_2521_, lean_object* v_x_2522_){
_start:
{
if (!lean_is_scalar(v_x_2522_))
{
lean_object* v_key_2523_; lean_object* v_value_2524_; lean_object* v_tail_2525_; lean_object* v___x_2527_; uint8_t v_isShared_2528_; uint8_t v_isSharedCheck_2537_; 
v_key_2523_ = lean_ctor_get(v_x_2522_, 0);
v_value_2524_ = lean_ctor_get(v_x_2522_, 1);
v_tail_2525_ = lean_ctor_get(v_x_2522_, 2);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_x_2522_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2527_ = v_x_2522_;
v_isShared_2528_ = v_isSharedCheck_2537_;
goto v_resetjp_2526_;
}
else
{
lean_inc(v_tail_2525_);
lean_inc(v_value_2524_);
lean_inc(v_key_2523_);
lean_dec(v_x_2522_);
v___x_2527_ = lean_box(0);
v_isShared_2528_ = v_isSharedCheck_2537_;
goto v_resetjp_2526_;
}
v_resetjp_2526_:
{
uint8_t v___x_2529_; 
v___x_2529_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2523_, v_a_2520_);
if (v___x_2529_ == 0)
{
lean_object* v___x_2530_; lean_object* v___x_2532_; 
v___x_2530_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2520_, v_b_2521_, v_tail_2525_);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 2, v___x_2530_);
v___x_2532_ = v___x_2527_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2533_; 
v_reuseFailAlloc_2533_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2533_, 0, v_key_2523_);
lean_ctor_set(v_reuseFailAlloc_2533_, 1, v_value_2524_);
lean_ctor_set(v_reuseFailAlloc_2533_, 2, v___x_2530_);
v___x_2532_ = v_reuseFailAlloc_2533_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
return v___x_2532_;
}
}
else
{
lean_object* v___x_2535_; 
lean_dec(v_value_2524_);
lean_dec(v_key_2523_);
if (v_isShared_2528_ == 0)
{
lean_ctor_set(v___x_2527_, 1, v_b_2521_);
lean_ctor_set(v___x_2527_, 0, v_a_2520_);
v___x_2535_ = v___x_2527_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_a_2520_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v_b_2521_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v_tail_2525_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
}
}
else
{
lean_dec(v_b_2521_);
lean_dec(v_a_2520_);
return v_x_2522_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(lean_object* v_m_2538_, lean_object* v_a_2539_, lean_object* v_b_2540_){
_start:
{
lean_object* v_size_2541_; lean_object* v_buckets_2542_; lean_object* v___x_2544_; uint8_t v_isShared_2545_; uint8_t v_isSharedCheck_2586_; 
v_size_2541_ = lean_ctor_get(v_m_2538_, 0);
v_buckets_2542_ = lean_ctor_get(v_m_2538_, 1);
v_isSharedCheck_2586_ = !lean_is_exclusive(v_m_2538_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2544_ = v_m_2538_;
v_isShared_2545_ = v_isSharedCheck_2586_;
goto v_resetjp_2543_;
}
else
{
lean_inc(v_buckets_2542_);
lean_inc(v_size_2541_);
lean_dec(v_m_2538_);
v___x_2544_ = lean_box(0);
v_isShared_2545_ = v_isSharedCheck_2586_;
goto v_resetjp_2543_;
}
v_resetjp_2543_:
{
lean_object* v___x_2546_; uint64_t v___x_2547_; uint64_t v___x_2548_; uint64_t v___x_2549_; uint64_t v___x_2550_; uint64_t v_fold_2551_; uint64_t v___x_2552_; uint64_t v___x_2553_; uint64_t v___x_2554_; size_t v___x_2555_; size_t v___x_2556_; size_t v___x_2557_; size_t v___x_2558_; size_t v___x_2559_; lean_object* v_bkt_2560_; uint8_t v___x_2561_; 
v___x_2546_ = lean_array_get_size(v_buckets_2542_);
v___x_2547_ = 7ULL;
v___x_2548_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2547_, v_a_2539_);
v___x_2549_ = 32ULL;
v___x_2550_ = lean_uint64_shift_right(v___x_2548_, v___x_2549_);
v_fold_2551_ = lean_uint64_xor(v___x_2548_, v___x_2550_);
v___x_2552_ = 16ULL;
v___x_2553_ = lean_uint64_shift_right(v_fold_2551_, v___x_2552_);
v___x_2554_ = lean_uint64_xor(v_fold_2551_, v___x_2553_);
v___x_2555_ = lean_uint64_to_usize(v___x_2554_);
v___x_2556_ = lean_usize_of_nat(v___x_2546_);
v___x_2557_ = ((size_t)1ULL);
v___x_2558_ = lean_usize_sub(v___x_2556_, v___x_2557_);
v___x_2559_ = lean_usize_land(v___x_2555_, v___x_2558_);
v_bkt_2560_ = lean_array_uget_borrowed(v_buckets_2542_, v___x_2559_);
v___x_2561_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2539_, v_bkt_2560_);
if (v___x_2561_ == 0)
{
lean_object* v___x_2562_; lean_object* v_size_x27_2563_; lean_object* v___x_2564_; lean_object* v_buckets_x27_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; uint8_t v___x_2571_; 
v___x_2562_ = lean_unsigned_to_nat(1u);
v_size_x27_2563_ = lean_nat_add(v_size_2541_, v___x_2562_);
lean_dec(v_size_2541_);
lean_inc(v_bkt_2560_);
v___x_2564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2564_, 0, v_a_2539_);
lean_ctor_set(v___x_2564_, 1, v_b_2540_);
lean_ctor_set(v___x_2564_, 2, v_bkt_2560_);
v_buckets_x27_2565_ = lean_array_uset(v_buckets_2542_, v___x_2559_, v___x_2564_);
v___x_2566_ = lean_unsigned_to_nat(4u);
v___x_2567_ = lean_nat_mul(v_size_x27_2563_, v___x_2566_);
v___x_2568_ = lean_unsigned_to_nat(3u);
v___x_2569_ = lean_nat_div(v___x_2567_, v___x_2568_);
lean_dec(v___x_2567_);
v___x_2570_ = lean_array_get_size(v_buckets_x27_2565_);
v___x_2571_ = lean_nat_dec_le(v___x_2569_, v___x_2570_);
lean_dec(v___x_2569_);
if (v___x_2571_ == 0)
{
lean_object* v_val_2572_; lean_object* v___x_2574_; 
v_val_2572_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_buckets_x27_2565_);
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 1, v_val_2572_);
lean_ctor_set(v___x_2544_, 0, v_size_x27_2563_);
v___x_2574_ = v___x_2544_;
goto v_reusejp_2573_;
}
else
{
lean_object* v_reuseFailAlloc_2575_; 
v_reuseFailAlloc_2575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2575_, 0, v_size_x27_2563_);
lean_ctor_set(v_reuseFailAlloc_2575_, 1, v_val_2572_);
v___x_2574_ = v_reuseFailAlloc_2575_;
goto v_reusejp_2573_;
}
v_reusejp_2573_:
{
return v___x_2574_;
}
}
else
{
lean_object* v___x_2577_; 
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 1, v_buckets_x27_2565_);
lean_ctor_set(v___x_2544_, 0, v_size_x27_2563_);
v___x_2577_ = v___x_2544_;
goto v_reusejp_2576_;
}
else
{
lean_object* v_reuseFailAlloc_2578_; 
v_reuseFailAlloc_2578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2578_, 0, v_size_x27_2563_);
lean_ctor_set(v_reuseFailAlloc_2578_, 1, v_buckets_x27_2565_);
v___x_2577_ = v_reuseFailAlloc_2578_;
goto v_reusejp_2576_;
}
v_reusejp_2576_:
{
return v___x_2577_;
}
}
}
else
{
lean_object* v___x_2579_; lean_object* v_buckets_x27_2580_; lean_object* v___x_2581_; lean_object* v___x_2582_; lean_object* v___x_2584_; 
lean_inc(v_bkt_2560_);
v___x_2579_ = lean_box(0);
v_buckets_x27_2580_ = lean_array_uset(v_buckets_2542_, v___x_2559_, v___x_2579_);
v___x_2581_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2539_, v_b_2540_, v_bkt_2560_);
v___x_2582_ = lean_array_uset(v_buckets_x27_2580_, v___x_2559_, v___x_2581_);
if (v_isShared_2545_ == 0)
{
lean_ctor_set(v___x_2544_, 1, v___x_2582_);
v___x_2584_ = v___x_2544_;
goto v_reusejp_2583_;
}
else
{
lean_object* v_reuseFailAlloc_2585_; 
v_reuseFailAlloc_2585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2585_, 0, v_size_2541_);
lean_ctor_set(v_reuseFailAlloc_2585_, 1, v___x_2582_);
v___x_2584_ = v_reuseFailAlloc_2585_;
goto v_reusejp_2583_;
}
v_reusejp_2583_:
{
return v___x_2584_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(lean_object* v_p_2587_, lean_object* v_x_2588_){
_start:
{
lean_object* v_coeffs_2589_; lean_object* v_constraint_2590_; lean_object* v_justification_2591_; uint8_t v___x_2592_; 
v_coeffs_2589_ = lean_ctor_get(v_x_2588_, 0);
lean_inc(v_coeffs_2589_);
v_constraint_2590_ = lean_ctor_get(v_x_2588_, 1);
lean_inc_ref(v_constraint_2590_);
v_justification_2591_ = lean_ctor_get(v_x_2588_, 2);
v___x_2592_ = l_Lean_Omega_Constraint_isImpossible(v_constraint_2590_);
if (v___x_2592_ == 0)
{
lean_object* v_assumptions_2593_; lean_object* v_numVars_2594_; lean_object* v_constraints_2595_; lean_object* v_equalities_2596_; lean_object* v_eliminations_2597_; uint8_t v_possible_2598_; lean_object* v_proveFalse_x3f_2599_; lean_object* v_explanation_x3f_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2618_; 
v_assumptions_2593_ = lean_ctor_get(v_p_2587_, 0);
v_numVars_2594_ = lean_ctor_get(v_p_2587_, 1);
v_constraints_2595_ = lean_ctor_get(v_p_2587_, 2);
v_equalities_2596_ = lean_ctor_get(v_p_2587_, 3);
v_eliminations_2597_ = lean_ctor_get(v_p_2587_, 4);
v_possible_2598_ = lean_ctor_get_uint8(v_p_2587_, sizeof(void*)*7);
v_proveFalse_x3f_2599_ = lean_ctor_get(v_p_2587_, 5);
v_explanation_x3f_2600_ = lean_ctor_get(v_p_2587_, 6);
v_isSharedCheck_2618_ = !lean_is_exclusive(v_p_2587_);
if (v_isSharedCheck_2618_ == 0)
{
v___x_2602_ = v_p_2587_;
v_isShared_2603_ = v_isSharedCheck_2618_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_explanation_x3f_2600_);
lean_inc(v_proveFalse_x3f_2599_);
lean_inc(v_eliminations_2597_);
lean_inc(v_equalities_2596_);
lean_inc(v_constraints_2595_);
lean_inc(v_numVars_2594_);
lean_inc(v_assumptions_2593_);
lean_dec(v_p_2587_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2618_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___y_2605_; lean_object* v___x_2616_; uint8_t v___x_2617_; 
v___x_2616_ = l_List_lengthTR___redArg(v_coeffs_2589_);
v___x_2617_ = lean_nat_dec_le(v_numVars_2594_, v___x_2616_);
if (v___x_2617_ == 0)
{
lean_dec(v___x_2616_);
v___y_2605_ = v_numVars_2594_;
goto v___jp_2604_;
}
else
{
lean_dec(v_numVars_2594_);
v___y_2605_ = v___x_2616_;
goto v___jp_2604_;
}
v___jp_2604_:
{
lean_object* v___x_2606_; uint8_t v___x_2607_; 
lean_inc(v_coeffs_2589_);
v___x_2606_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(v_constraints_2595_, v_coeffs_2589_, v_x_2588_);
v___x_2607_ = l_Lean_Omega_Constraint_isExact(v_constraint_2590_);
lean_dec_ref(v_constraint_2590_);
if (v___x_2607_ == 0)
{
lean_object* v___x_2609_; 
lean_dec(v_coeffs_2589_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 2, v___x_2606_);
lean_ctor_set(v___x_2602_, 1, v___y_2605_);
v___x_2609_ = v___x_2602_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v_assumptions_2593_);
lean_ctor_set(v_reuseFailAlloc_2610_, 1, v___y_2605_);
lean_ctor_set(v_reuseFailAlloc_2610_, 2, v___x_2606_);
lean_ctor_set(v_reuseFailAlloc_2610_, 3, v_equalities_2596_);
lean_ctor_set(v_reuseFailAlloc_2610_, 4, v_eliminations_2597_);
lean_ctor_set(v_reuseFailAlloc_2610_, 5, v_proveFalse_x3f_2599_);
lean_ctor_set(v_reuseFailAlloc_2610_, 6, v_explanation_x3f_2600_);
lean_ctor_set_uint8(v_reuseFailAlloc_2610_, sizeof(void*)*7, v_possible_2598_);
v___x_2609_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
return v___x_2609_;
}
}
else
{
lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2614_; 
v___x_2611_ = lean_box(0);
v___x_2612_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(v_equalities_2596_, v_coeffs_2589_, v___x_2611_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set(v___x_2602_, 3, v___x_2612_);
lean_ctor_set(v___x_2602_, 2, v___x_2606_);
lean_ctor_set(v___x_2602_, 1, v___y_2605_);
v___x_2614_ = v___x_2602_;
goto v_reusejp_2613_;
}
else
{
lean_object* v_reuseFailAlloc_2615_; 
v_reuseFailAlloc_2615_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2615_, 0, v_assumptions_2593_);
lean_ctor_set(v_reuseFailAlloc_2615_, 1, v___y_2605_);
lean_ctor_set(v_reuseFailAlloc_2615_, 2, v___x_2606_);
lean_ctor_set(v_reuseFailAlloc_2615_, 3, v___x_2612_);
lean_ctor_set(v_reuseFailAlloc_2615_, 4, v_eliminations_2597_);
lean_ctor_set(v_reuseFailAlloc_2615_, 5, v_proveFalse_x3f_2599_);
lean_ctor_set(v_reuseFailAlloc_2615_, 6, v_explanation_x3f_2600_);
lean_ctor_set_uint8(v_reuseFailAlloc_2615_, sizeof(void*)*7, v_possible_2598_);
v___x_2614_ = v_reuseFailAlloc_2615_;
goto v_reusejp_2613_;
}
v_reusejp_2613_:
{
return v___x_2614_;
}
}
}
}
}
else
{
lean_object* v_assumptions_2619_; lean_object* v_numVars_2620_; lean_object* v_constraints_2621_; lean_object* v_equalities_2622_; lean_object* v_eliminations_2623_; lean_object* v___x_2625_; uint8_t v_isShared_2626_; uint8_t v_isSharedCheck_2635_; 
lean_inc_ref(v_justification_2591_);
lean_dec_ref(v_x_2588_);
v_assumptions_2619_ = lean_ctor_get(v_p_2587_, 0);
v_numVars_2620_ = lean_ctor_get(v_p_2587_, 1);
v_constraints_2621_ = lean_ctor_get(v_p_2587_, 2);
v_equalities_2622_ = lean_ctor_get(v_p_2587_, 3);
v_eliminations_2623_ = lean_ctor_get(v_p_2587_, 4);
v_isSharedCheck_2635_ = !lean_is_exclusive(v_p_2587_);
if (v_isSharedCheck_2635_ == 0)
{
lean_object* v_unused_2636_; lean_object* v_unused_2637_; 
v_unused_2636_ = lean_ctor_get(v_p_2587_, 6);
lean_dec(v_unused_2636_);
v_unused_2637_ = lean_ctor_get(v_p_2587_, 5);
lean_dec(v_unused_2637_);
v___x_2625_ = v_p_2587_;
v_isShared_2626_ = v_isSharedCheck_2635_;
goto v_resetjp_2624_;
}
else
{
lean_inc(v_eliminations_2623_);
lean_inc(v_equalities_2622_);
lean_inc(v_constraints_2621_);
lean_inc(v_numVars_2620_);
lean_inc(v_assumptions_2619_);
lean_dec(v_p_2587_);
v___x_2625_ = lean_box(0);
v_isShared_2626_ = v_isSharedCheck_2635_;
goto v_resetjp_2624_;
}
v_resetjp_2624_:
{
lean_object* v___f_2627_; uint8_t v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2633_; 
lean_inc_ref(v_justification_2591_);
lean_inc(v_coeffs_2589_);
lean_inc_ref(v_constraint_2590_);
v___f_2627_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_insertConstraint___lam__0), 4, 3);
lean_closure_set(v___f_2627_, 0, v_constraint_2590_);
lean_closure_set(v___f_2627_, 1, v_coeffs_2589_);
lean_closure_set(v___f_2627_, 2, v_justification_2591_);
v___x_2628_ = 0;
lean_inc_ref(v_assumptions_2619_);
v___x_2629_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___boxed), 14, 4);
lean_closure_set(v___x_2629_, 0, v_constraint_2590_);
lean_closure_set(v___x_2629_, 1, v_coeffs_2589_);
lean_closure_set(v___x_2629_, 2, v_justification_2591_);
lean_closure_set(v___x_2629_, 3, v_assumptions_2619_);
v___x_2630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2630_, 0, v___x_2629_);
v___x_2631_ = lean_mk_thunk(v___f_2627_);
if (v_isShared_2626_ == 0)
{
lean_ctor_set(v___x_2625_, 6, v___x_2631_);
lean_ctor_set(v___x_2625_, 5, v___x_2630_);
v___x_2633_ = v___x_2625_;
goto v_reusejp_2632_;
}
else
{
lean_object* v_reuseFailAlloc_2634_; 
v_reuseFailAlloc_2634_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2634_, 0, v_assumptions_2619_);
lean_ctor_set(v_reuseFailAlloc_2634_, 1, v_numVars_2620_);
lean_ctor_set(v_reuseFailAlloc_2634_, 2, v_constraints_2621_);
lean_ctor_set(v_reuseFailAlloc_2634_, 3, v_equalities_2622_);
lean_ctor_set(v_reuseFailAlloc_2634_, 4, v_eliminations_2623_);
lean_ctor_set(v_reuseFailAlloc_2634_, 5, v___x_2630_);
lean_ctor_set(v_reuseFailAlloc_2634_, 6, v___x_2631_);
v___x_2633_ = v_reuseFailAlloc_2634_;
goto v_reusejp_2632_;
}
v_reusejp_2632_:
{
lean_ctor_set_uint8(v___x_2633_, sizeof(void*)*7, v___x_2628_);
return v___x_2633_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0(lean_object* v_00_u03b2_2638_, lean_object* v_m_2639_, lean_object* v_a_2640_, lean_object* v_b_2641_){
_start:
{
lean_object* v___x_2642_; 
v___x_2642_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(v_m_2639_, v_a_2640_, v_b_2641_);
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1(lean_object* v_00_u03b2_2643_, lean_object* v_m_2644_, lean_object* v_a_2645_, lean_object* v_b_2646_){
_start:
{
lean_object* v___x_2647_; 
v___x_2647_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(v_m_2644_, v_a_2645_, v_b_2646_);
return v___x_2647_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1(lean_object* v_00_u03b2_2648_, lean_object* v_a_2649_, lean_object* v_x_2650_){
_start:
{
uint8_t v___x_2651_; 
v___x_2651_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2649_, v_x_2650_);
return v___x_2651_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2652_, lean_object* v_a_2653_, lean_object* v_x_2654_){
_start:
{
uint8_t v_res_2655_; lean_object* v_r_2656_; 
v_res_2655_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1(v_00_u03b2_2652_, v_a_2653_, v_x_2654_);
lean_dec(v_x_2654_);
lean_dec(v_a_2653_);
v_r_2656_ = lean_box(v_res_2655_);
return v_r_2656_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2(lean_object* v_00_u03b2_2657_, lean_object* v_data_2658_){
_start:
{
lean_object* v___x_2659_; 
v___x_2659_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_data_2658_);
return v___x_2659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3(lean_object* v_00_u03b2_2660_, lean_object* v_a_2661_, lean_object* v_b_2662_, lean_object* v_x_2663_){
_start:
{
lean_object* v___x_2664_; 
v___x_2664_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2661_, v_b_2662_, v_x_2663_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_2665_, lean_object* v_i_2666_, lean_object* v_source_2667_, lean_object* v_target_2668_){
_start:
{
lean_object* v___x_2669_; 
v___x_2669_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(v_i_2666_, v_source_2667_, v_target_2668_);
return v___x_2669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_2670_, lean_object* v_x_2671_, lean_object* v_x_2672_){
_start:
{
lean_object* v___x_2673_; 
v___x_2673_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(v_x_2671_, v_x_2672_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(lean_object* v_a_2674_, lean_object* v_x_2675_){
_start:
{
if (!lean_is_scalar(v_x_2675_))
{
lean_object* v_key_2677_; lean_object* v_value_2678_; lean_object* v_tail_2679_; uint8_t v___x_2680_; 
v_key_2677_ = lean_ctor_get(v_x_2675_, 0);
v_value_2678_ = lean_ctor_get(v_x_2675_, 1);
v_tail_2679_ = lean_ctor_get(v_x_2675_, 2);
v___x_2680_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2677_, v_a_2674_);
if (v___x_2680_ == 0)
{
v_x_2675_ = v_tail_2679_;
goto _start;
}
else
{
lean_object* v___x_2682_; 
lean_inc(v_value_2678_);
v___x_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2682_, 0, v_value_2678_);
return v___x_2682_;
}
}
else
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_box(0);
return v___x_2676_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg___boxed(lean_object* v_a_2683_, lean_object* v_x_2684_){
_start:
{
lean_object* v_res_2685_; 
v_res_2685_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2683_, v_x_2684_);
lean_dec(v_x_2684_);
lean_dec(v_a_2683_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(lean_object* v_m_2686_, lean_object* v_a_2687_){
_start:
{
lean_object* v_buckets_2688_; lean_object* v___x_2689_; uint64_t v___x_2690_; uint64_t v___x_2691_; uint64_t v___x_2692_; uint64_t v___x_2693_; uint64_t v_fold_2694_; uint64_t v___x_2695_; uint64_t v___x_2696_; uint64_t v___x_2697_; size_t v___x_2698_; size_t v___x_2699_; size_t v___x_2700_; size_t v___x_2701_; size_t v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; 
v_buckets_2688_ = lean_ctor_get(v_m_2686_, 1);
v___x_2689_ = lean_array_get_size(v_buckets_2688_);
v___x_2690_ = 7ULL;
v___x_2691_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2690_, v_a_2687_);
v___x_2692_ = 32ULL;
v___x_2693_ = lean_uint64_shift_right(v___x_2691_, v___x_2692_);
v_fold_2694_ = lean_uint64_xor(v___x_2691_, v___x_2693_);
v___x_2695_ = 16ULL;
v___x_2696_ = lean_uint64_shift_right(v_fold_2694_, v___x_2695_);
v___x_2697_ = lean_uint64_xor(v_fold_2694_, v___x_2696_);
v___x_2698_ = lean_uint64_to_usize(v___x_2697_);
v___x_2699_ = lean_usize_of_nat(v___x_2689_);
v___x_2700_ = ((size_t)1ULL);
v___x_2701_ = lean_usize_sub(v___x_2699_, v___x_2700_);
v___x_2702_ = lean_usize_land(v___x_2698_, v___x_2701_);
v___x_2703_ = lean_array_uget_borrowed(v_buckets_2688_, v___x_2702_);
v___x_2704_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2687_, v___x_2703_);
return v___x_2704_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg___boxed(lean_object* v_m_2705_, lean_object* v_a_2706_){
_start:
{
lean_object* v_res_2707_; 
v_res_2707_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_m_2705_, v_a_2706_);
lean_dec(v_a_2706_);
lean_dec_ref(v_m_2705_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addConstraint(lean_object* v_p_2708_, lean_object* v_x_2709_){
_start:
{
uint8_t v_possible_2710_; 
v_possible_2710_ = lean_ctor_get_uint8(v_p_2708_, sizeof(void*)*7);
if (v_possible_2710_ == 0)
{
lean_dec_ref(v_x_2709_);
return v_p_2708_;
}
else
{
lean_object* v_coeffs_2711_; lean_object* v_constraint_2712_; lean_object* v_justification_2713_; lean_object* v_constraints_2714_; lean_object* v___x_2715_; 
v_coeffs_2711_ = lean_ctor_get(v_x_2709_, 0);
v_constraint_2712_ = lean_ctor_get(v_x_2709_, 1);
v_justification_2713_ = lean_ctor_get(v_x_2709_, 2);
v_constraints_2714_ = lean_ctor_get(v_p_2708_, 2);
v___x_2715_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_2714_, v_coeffs_2711_);
if (!lean_is_scalar(v___x_2715_))
{
lean_object* v_val_2720_; lean_object* v_coeffs_2721_; lean_object* v_constraint_2722_; lean_object* v_justification_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2738_; 
v_val_2720_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2720_);
lean_dec_ref_known(v___x_2715_, 1);
v_coeffs_2721_ = lean_ctor_get(v_val_2720_, 0);
v_constraint_2722_ = lean_ctor_get(v_val_2720_, 1);
v_justification_2723_ = lean_ctor_get(v_val_2720_, 2);
v_isSharedCheck_2738_ = !lean_is_exclusive(v_val_2720_);
if (v_isSharedCheck_2738_ == 0)
{
v___x_2725_ = v_val_2720_;
v_isShared_2726_ = v_isSharedCheck_2738_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_justification_2723_);
lean_inc(v_constraint_2722_);
lean_inc(v_coeffs_2721_);
lean_dec(v_val_2720_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2738_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v___x_2727_; uint8_t v___x_2728_; 
v___x_2727_ = lean_alloc_closure((void*)(l_Int_instDecidableEq___boxed), 2, 0);
lean_inc(v_coeffs_2711_);
v___x_2728_ = l_instDecidableEqList___redArg(v___x_2727_, v_coeffs_2711_, v_coeffs_2721_);
if (v___x_2728_ == 0)
{
lean_del_object(v___x_2725_);
lean_dec_ref(v_justification_2723_);
lean_dec_ref(v_constraint_2722_);
lean_dec_ref(v_x_2709_);
return v_p_2708_;
}
else
{
lean_object* v_r_2729_; uint8_t v___x_2730_; 
lean_inc_ref_n(v_constraint_2722_, 2);
lean_inc_ref(v_constraint_2712_);
v_r_2729_ = l_Lean_Omega_Constraint_combine(v_constraint_2712_, v_constraint_2722_);
lean_inc_ref(v_r_2729_);
v___x_2730_ = l_Lean_Omega_instDecidableEqConstraint_decEq(v_r_2729_, v_constraint_2722_);
if (v___x_2730_ == 0)
{
uint8_t v___x_2731_; 
lean_inc_ref(v_constraint_2712_);
lean_inc_ref(v_r_2729_);
v___x_2731_ = l_Lean_Omega_instDecidableEqConstraint_decEq(v_r_2729_, v_constraint_2712_);
if (v___x_2731_ == 0)
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
lean_inc_ref(v_justification_2713_);
lean_inc_ref(v_constraint_2712_);
lean_inc_n(v_coeffs_2711_, 2);
lean_dec_ref(v_x_2709_);
v___x_2732_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_2732_, 0, v_constraint_2712_);
lean_ctor_set(v___x_2732_, 1, v_constraint_2722_);
lean_ctor_set(v___x_2732_, 2, v_coeffs_2711_);
lean_ctor_set(v___x_2732_, 3, v_justification_2713_);
lean_ctor_set(v___x_2732_, 4, v_justification_2723_);
if (v_isShared_2726_ == 0)
{
lean_ctor_set(v___x_2725_, 2, v___x_2732_);
lean_ctor_set(v___x_2725_, 1, v_r_2729_);
lean_ctor_set(v___x_2725_, 0, v_coeffs_2711_);
v___x_2734_ = v___x_2725_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_coeffs_2711_);
lean_ctor_set(v_reuseFailAlloc_2736_, 1, v_r_2729_);
lean_ctor_set(v_reuseFailAlloc_2736_, 2, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
lean_object* v___x_2735_; 
v___x_2735_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2708_, v___x_2734_);
return v___x_2735_;
}
}
else
{
lean_object* v___x_2737_; 
lean_dec_ref(v_r_2729_);
lean_del_object(v___x_2725_);
lean_dec_ref(v_justification_2723_);
lean_dec_ref(v_constraint_2722_);
v___x_2737_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2708_, v_x_2709_);
return v___x_2737_;
}
}
else
{
lean_dec_ref(v_r_2729_);
lean_del_object(v___x_2725_);
lean_dec_ref(v_justification_2723_);
lean_dec_ref(v_constraint_2722_);
lean_dec_ref(v_x_2709_);
return v_p_2708_;
}
}
}
}
else
{
lean_object* v_lowerBound_2716_; 
v_lowerBound_2716_ = lean_ctor_get(v_constraint_2712_, 0);
if (lean_obj_tag(v_lowerBound_2716_) == 0)
{
lean_object* v_upperBound_2717_; 
v_upperBound_2717_ = lean_ctor_get(v_constraint_2712_, 1);
if (lean_obj_tag(v_upperBound_2717_) == 0)
{
lean_dec_ref(v_x_2709_);
return v_p_2708_;
}
else
{
lean_object* v___x_2718_; 
v___x_2718_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2708_, v_x_2709_);
return v___x_2718_;
}
}
else
{
lean_object* v___x_2719_; 
v___x_2719_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2708_, v_x_2709_);
return v___x_2719_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0(lean_object* v_00_u03b2_2739_, lean_object* v_m_2740_, lean_object* v_a_2741_){
_start:
{
lean_object* v___x_2742_; 
v___x_2742_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_m_2740_, v_a_2741_);
return v___x_2742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___boxed(lean_object* v_00_u03b2_2743_, lean_object* v_m_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
v_res_2746_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0(v_00_u03b2_2743_, v_m_2744_, v_a_2745_);
lean_dec(v_a_2745_);
lean_dec_ref(v_m_2744_);
return v_res_2746_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0(lean_object* v_00_u03b2_2747_, lean_object* v_a_2748_, lean_object* v_x_2749_){
_start:
{
lean_object* v___x_2750_; 
v___x_2750_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2748_, v_x_2749_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2751_, lean_object* v_a_2752_, lean_object* v_x_2753_){
_start:
{
lean_object* v_res_2754_; 
v_res_2754_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0(v_00_u03b2_2751_, v_a_2752_, v_x_2753_);
lean_dec(v_x_2753_);
lean_dec(v_a_2752_);
return v_res_2754_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__0(lean_object* v_x_2755_, lean_object* v_x_2756_){
_start:
{
if (!lean_is_scalar(v_x_2756_))
{
if (!lean_is_scalar(v_x_2755_))
{
lean_object* v_val_2763_; lean_object* v_key_2764_; lean_object* v_tail_2765_; lean_object* v_fst_2766_; lean_object* v_snd_2767_; lean_object* v___x_2769_; uint8_t v_isShared_2770_; uint8_t v_isSharedCheck_2788_; 
v_val_2763_ = lean_ctor_get(v_x_2755_, 0);
lean_inc(v_val_2763_);
v_key_2764_ = lean_ctor_get(v_x_2756_, 0);
lean_inc(v_key_2764_);
v_tail_2765_ = lean_ctor_get(v_x_2756_, 2);
lean_inc(v_tail_2765_);
lean_dec_ref_known(v_x_2756_, 3);
v_fst_2766_ = lean_ctor_get(v_val_2763_, 0);
v_snd_2767_ = lean_ctor_get(v_val_2763_, 1);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_val_2763_);
if (v_isSharedCheck_2788_ == 0)
{
v___x_2769_ = v_val_2763_;
v_isShared_2770_ = v_isSharedCheck_2788_;
goto v_resetjp_2768_;
}
else
{
lean_inc(v_snd_2767_);
lean_inc(v_fst_2766_);
lean_dec(v_val_2763_);
v___x_2769_ = lean_box(0);
v_isShared_2770_ = v_isSharedCheck_2788_;
goto v_resetjp_2768_;
}
v_resetjp_2768_:
{
lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = lean_unsigned_to_nat(2u);
v___x_2772_ = lean_nat_dec_le(v___x_2771_, v_snd_2767_);
if (v___x_2772_ == 0)
{
lean_del_object(v___x_2769_);
lean_dec(v_snd_2767_);
lean_dec(v_fst_2766_);
lean_dec(v_key_2764_);
v_x_2756_ = v_tail_2765_;
goto _start;
}
else
{
lean_object* v_m_x27_2774_; uint8_t v___x_2781_; 
lean_inc(v_key_2764_);
v_m_x27_2774_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_key_2764_);
v___x_2781_ = lean_nat_dec_lt(v_m_x27_2774_, v_snd_2767_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
v___x_2782_ = lean_nat_dec_eq(v_m_x27_2774_, v_snd_2767_);
lean_dec(v_snd_2767_);
if (v___x_2782_ == 0)
{
lean_dec(v_m_x27_2774_);
lean_del_object(v___x_2769_);
lean_dec(v_fst_2766_);
lean_dec(v_key_2764_);
v_x_2756_ = v_tail_2765_;
goto _start;
}
else
{
lean_object* v___x_2784_; lean_object* v___x_2785_; uint8_t v___x_2786_; 
lean_inc(v_key_2764_);
v___x_2784_ = l_Lean_Elab_Tactic_Omega_List_maxNatAbs(v_key_2764_);
v___x_2785_ = l_Lean_Elab_Tactic_Omega_List_maxNatAbs(v_fst_2766_);
v___x_2786_ = lean_nat_dec_lt(v___x_2784_, v___x_2785_);
lean_dec(v___x_2785_);
lean_dec(v___x_2784_);
if (v___x_2786_ == 0)
{
lean_dec(v_m_x27_2774_);
lean_del_object(v___x_2769_);
lean_dec(v_key_2764_);
v_x_2756_ = v_tail_2765_;
goto _start;
}
else
{
lean_dec_ref_known(v_x_2755_, 1);
goto v___jp_2775_;
}
}
}
else
{
lean_dec(v_snd_2767_);
lean_dec(v_fst_2766_);
lean_dec_ref_known(v_x_2755_, 1);
goto v___jp_2775_;
}
v___jp_2775_:
{
lean_object* v___x_2777_; 
if (v_isShared_2770_ == 0)
{
lean_ctor_set(v___x_2769_, 1, v_m_x27_2774_);
lean_ctor_set(v___x_2769_, 0, v_key_2764_);
v___x_2777_ = v___x_2769_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v_key_2764_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v_m_x27_2774_);
v___x_2777_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
lean_object* v___x_2778_; 
v___x_2778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2778_, 0, v___x_2777_);
v_x_2755_ = v___x_2778_;
v_x_2756_ = v_tail_2765_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_key_2757_; lean_object* v_tail_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; 
v_key_2757_ = lean_ctor_get(v_x_2756_, 0);
lean_inc_n(v_key_2757_, 2);
v_tail_2758_ = lean_ctor_get(v_x_2756_, 2);
lean_inc(v_tail_2758_);
lean_dec_ref_known(v_x_2756_, 3);
v___x_2759_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_key_2757_);
v___x_2760_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2760_, 0, v_key_2757_);
lean_ctor_set(v___x_2760_, 1, v___x_2759_);
v___x_2761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2761_, 0, v___x_2760_);
v_x_2755_ = v___x_2761_;
v_x_2756_ = v_tail_2758_;
goto _start;
}
}
else
{
return v_x_2755_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(lean_object* v_as_2789_, size_t v_i_2790_, size_t v_stop_2791_, lean_object* v_b_2792_){
_start:
{
uint8_t v___x_2793_; 
v___x_2793_ = lean_usize_dec_eq(v_i_2790_, v_stop_2791_);
if (v___x_2793_ == 0)
{
lean_object* v___x_2794_; lean_object* v___x_2795_; size_t v___x_2796_; size_t v___x_2797_; 
v___x_2794_ = lean_array_uget_borrowed(v_as_2789_, v_i_2790_);
lean_inc(v___x_2794_);
v___x_2795_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__0(v_b_2792_, v___x_2794_);
v___x_2796_ = ((size_t)1ULL);
v___x_2797_ = lean_usize_add(v_i_2790_, v___x_2796_);
v_i_2790_ = v___x_2797_;
v_b_2792_ = v___x_2795_;
goto _start;
}
else
{
return v_b_2792_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1___boxed(lean_object* v_as_2799_, lean_object* v_i_2800_, lean_object* v_stop_2801_, lean_object* v_b_2802_){
_start:
{
size_t v_i_boxed_2803_; size_t v_stop_boxed_2804_; lean_object* v_res_2805_; 
v_i_boxed_2803_ = lean_unbox_usize(v_i_2800_);
lean_dec(v_i_2800_);
v_stop_boxed_2804_ = lean_unbox_usize(v_stop_2801_);
lean_dec(v_stop_2801_);
v_res_2805_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(v_as_2799_, v_i_boxed_2803_, v_stop_boxed_2804_, v_b_2802_);
lean_dec_ref(v_as_2799_);
return v_res_2805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality(lean_object* v_p_2806_){
_start:
{
lean_object* v_equalities_2807_; lean_object* v_buckets_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; uint8_t v___x_2812_; 
v_equalities_2807_ = lean_ctor_get(v_p_2806_, 3);
v_buckets_2808_ = lean_ctor_get(v_equalities_2807_, 1);
v___x_2809_ = lean_box(0);
v___x_2810_ = lean_unsigned_to_nat(0u);
v___x_2811_ = lean_array_get_size(v_buckets_2808_);
v___x_2812_ = lean_nat_dec_lt(v___x_2810_, v___x_2811_);
if (v___x_2812_ == 0)
{
return v___x_2809_;
}
else
{
size_t v___x_2813_; size_t v___x_2814_; lean_object* v___x_2815_; 
v___x_2813_ = ((size_t)0ULL);
v___x_2814_ = lean_usize_of_nat(v___x_2811_);
v___x_2815_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(v_buckets_2808_, v___x_2813_, v___x_2814_, v___x_2809_);
return v___x_2815_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality___boxed(lean_object* v_p_2816_){
_start:
{
lean_object* v_res_2817_; 
v_res_2817_ = l_Lean_Elab_Tactic_Omega_Problem_selectEquality(v_p_2816_);
lean_dec_ref(v_p_2816_);
return v_res_2817_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2818_ = lean_unsigned_to_nat(1u);
v___x_2819_ = lean_nat_to_int(v___x_2818_);
return v___x_2819_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2820_; lean_object* v___x_2821_; 
v___x_2820_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2821_ = lean_int_neg(v___x_2820_);
return v___x_2821_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(lean_object* v_as_2822_, size_t v_i_2823_, size_t v_stop_2824_, lean_object* v_b_2825_){
_start:
{
uint8_t v___x_2826_; 
v___x_2826_ = lean_usize_dec_eq(v_i_2823_, v_stop_2824_);
if (v___x_2826_ == 0)
{
size_t v___x_2827_; size_t v___x_2828_; lean_object* v___x_2829_; lean_object* v_snd_2830_; lean_object* v_fst_2831_; lean_object* v_fst_2832_; lean_object* v_snd_2833_; lean_object* v_coeffs_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; uint8_t v___x_2837_; 
v___x_2827_ = ((size_t)1ULL);
v___x_2828_ = lean_usize_sub(v_i_2823_, v___x_2827_);
v___x_2829_ = lean_array_uget_borrowed(v_as_2822_, v___x_2828_);
v_snd_2830_ = lean_ctor_get(v___x_2829_, 1);
v_fst_2831_ = lean_ctor_get(v___x_2829_, 0);
v_fst_2832_ = lean_ctor_get(v_snd_2830_, 0);
v_snd_2833_ = lean_ctor_get(v_snd_2830_, 1);
v_coeffs_2834_ = lean_ctor_get(v_b_2825_, 0);
lean_inc(v_fst_2832_);
v___x_2835_ = l_Lean_Omega_IntList_get(v_coeffs_2834_, v_fst_2832_);
v___x_2836_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2837_ = lean_int_dec_eq(v___x_2835_, v___x_2836_);
if (v___x_2837_ == 0)
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; 
v___x_2838_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2839_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1);
v___x_2840_ = lean_int_mul(v___x_2839_, v_snd_2833_);
v___x_2841_ = lean_int_mul(v___x_2840_, v___x_2835_);
lean_dec(v___x_2835_);
lean_dec(v___x_2840_);
lean_inc(v_fst_2831_);
v___x_2842_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v___x_2841_, v_fst_2831_, v___x_2838_, v_b_2825_);
v_i_2823_ = v___x_2828_;
v_b_2825_ = v___x_2842_;
goto _start;
}
else
{
lean_dec(v___x_2835_);
v_i_2823_ = v___x_2828_;
goto _start;
}
}
else
{
return v_b_2825_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___boxed(lean_object* v_as_2845_, lean_object* v_i_2846_, lean_object* v_stop_2847_, lean_object* v_b_2848_){
_start:
{
size_t v_i_boxed_2849_; size_t v_stop_boxed_2850_; lean_object* v_res_2851_; 
v_i_boxed_2849_ = lean_unbox_usize(v_i_2846_);
lean_dec(v_i_2846_);
v_stop_boxed_2850_ = lean_unbox_usize(v_stop_2847_);
lean_dec(v_stop_2847_);
v_res_2851_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(v_as_2845_, v_i_boxed_2849_, v_stop_boxed_2850_, v_b_2848_);
lean_dec_ref(v_as_2845_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0(lean_object* v_init_2852_, lean_object* v_l_2853_){
_start:
{
lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; uint8_t v___x_2857_; 
v___x_2854_ = lean_array_mk(v_l_2853_);
v___x_2855_ = lean_array_get_size(v___x_2854_);
v___x_2856_ = lean_unsigned_to_nat(0u);
v___x_2857_ = lean_nat_dec_lt(v___x_2856_, v___x_2855_);
if (v___x_2857_ == 0)
{
lean_dec_ref(v___x_2854_);
return v_init_2852_;
}
else
{
size_t v___x_2858_; size_t v___x_2859_; lean_object* v___x_2860_; 
v___x_2858_ = lean_usize_of_nat(v___x_2855_);
v___x_2859_ = ((size_t)0ULL);
v___x_2860_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(v___x_2854_, v___x_2858_, v___x_2859_, v_init_2852_);
lean_dec_ref(v___x_2854_);
return v___x_2860_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(lean_object* v_p_2861_, lean_object* v_f_2862_){
_start:
{
lean_object* v_eliminations_2863_; lean_object* v___x_2864_; 
v_eliminations_2863_ = lean_ctor_get(v_p_2861_, 4);
lean_inc(v_eliminations_2863_);
lean_dec_ref(v_p_2861_);
v___x_2864_ = l_List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0(v_f_2862_, v_eliminations_2863_);
return v___x_2864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___lam__0(lean_object* v_x_2865_){
_start:
{
lean_object* v___x_2866_; 
v___x_2866_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
return v___x_2866_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(lean_object* v___y_2867_, lean_object* v_sign_2868_, lean_object* v_val_2869_, lean_object* v_x_2870_, lean_object* v_x_2871_){
_start:
{
if (!lean_is_scalar(v_x_2871_))
{
lean_object* v_key_2872_; lean_object* v_value_2873_; lean_object* v_tail_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; uint8_t v___x_2877_; 
v_key_2872_ = lean_ctor_get(v_x_2871_, 0);
lean_inc(v_key_2872_);
v_value_2873_ = lean_ctor_get(v_x_2871_, 1);
lean_inc(v_value_2873_);
v_tail_2874_ = lean_ctor_get(v_x_2871_, 2);
lean_inc(v_tail_2874_);
lean_dec_ref_known(v_x_2871_, 3);
lean_inc(v___y_2867_);
v___x_2875_ = l_Lean_Omega_IntList_get(v_key_2872_, v___y_2867_);
lean_dec(v_key_2872_);
v___x_2876_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2877_ = lean_int_dec_eq(v___x_2875_, v___x_2876_);
if (v___x_2877_ == 0)
{
lean_object* v___x_2878_; lean_object* v___x_2879_; lean_object* v___x_2880_; lean_object* v_k_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___x_2884_; 
v___x_2878_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2879_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1);
v___x_2880_ = lean_int_mul(v___x_2879_, v_sign_2868_);
v_k_2881_ = lean_int_mul(v___x_2880_, v___x_2875_);
lean_dec(v___x_2875_);
lean_dec(v___x_2880_);
lean_inc_ref(v_val_2869_);
v___x_2882_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v_k_2881_, v_val_2869_, v___x_2878_, v_value_2873_);
v___x_2883_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v___x_2882_);
v___x_2884_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_x_2870_, v___x_2883_);
v_x_2870_ = v___x_2884_;
v_x_2871_ = v_tail_2874_;
goto _start;
}
else
{
lean_object* v___x_2886_; 
lean_dec(v___x_2875_);
v___x_2886_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_x_2870_, v_value_2873_);
v_x_2870_ = v___x_2886_;
v_x_2871_ = v_tail_2874_;
goto _start;
}
}
else
{
lean_dec_ref(v_val_2869_);
lean_dec(v___y_2867_);
return v_x_2870_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0___boxed(lean_object* v___y_2888_, lean_object* v_sign_2889_, lean_object* v_val_2890_, lean_object* v_x_2891_, lean_object* v_x_2892_){
_start:
{
lean_object* v_res_2893_; 
v_res_2893_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(v___y_2888_, v_sign_2889_, v_val_2890_, v_x_2891_, v_x_2892_);
lean_dec(v_sign_2889_);
return v_res_2893_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(lean_object* v___y_2894_, lean_object* v_sign_2895_, lean_object* v_val_2896_, lean_object* v_as_2897_, size_t v_i_2898_, size_t v_stop_2899_, lean_object* v_b_2900_){
_start:
{
uint8_t v___x_2901_; 
v___x_2901_ = lean_usize_dec_eq(v_i_2898_, v_stop_2899_);
if (v___x_2901_ == 0)
{
lean_object* v___x_2902_; lean_object* v___x_2903_; size_t v___x_2904_; size_t v___x_2905_; 
v___x_2902_ = lean_array_uget_borrowed(v_as_2897_, v_i_2898_);
lean_inc(v___x_2902_);
lean_inc_ref(v_val_2896_);
lean_inc(v___y_2894_);
v___x_2903_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(v___y_2894_, v_sign_2895_, v_val_2896_, v_b_2900_, v___x_2902_);
v___x_2904_ = ((size_t)1ULL);
v___x_2905_ = lean_usize_add(v_i_2898_, v___x_2904_);
v_i_2898_ = v___x_2905_;
v_b_2900_ = v___x_2903_;
goto _start;
}
else
{
lean_dec_ref(v_val_2896_);
lean_dec(v___y_2894_);
return v_b_2900_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1___boxed(lean_object* v___y_2907_, lean_object* v_sign_2908_, lean_object* v_val_2909_, lean_object* v_as_2910_, lean_object* v_i_2911_, lean_object* v_stop_2912_, lean_object* v_b_2913_){
_start:
{
size_t v_i_boxed_2914_; size_t v_stop_boxed_2915_; lean_object* v_res_2916_; 
v_i_boxed_2914_ = lean_unbox_usize(v_i_2911_);
lean_dec(v_i_2911_);
v_stop_boxed_2915_ = lean_unbox_usize(v_stop_2912_);
lean_dec(v_stop_2912_);
v_res_2916_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(v___y_2907_, v_sign_2908_, v_val_2909_, v_as_2910_, v_i_boxed_2914_, v_stop_boxed_2915_, v_b_2913_);
lean_dec_ref(v_as_2910_);
lean_dec(v_sign_2908_);
return v_res_2916_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(lean_object* v_a_2917_, lean_object* v_a_2918_){
_start:
{
if (!lean_is_scalar(v_a_2917_))
{
lean_object* v_head_2920_; lean_object* v_tail_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; uint8_t v___x_2924_; 
v_head_2920_ = lean_ctor_get(v_a_2917_, 0);
v_tail_2921_ = lean_ctor_get(v_a_2917_, 1);
v___x_2922_ = lean_nat_abs(v_head_2920_);
v___x_2923_ = lean_unsigned_to_nat(1u);
v___x_2924_ = lean_nat_dec_eq(v___x_2922_, v___x_2923_);
lean_dec(v___x_2922_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; 
v___x_2925_ = lean_nat_add(v_a_2918_, v___x_2923_);
lean_dec(v_a_2918_);
v_a_2917_ = v_tail_2921_;
v_a_2918_ = v___x_2925_;
goto _start;
}
else
{
lean_object* v___x_2927_; 
v___x_2927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2927_, 0, v_a_2918_);
return v___x_2927_;
}
}
else
{
lean_object* v___x_2919_; 
lean_dec(v_a_2918_);
v___x_2919_ = lean_box(0);
return v___x_2919_;
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2___boxed(lean_object* v_a_2928_, lean_object* v_a_2929_){
_start:
{
lean_object* v_res_2930_; 
v_res_2930_ = l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(v_a_2928_, v_a_2929_);
lean_dec(v_a_2928_);
return v_res_2930_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1(void){
_start:
{
lean_object* v___x_2932_; lean_object* v___x_2933_; lean_object* v___x_2934_; 
v___x_2932_ = lean_box(0);
v___x_2933_ = lean_unsigned_to_nat(16u);
v___x_2934_ = lean_mk_array(v___x_2933_, v___x_2932_);
return v___x_2934_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2(void){
_start:
{
lean_object* v___x_2935_; lean_object* v___x_2936_; lean_object* v___x_2937_; 
v___x_2935_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1);
v___x_2936_ = lean_unsigned_to_nat(0u);
v___x_2937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2937_, 0, v___x_2936_);
lean_ctor_set(v___x_2937_, 1, v___x_2935_);
return v___x_2937_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3(void){
_start:
{
lean_object* v___f_2938_; lean_object* v___x_2939_; 
v___f_2938_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__0));
v___x_2939_ = lean_mk_thunk(v___f_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(lean_object* v_p_2940_, lean_object* v_c_2941_){
_start:
{
lean_object* v___y_2943_; lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2986_ = lean_unsigned_to_nat(0u);
v___x_2987_ = l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(v_c_2941_, v___x_2986_);
if (!lean_is_scalar(v___x_2987_))
{
lean_object* v_val_2988_; 
v_val_2988_ = lean_ctor_get(v___x_2987_, 0);
lean_inc(v_val_2988_);
lean_dec_ref_known(v___x_2987_, 1);
v___y_2943_ = v_val_2988_;
goto v___jp_2942_;
}
else
{
v___y_2943_ = v___x_2986_;
goto v___jp_2942_;
}
v___jp_2942_:
{
lean_object* v_assumptions_2944_; lean_object* v_constraints_2945_; lean_object* v_eliminations_2946_; lean_object* v___x_2947_; 
v_assumptions_2944_ = lean_ctor_get(v_p_2940_, 0);
v_constraints_2945_ = lean_ctor_get(v_p_2940_, 2);
lean_inc_ref(v_constraints_2945_);
v_eliminations_2946_ = lean_ctor_get(v_p_2940_, 4);
v___x_2947_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_2945_, v_c_2941_);
if (lean_obj_tag(v___x_2947_) == 1)
{
lean_object* v___x_2949_; uint8_t v_isShared_2950_; uint8_t v_isSharedCheck_2978_; 
lean_inc(v_eliminations_2946_);
lean_inc_ref(v_assumptions_2944_);
v_isSharedCheck_2978_ = !lean_is_exclusive(v_p_2940_);
if (v_isSharedCheck_2978_ == 0)
{
lean_object* v_unused_2979_; lean_object* v_unused_2980_; lean_object* v_unused_2981_; lean_object* v_unused_2982_; lean_object* v_unused_2983_; lean_object* v_unused_2984_; lean_object* v_unused_2985_; 
v_unused_2979_ = lean_ctor_get(v_p_2940_, 6);
lean_dec(v_unused_2979_);
v_unused_2980_ = lean_ctor_get(v_p_2940_, 5);
lean_dec(v_unused_2980_);
v_unused_2981_ = lean_ctor_get(v_p_2940_, 4);
lean_dec(v_unused_2981_);
v_unused_2982_ = lean_ctor_get(v_p_2940_, 3);
lean_dec(v_unused_2982_);
v_unused_2983_ = lean_ctor_get(v_p_2940_, 2);
lean_dec(v_unused_2983_);
v_unused_2984_ = lean_ctor_get(v_p_2940_, 1);
lean_dec(v_unused_2984_);
v_unused_2985_ = lean_ctor_get(v_p_2940_, 0);
lean_dec(v_unused_2985_);
v___x_2949_ = v_p_2940_;
v_isShared_2950_ = v_isSharedCheck_2978_;
goto v_resetjp_2948_;
}
else
{
lean_dec(v_p_2940_);
v___x_2949_ = lean_box(0);
v_isShared_2950_ = v_isSharedCheck_2978_;
goto v_resetjp_2948_;
}
v_resetjp_2948_:
{
lean_object* v_val_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v_buckets_2954_; lean_object* v___x_2956_; uint8_t v_isShared_2957_; uint8_t v_isSharedCheck_2976_; 
v_val_2951_ = lean_ctor_get(v___x_2947_, 0);
lean_inc(v_val_2951_);
lean_dec_ref_known(v___x_2947_, 1);
v___x_2952_ = lean_unsigned_to_nat(0u);
v___x_2953_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2);
v_buckets_2954_ = lean_ctor_get(v_constraints_2945_, 1);
v_isSharedCheck_2976_ = !lean_is_exclusive(v_constraints_2945_);
if (v_isSharedCheck_2976_ == 0)
{
lean_object* v_unused_2977_; 
v_unused_2977_ = lean_ctor_get(v_constraints_2945_, 0);
lean_dec(v_unused_2977_);
v___x_2956_ = v_constraints_2945_;
v_isShared_2957_ = v_isSharedCheck_2976_;
goto v_resetjp_2955_;
}
else
{
lean_inc(v_buckets_2954_);
lean_dec(v_constraints_2945_);
v___x_2956_ = lean_box(0);
v_isShared_2957_ = v_isSharedCheck_2976_;
goto v_resetjp_2955_;
}
v_resetjp_2955_:
{
lean_object* v___x_2958_; lean_object* v_sign_2959_; lean_object* v___x_2961_; 
lean_inc_n(v___y_2943_, 2);
v___x_2958_ = l_Lean_Omega_IntList_get(v_c_2941_, v___y_2943_);
v_sign_2959_ = l_Int_sign(v___x_2958_);
lean_dec(v___x_2958_);
lean_inc(v_sign_2959_);
if (v_isShared_2957_ == 0)
{
lean_ctor_set(v___x_2956_, 1, v_sign_2959_);
lean_ctor_set(v___x_2956_, 0, v___y_2943_);
v___x_2961_ = v___x_2956_;
goto v_reusejp_2960_;
}
else
{
lean_object* v_reuseFailAlloc_2975_; 
v_reuseFailAlloc_2975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2975_, 0, v___y_2943_);
lean_ctor_set(v_reuseFailAlloc_2975_, 1, v_sign_2959_);
v___x_2961_ = v_reuseFailAlloc_2975_;
goto v_reusejp_2960_;
}
v_reusejp_2960_:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; uint8_t v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v_init_2968_; 
lean_inc(v_val_2951_);
v___x_2962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2962_, 0, v_val_2951_);
lean_ctor_set(v___x_2962_, 1, v___x_2961_);
v___x_2963_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
lean_ctor_set(v___x_2963_, 1, v_eliminations_2946_);
v___x_2964_ = 1;
v___x_2965_ = lean_box(0);
v___x_2966_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3);
if (v_isShared_2950_ == 0)
{
lean_ctor_set(v___x_2949_, 6, v___x_2966_);
lean_ctor_set(v___x_2949_, 5, v___x_2965_);
lean_ctor_set(v___x_2949_, 4, v___x_2963_);
lean_ctor_set(v___x_2949_, 3, v___x_2953_);
lean_ctor_set(v___x_2949_, 2, v___x_2953_);
lean_ctor_set(v___x_2949_, 1, v___x_2952_);
v_init_2968_ = v___x_2949_;
goto v_reusejp_2967_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v_assumptions_2944_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v___x_2952_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v___x_2953_);
lean_ctor_set(v_reuseFailAlloc_2974_, 3, v___x_2953_);
lean_ctor_set(v_reuseFailAlloc_2974_, 4, v___x_2963_);
lean_ctor_set(v_reuseFailAlloc_2974_, 5, v___x_2965_);
lean_ctor_set(v_reuseFailAlloc_2974_, 6, v___x_2966_);
v_init_2968_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2967_;
}
v_reusejp_2967_:
{
lean_object* v___x_2969_; uint8_t v___x_2970_; 
lean_ctor_set_uint8(v_init_2968_, sizeof(void*)*7, v___x_2964_);
v___x_2969_ = lean_array_get_size(v_buckets_2954_);
v___x_2970_ = lean_nat_dec_lt(v___x_2952_, v___x_2969_);
if (v___x_2970_ == 0)
{
lean_dec(v_sign_2959_);
lean_dec_ref(v_buckets_2954_);
lean_dec(v_val_2951_);
lean_dec(v___y_2943_);
return v_init_2968_;
}
else
{
size_t v___x_2971_; size_t v___x_2972_; lean_object* v___x_2973_; 
v___x_2971_ = ((size_t)0ULL);
v___x_2972_ = lean_usize_of_nat(v___x_2969_);
v___x_2973_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(v___y_2943_, v_sign_2959_, v_val_2951_, v_buckets_2954_, v___x_2971_, v___x_2972_, v_init_2968_);
lean_dec_ref(v_buckets_2954_);
lean_dec(v_sign_2959_);
return v___x_2973_;
}
}
}
}
}
}
else
{
lean_dec(v___x_2947_);
lean_dec_ref(v_constraints_2945_);
lean_dec(v___y_2943_);
return v_p_2940_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___boxed(lean_object* v_p_2989_, lean_object* v_c_2990_){
_start:
{
lean_object* v_res_2991_; 
v_res_2991_ = l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(v_p_2989_, v_c_2990_);
lean_dec(v_c_2990_);
return v_res_2991_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(lean_object* v_msgData_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_, lean_object* v___y_2995_, lean_object* v___y_2996_){
_start:
{
lean_object* v___x_2998_; lean_object* v_env_2999_; uint8_t v___x_3000_; lean_object* v_env_3001_; lean_object* v___x_3002_; lean_object* v_toCold_3003_; lean_object* v_mctx_3004_; lean_object* v_lctx_3005_; lean_object* v_options_3006_; lean_object* v___x_3007_; lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___x_2998_ = lean_st_ref_get(v___y_2996_);
v_env_2999_ = lean_ctor_get(v___x_2998_, 0);
lean_inc_ref(v_env_2999_);
lean_dec(v___x_2998_);
v___x_3000_ = 0;
v_env_3001_ = l_Lean_Environment_setRecordingDeps(v_env_2999_, v___x_3000_);
v___x_3002_ = lean_st_ref_get(v___y_2994_);
v_toCold_3003_ = lean_ctor_get(v___y_2995_, 0);
v_mctx_3004_ = lean_ctor_get(v___x_3002_, 0);
lean_inc_ref(v_mctx_3004_);
lean_dec(v___x_3002_);
v_lctx_3005_ = lean_ctor_get(v___y_2993_, 2);
v_options_3006_ = lean_ctor_get(v_toCold_3003_, 2);
lean_inc_ref(v_options_3006_);
lean_inc_ref(v_lctx_3005_);
v___x_3007_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3007_, 0, v_env_3001_);
lean_ctor_set(v___x_3007_, 1, v_mctx_3004_);
lean_ctor_set(v___x_3007_, 2, v_lctx_3005_);
lean_ctor_set(v___x_3007_, 3, v_options_3006_);
v___x_3008_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3008_, 0, v___x_3007_);
lean_ctor_set(v___x_3008_, 1, v_msgData_2992_);
v___x_3009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3009_, 0, v___x_3008_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0___boxed(lean_object* v_msgData_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_){
_start:
{
lean_object* v_res_3016_; 
v_res_3016_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msgData_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_);
lean_dec(v___y_3014_);
lean_dec_ref(v___y_3013_);
lean_dec(v___y_3012_);
lean_dec_ref(v___y_3011_);
return v_res_3016_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(lean_object* v_msg_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_){
_start:
{
lean_object* v_ref_3023_; lean_object* v___x_3024_; lean_object* v_a_3025_; lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3033_; 
v_ref_3023_ = lean_ctor_get(v___y_3020_, 2);
v___x_3024_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_);
v_a_3025_ = lean_ctor_get(v___x_3024_, 0);
v_isSharedCheck_3033_ = !lean_is_exclusive(v___x_3024_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_3027_ = v___x_3024_;
v_isShared_3028_ = v_isSharedCheck_3033_;
goto v_resetjp_3026_;
}
else
{
lean_inc(v_a_3025_);
lean_dec(v___x_3024_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3033_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3029_; lean_object* v___x_3031_; 
lean_inc(v_ref_3023_);
v___x_3029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3029_, 0, v_ref_3023_);
lean_ctor_set(v___x_3029_, 1, v_a_3025_);
if (v_isShared_3028_ == 0)
{
lean_ctor_set_tag(v___x_3027_, 1);
lean_ctor_set(v___x_3027_, 0, v___x_3029_);
v___x_3031_ = v___x_3027_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3032_; 
v_reuseFailAlloc_3032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3032_, 0, v___x_3029_);
v___x_3031_ = v_reuseFailAlloc_3032_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
return v___x_3031_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg___boxed(lean_object* v_msg_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
lean_object* v_res_3040_; 
v_res_3040_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v_msg_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
return v_res_3040_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1(void){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__0));
v___x_3043_ = l_Lean_stringToMessageData(v___x_3042_);
return v___x_3043_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3(void){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3045_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__2));
v___x_3046_ = l_Lean_stringToMessageData(v___x_3045_);
return v___x_3046_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5(void){
_start:
{
lean_object* v___x_3048_; lean_object* v___x_3049_; 
v___x_3048_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__4));
v___x_3049_ = l_Lean_stringToMessageData(v___x_3048_);
return v___x_3049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(lean_object* v_p_3050_, lean_object* v_c_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_, uint8_t v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_, lean_object* v_a_3058_, lean_object* v_a_3059_, lean_object* v_a_3060_){
_start:
{
lean_object* v_constraints_3062_; lean_object* v___x_3063_; 
v_constraints_3062_ = lean_ctor_get(v_p_3050_, 2);
v___x_3063_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_3062_, v_c_3051_);
if (lean_obj_tag(v___x_3063_) == 1)
{
lean_object* v_val_3064_; lean_object* v___x_3066_; uint8_t v_isShared_3067_; uint8_t v_isSharedCheck_3163_; 
v_val_3064_ = lean_ctor_get(v___x_3063_, 0);
v_isSharedCheck_3163_ = !lean_is_exclusive(v___x_3063_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_3066_ = v___x_3063_;
v_isShared_3067_ = v_isSharedCheck_3163_;
goto v_resetjp_3065_;
}
else
{
lean_inc(v_val_3064_);
lean_dec(v___x_3063_);
v___x_3066_ = lean_box(0);
v_isShared_3067_ = v_isSharedCheck_3163_;
goto v_resetjp_3065_;
}
v_resetjp_3065_:
{
lean_object* v_constraint_3068_; lean_object* v_lowerBound_3069_; 
v_constraint_3068_ = lean_ctor_get(v_val_3064_, 1);
v_lowerBound_3069_ = lean_ctor_get(v_constraint_3068_, 0);
lean_inc(v_lowerBound_3069_);
if (lean_obj_tag(v_lowerBound_3069_) == 1)
{
lean_object* v_upperBound_3070_; 
lean_del_object(v___x_3066_);
v_upperBound_3070_ = lean_ctor_get(v_constraint_3068_, 1);
lean_inc(v_upperBound_3070_);
if (lean_obj_tag(v_upperBound_3070_) == 1)
{
lean_object* v_coeffs_3071_; lean_object* v_justification_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3150_; 
v_coeffs_3071_ = lean_ctor_get(v_val_3064_, 0);
v_justification_3072_ = lean_ctor_get(v_val_3064_, 2);
v_isSharedCheck_3150_ = !lean_is_exclusive(v_val_3064_);
if (v_isSharedCheck_3150_ == 0)
{
lean_object* v_unused_3151_; 
v_unused_3151_ = lean_ctor_get(v_val_3064_, 1);
lean_dec(v_unused_3151_);
v___x_3074_ = v_val_3064_;
v_isShared_3075_ = v_isSharedCheck_3150_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_justification_3072_);
lean_inc(v_coeffs_3071_);
lean_dec(v_val_3064_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3150_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v_val_3076_; lean_object* v_val_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v_m_3080_; lean_object* v___x_3081_; 
v_val_3076_ = lean_ctor_get(v_lowerBound_3069_, 0);
lean_inc(v_val_3076_);
lean_dec_ref_known(v_lowerBound_3069_, 1);
v_val_3077_ = lean_ctor_get(v_upperBound_3070_, 0);
lean_inc(v_val_3077_);
lean_dec_ref_known(v_upperBound_3070_, 1);
lean_inc(v_c_3051_);
v___x_3078_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_c_3051_);
v___x_3079_ = lean_unsigned_to_nat(1u);
v_m_3080_ = lean_nat_add(v___x_3078_, v___x_3079_);
lean_dec(v___x_3078_);
v___x_3081_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3053_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_);
if (lean_ptr_tag(v___x_3081_) == 0)
{
lean_object* v_a_3082_; lean_object* v___x_3083_; lean_object* v___x_3084_; lean_object* v_nil_3085_; lean_object* v_cons_3086_; lean_object* v___x_3087_; lean_object* v___x_3088_; lean_object* v___x_3089_; 
v_a_3082_ = lean_ctor_get(v___x_3081_, 0);
lean_inc(v_a_3082_);
lean_dec_ref_known(v___x_3081_, 1);
v___x_3083_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19);
lean_inc(v_m_3080_);
v___x_3084_ = l_Lean_mkNatLit(v_m_3080_);
v_nil_3085_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3086_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3087_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3085_, v_cons_3086_, v_c_3051_);
lean_dec(v_c_3051_);
v___x_3088_ = l_Lean_mkApp3(v___x_3083_, v___x_3084_, v___x_3087_, v_a_3082_);
v___x_3089_ = l_Lean_Elab_Tactic_Omega_lookup(v___x_3088_, v_a_3052_, v_a_3053_, v_a_3054_, v_a_3055_, v_a_3056_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_);
if (lean_ptr_tag(v___x_3089_) == 0)
{
lean_object* v_a_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3133_; 
v_a_3090_ = lean_ctor_get(v___x_3089_, 0);
v_isSharedCheck_3133_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3133_ == 0)
{
v___x_3092_ = v___x_3089_;
v_isShared_3093_ = v_isSharedCheck_3133_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_a_3090_);
lean_dec(v___x_3089_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3133_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v_fst_3094_; lean_object* v_snd_3095_; uint8_t v___x_3108_; 
v_fst_3094_ = lean_ctor_get(v_a_3090_, 0);
lean_inc(v_fst_3094_);
v_snd_3095_ = lean_ctor_get(v_a_3090_, 1);
lean_inc(v_snd_3095_);
lean_dec(v_a_3090_);
v___x_3108_ = lean_int_dec_eq(v_val_3077_, v_val_3076_);
lean_dec(v_val_3077_);
if (v___x_3108_ == 0)
{
lean_object* v___x_3109_; lean_object* v___x_3110_; 
lean_dec(v_snd_3095_);
lean_dec(v_fst_3094_);
lean_del_object(v___x_3092_);
lean_dec(v_m_3080_);
lean_dec(v_val_3076_);
lean_del_object(v___x_3074_);
lean_dec_ref(v_justification_3072_);
lean_dec(v_coeffs_3071_);
lean_dec_ref(v_p_3050_);
v___x_3109_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1);
v___x_3110_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3109_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_);
return v___x_3110_;
}
else
{
if (!lean_is_scalar(v_snd_3095_))
{
lean_object* v_val_3121_; uint8_t v___x_3122_; 
v_val_3121_ = lean_ctor_get(v_snd_3095_, 0);
lean_inc(v_val_3121_);
lean_dec_ref_known(v_snd_3095_, 1);
v___x_3122_ = l_List_isEmpty___redArg(v_val_3121_);
lean_dec(v_val_3121_);
if (v___x_3122_ == 0)
{
lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v_a_3125_; lean_object* v___x_3127_; uint8_t v_isShared_3128_; uint8_t v_isSharedCheck_3132_; 
lean_dec(v_fst_3094_);
lean_del_object(v___x_3092_);
lean_dec(v_m_3080_);
lean_dec(v_val_3076_);
lean_del_object(v___x_3074_);
lean_dec_ref(v_justification_3072_);
lean_dec(v_coeffs_3071_);
lean_dec_ref(v_p_3050_);
v___x_3123_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5);
v___x_3124_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3123_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_);
v_a_3125_ = lean_ctor_get(v___x_3124_, 0);
v_isSharedCheck_3132_ = !lean_is_exclusive(v___x_3124_);
if (v_isSharedCheck_3132_ == 0)
{
v___x_3127_ = v___x_3124_;
v_isShared_3128_ = v_isSharedCheck_3132_;
goto v_resetjp_3126_;
}
else
{
lean_inc(v_a_3125_);
lean_dec(v___x_3124_);
v___x_3127_ = lean_box(0);
v_isShared_3128_ = v_isSharedCheck_3132_;
goto v_resetjp_3126_;
}
v_resetjp_3126_:
{
lean_object* v___x_3130_; 
if (v_isShared_3128_ == 0)
{
v___x_3130_ = v___x_3127_;
goto v_reusejp_3129_;
}
else
{
lean_object* v_reuseFailAlloc_3131_; 
v_reuseFailAlloc_3131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3131_, 0, v_a_3125_);
v___x_3130_ = v_reuseFailAlloc_3131_;
goto v_reusejp_3129_;
}
v_reusejp_3129_:
{
return v___x_3130_;
}
}
}
else
{
goto v___jp_3096_;
}
}
else
{
lean_object* v___x_3111_; lean_object* v___x_3112_; lean_object* v_a_3113_; lean_object* v___x_3115_; uint8_t v_isShared_3116_; uint8_t v_isSharedCheck_3120_; 
lean_dec(v_fst_3094_);
lean_del_object(v___x_3092_);
lean_dec(v_m_3080_);
lean_dec(v_val_3076_);
lean_del_object(v___x_3074_);
lean_dec_ref(v_justification_3072_);
lean_dec(v_coeffs_3071_);
lean_dec_ref(v_p_3050_);
v___x_3111_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3);
v___x_3112_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3111_, v_a_3057_, v_a_3058_, v_a_3059_, v_a_3060_);
v_a_3113_ = lean_ctor_get(v___x_3112_, 0);
v_isSharedCheck_3120_ = !lean_is_exclusive(v___x_3112_);
if (v_isSharedCheck_3120_ == 0)
{
v___x_3115_ = v___x_3112_;
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
else
{
lean_inc(v_a_3113_);
lean_dec(v___x_3112_);
v___x_3115_ = lean_box(0);
v_isShared_3116_ = v_isSharedCheck_3120_;
goto v_resetjp_3114_;
}
v_resetjp_3114_:
{
lean_object* v___x_3118_; 
if (v_isShared_3116_ == 0)
{
v___x_3118_ = v___x_3115_;
goto v_reusejp_3117_;
}
else
{
lean_object* v_reuseFailAlloc_3119_; 
v_reuseFailAlloc_3119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3119_, 0, v_a_3113_);
v___x_3118_ = v_reuseFailAlloc_3119_;
goto v_reusejp_3117_;
}
v_reusejp_3117_:
{
return v___x_3118_;
}
}
}
}
v___jp_3096_:
{
lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3102_; 
lean_inc(v_coeffs_3071_);
lean_inc_n(v_m_3080_, 2);
v___x_3097_ = l_Lean_Omega_bmod__coeffs(v_m_3080_, v_fst_3094_, v_coeffs_3071_);
v___x_3098_ = l_Int_bmod(v_val_3076_, v_m_3080_);
v___x_3099_ = l_Lean_Omega_Constraint_exact(v___x_3098_);
v___x_3100_ = lean_alloc_ctor(4, 5, 0);
lean_ctor_set(v___x_3100_, 0, v_m_3080_);
lean_ctor_set(v___x_3100_, 1, v_val_3076_);
lean_ctor_set(v___x_3100_, 2, v_fst_3094_);
lean_ctor_set(v___x_3100_, 3, v_coeffs_3071_);
lean_ctor_set(v___x_3100_, 4, v_justification_3072_);
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 2, v___x_3100_);
lean_ctor_set(v___x_3074_, 1, v___x_3099_);
lean_ctor_set(v___x_3074_, 0, v___x_3097_);
v___x_3102_ = v___x_3074_;
goto v_reusejp_3101_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3097_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v___x_3099_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v___x_3100_);
v___x_3102_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3101_;
}
v_reusejp_3101_:
{
lean_object* v___x_3103_; lean_object* v___x_3105_; 
v___x_3103_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_3050_, v___x_3102_);
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 0, v___x_3103_);
v___x_3105_ = v___x_3092_;
goto v_reusejp_3104_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3103_);
v___x_3105_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3104_;
}
v_reusejp_3104_:
{
return v___x_3105_;
}
}
}
}
}
else
{
lean_object* v_a_3134_; lean_object* v___x_3136_; uint8_t v_isShared_3137_; uint8_t v_isSharedCheck_3141_; 
lean_dec(v_m_3080_);
lean_dec(v_val_3077_);
lean_dec(v_val_3076_);
lean_del_object(v___x_3074_);
lean_dec_ref(v_justification_3072_);
lean_dec(v_coeffs_3071_);
lean_dec_ref(v_p_3050_);
v_a_3134_ = lean_ctor_get(v___x_3089_, 0);
v_isSharedCheck_3141_ = !lean_is_exclusive(v___x_3089_);
if (v_isSharedCheck_3141_ == 0)
{
v___x_3136_ = v___x_3089_;
v_isShared_3137_ = v_isSharedCheck_3141_;
goto v_resetjp_3135_;
}
else
{
lean_inc(v_a_3134_);
lean_dec(v___x_3089_);
v___x_3136_ = lean_box(0);
v_isShared_3137_ = v_isSharedCheck_3141_;
goto v_resetjp_3135_;
}
v_resetjp_3135_:
{
lean_object* v___x_3139_; 
if (v_isShared_3137_ == 0)
{
v___x_3139_ = v___x_3136_;
goto v_reusejp_3138_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_a_3134_);
v___x_3139_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3138_;
}
v_reusejp_3138_:
{
return v___x_3139_;
}
}
}
}
else
{
lean_object* v_a_3142_; lean_object* v___x_3144_; uint8_t v_isShared_3145_; uint8_t v_isSharedCheck_3149_; 
lean_dec(v_m_3080_);
lean_dec(v_val_3077_);
lean_dec(v_val_3076_);
lean_del_object(v___x_3074_);
lean_dec_ref(v_justification_3072_);
lean_dec(v_coeffs_3071_);
lean_dec(v_c_3051_);
lean_dec_ref(v_p_3050_);
v_a_3142_ = lean_ctor_get(v___x_3081_, 0);
v_isSharedCheck_3149_ = !lean_is_exclusive(v___x_3081_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_3144_ = v___x_3081_;
v_isShared_3145_ = v_isSharedCheck_3149_;
goto v_resetjp_3143_;
}
else
{
lean_inc(v_a_3142_);
lean_dec(v___x_3081_);
v___x_3144_ = lean_box(0);
v_isShared_3145_ = v_isSharedCheck_3149_;
goto v_resetjp_3143_;
}
v_resetjp_3143_:
{
lean_object* v___x_3147_; 
if (v_isShared_3145_ == 0)
{
v___x_3147_ = v___x_3144_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3148_; 
v_reuseFailAlloc_3148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3148_, 0, v_a_3142_);
v___x_3147_ = v_reuseFailAlloc_3148_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
return v___x_3147_;
}
}
}
}
}
else
{
lean_object* v___x_3153_; uint8_t v_isShared_3154_; uint8_t v_isSharedCheck_3158_; 
lean_dec(v_upperBound_3070_);
lean_dec(v_val_3064_);
lean_dec(v_c_3051_);
v_isSharedCheck_3158_ = !lean_is_exclusive(v_lowerBound_3069_);
if (v_isSharedCheck_3158_ == 0)
{
lean_object* v_unused_3159_; 
v_unused_3159_ = lean_ctor_get(v_lowerBound_3069_, 0);
lean_dec(v_unused_3159_);
v___x_3153_ = v_lowerBound_3069_;
v_isShared_3154_ = v_isSharedCheck_3158_;
goto v_resetjp_3152_;
}
else
{
lean_dec(v_lowerBound_3069_);
v___x_3153_ = lean_box(0);
v_isShared_3154_ = v_isSharedCheck_3158_;
goto v_resetjp_3152_;
}
v_resetjp_3152_:
{
lean_object* v___x_3156_; 
if (v_isShared_3154_ == 0)
{
lean_ctor_set_tag(v___x_3153_, 0);
lean_ctor_set(v___x_3153_, 0, v_p_3050_);
v___x_3156_ = v___x_3153_;
goto v_reusejp_3155_;
}
else
{
lean_object* v_reuseFailAlloc_3157_; 
v_reuseFailAlloc_3157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3157_, 0, v_p_3050_);
v___x_3156_ = v_reuseFailAlloc_3157_;
goto v_reusejp_3155_;
}
v_reusejp_3155_:
{
return v___x_3156_;
}
}
}
}
else
{
lean_object* v___x_3161_; 
lean_dec(v_lowerBound_3069_);
lean_dec(v_val_3064_);
lean_dec(v_c_3051_);
if (v_isShared_3067_ == 0)
{
lean_ctor_set_tag(v___x_3066_, 0);
lean_ctor_set(v___x_3066_, 0, v_p_3050_);
v___x_3161_ = v___x_3066_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_p_3050_);
v___x_3161_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
return v___x_3161_;
}
}
}
}
else
{
lean_object* v___x_3164_; 
lean_dec(v___x_3063_);
lean_dec(v_c_3051_);
v___x_3164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3164_, 0, v_p_3050_);
return v___x_3164_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___boxed(lean_object* v_p_3165_, lean_object* v_c_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_){
_start:
{
uint8_t v_a_boxed_3177_; lean_object* v_res_3178_; 
v_a_boxed_3177_ = lean_unbox(v_a_3170_);
v_res_3178_ = l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(v_p_3165_, v_c_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_boxed_3177_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
lean_dec(v_a_3175_);
lean_dec_ref(v_a_3174_);
lean_dec(v_a_3173_);
lean_dec_ref(v_a_3172_);
lean_dec(v_a_3171_);
lean_dec_ref(v_a_3169_);
lean_dec(v_a_3168_);
lean_dec(v_a_3167_);
return v_res_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(lean_object* v_00_u03b1_3179_, lean_object* v_msg_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, uint8_t v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v_msg_3180_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___boxed(lean_object* v_00_u03b1_3192_, lean_object* v_msg_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_, lean_object* v___y_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_){
_start:
{
uint8_t v___y_7774__boxed_3204_; lean_object* v_res_3205_; 
v___y_7774__boxed_3204_ = lean_unbox(v___y_3197_);
v_res_3205_ = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(v_00_u03b1_3192_, v_msg_3193_, v___y_3194_, v___y_3195_, v___y_3196_, v___y_7774__boxed_3204_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_, v___y_3202_);
lean_dec(v___y_3202_);
lean_dec_ref(v___y_3201_);
lean_dec(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3198_);
lean_dec_ref(v___y_3196_);
lean_dec(v___y_3195_);
lean_dec(v___y_3194_);
return v_res_3205_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality(lean_object* v_p_3206_, lean_object* v_c_3207_, lean_object* v_m_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, uint8_t v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_){
_start:
{
lean_object* v___x_3219_; uint8_t v___x_3220_; 
v___x_3219_ = lean_unsigned_to_nat(1u);
v___x_3220_ = lean_nat_dec_eq(v_m_3208_, v___x_3219_);
if (v___x_3220_ == 0)
{
lean_object* v___x_3221_; 
v___x_3221_ = l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(v_p_3206_, v_c_3207_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_);
return v___x_3221_;
}
else
{
lean_object* v___x_3222_; lean_object* v___x_3223_; 
v___x_3222_ = l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(v_p_3206_, v_c_3207_);
lean_dec(v_c_3207_);
v___x_3223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3223_, 0, v___x_3222_);
return v___x_3223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality___boxed(lean_object* v_p_3224_, lean_object* v_c_3225_, lean_object* v_m_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
uint8_t v_a_boxed_3237_; lean_object* v_res_3238_; 
v_a_boxed_3237_ = lean_unbox(v_a_3230_);
v_res_3238_ = l_Lean_Elab_Tactic_Omega_Problem_solveEquality(v_p_3224_, v_c_3225_, v_m_3226_, v_a_3227_, v_a_3228_, v_a_3229_, v_a_boxed_3237_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_);
lean_dec(v_a_3235_);
lean_dec_ref(v_a_3234_);
lean_dec(v_a_3233_);
lean_dec_ref(v_a_3232_);
lean_dec(v_a_3231_);
lean_dec_ref(v_a_3229_);
lean_dec(v_a_3228_);
lean_dec(v_a_3227_);
lean_dec(v_m_3226_);
return v_res_3238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(lean_object* v_p_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, uint8_t v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_, lean_object* v_a_3248_){
_start:
{
uint8_t v_possible_3250_; 
v_possible_3250_ = lean_ctor_get_uint8(v_p_3239_, sizeof(void*)*7);
if (v_possible_3250_ == 0)
{
lean_object* v___x_3251_; 
v___x_3251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3251_, 0, v_p_3239_);
return v___x_3251_;
}
else
{
lean_object* v___x_3252_; 
v___x_3252_ = l_Lean_Elab_Tactic_Omega_Problem_selectEquality(v_p_3239_);
if (!lean_is_scalar(v___x_3252_))
{
lean_object* v_val_3254_; lean_object* v_fst_3255_; lean_object* v_snd_3256_; lean_object* v___x_3257_; 
v_val_3254_ = lean_ctor_get(v___x_3252_, 0);
lean_inc(v_val_3254_);
lean_dec_ref_known(v___x_3252_, 1);
v_fst_3255_ = lean_ctor_get(v_val_3254_, 0);
lean_inc(v_fst_3255_);
v_snd_3256_ = lean_ctor_get(v_val_3254_, 1);
lean_inc(v_snd_3256_);
lean_dec(v_val_3254_);
v___x_3257_ = l_Lean_Elab_Tactic_Omega_Problem_solveEquality(v_p_3239_, v_fst_3255_, v_snd_3256_, v_a_3240_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_, v_a_3247_, v_a_3248_);
lean_dec(v_snd_3256_);
if (lean_ptr_tag(v___x_3257_) == 0)
{
lean_object* v_a_3258_; 
v_a_3258_ = lean_ctor_get(v___x_3257_, 0);
lean_inc(v_a_3258_);
lean_dec_ref_known(v___x_3257_, 1);
v_p_3239_ = v_a_3258_;
goto _start;
}
else
{
return v___x_3257_;
}
}
else
{
lean_object* v___x_3253_; 
v___x_3253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3253_, 0, v_p_3239_);
return v___x_3253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEqualities___boxed(lean_object* v_p_3260_, lean_object* v_a_3261_, lean_object* v_a_3262_, lean_object* v_a_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_){
_start:
{
uint8_t v_a_boxed_3271_; lean_object* v_res_3272_; 
v_a_boxed_3271_ = lean_unbox(v_a_3264_);
v_res_3272_ = l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(v_p_3260_, v_a_3261_, v_a_3262_, v_a_3263_, v_a_boxed_3271_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_);
lean_dec(v_a_3269_);
lean_dec_ref(v_a_3268_);
lean_dec(v_a_3267_);
lean_dec_ref(v_a_3266_);
lean_dec(v_a_3265_);
lean_dec_ref(v_a_3263_);
lean_dec(v_a_3262_);
lean_dec(v_a_3261_);
return v_res_3272_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2(void){
_start:
{
lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; 
v___x_3279_ = lean_box(0);
v___x_3280_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1));
v___x_3281_ = l_Lean_Expr_const___override(v___x_3280_, v___x_3279_);
return v___x_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(lean_object* v_c_3282_, lean_object* v_x_3283_, lean_object* v_p_3284_, lean_object* v_a_3285_, lean_object* v_a_3286_, lean_object* v_a_3287_, uint8_t v_a_3288_, lean_object* v_a_3289_, lean_object* v_a_3290_, lean_object* v_a_3291_, lean_object* v_a_3292_, lean_object* v_a_3293_){
_start:
{
lean_object* v___x_3295_; 
v___x_3295_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3286_, v_a_3290_, v_a_3291_, v_a_3292_, v_a_3293_);
if (lean_ptr_tag(v___x_3295_) == 0)
{
lean_object* v_a_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; 
v_a_3296_ = lean_ctor_get(v___x_3295_, 0);
lean_inc(v_a_3296_);
lean_dec_ref_known(v___x_3295_, 1);
v___x_3297_ = lean_box(v_a_3288_);
lean_inc(v_a_3293_);
lean_inc_ref(v_a_3292_);
lean_inc(v_a_3291_);
lean_inc_ref(v_a_3290_);
lean_inc(v_a_3289_);
lean_inc_ref(v_a_3287_);
lean_inc(v_a_3286_);
lean_inc(v_a_3285_);
v___x_3298_ = lean_apply_10(v_p_3284_, v_a_3285_, v_a_3286_, v_a_3287_, v___x_3297_, v_a_3289_, v_a_3290_, v_a_3291_, v_a_3292_, v_a_3293_, lean_box(0));
if (lean_ptr_tag(v___x_3298_) == 0)
{
lean_object* v_a_3299_; lean_object* v___x_3301_; uint8_t v_isShared_3302_; uint8_t v_isSharedCheck_3324_; 
v_a_3299_ = lean_ctor_get(v___x_3298_, 0);
v_isSharedCheck_3324_ = !lean_is_exclusive(v___x_3298_);
if (v_isSharedCheck_3324_ == 0)
{
v___x_3301_ = v___x_3298_;
v_isShared_3302_ = v_isSharedCheck_3324_;
goto v_resetjp_3300_;
}
else
{
lean_inc(v_a_3299_);
lean_dec(v___x_3298_);
v___x_3301_ = lean_box(0);
v_isShared_3302_ = v_isSharedCheck_3324_;
goto v_resetjp_3300_;
}
v_resetjp_3300_:
{
lean_object* v___x_3303_; lean_object* v___y_3305_; lean_object* v___x_3313_; uint8_t v___x_3314_; 
v___x_3303_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2);
v___x_3313_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3314_ = lean_int_dec_le(v___x_3313_, v_c_3282_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; 
v___x_3315_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_3316_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_3317_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_3318_ = lean_int_neg(v_c_3282_);
v___x_3319_ = l_Int_toNat(v___x_3318_);
lean_dec(v___x_3318_);
v___x_3320_ = l_Lean_instToExprInt_mkNat(v___x_3319_);
v___x_3321_ = l_Lean_mkApp3(v___x_3315_, v___x_3316_, v___x_3317_, v___x_3320_);
v___y_3305_ = v___x_3321_;
goto v___jp_3304_;
}
else
{
lean_object* v___x_3322_; lean_object* v___x_3323_; 
v___x_3322_ = l_Int_toNat(v_c_3282_);
v___x_3323_ = l_Lean_instToExprInt_mkNat(v___x_3322_);
v___y_3305_ = v___x_3323_;
goto v___jp_3304_;
}
v___jp_3304_:
{
lean_object* v_nil_3306_; lean_object* v_cons_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___x_3311_; 
v_nil_3306_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3307_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3308_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3306_, v_cons_3307_, v_x_3283_);
v___x_3309_ = l_Lean_mkApp4(v___x_3303_, v___y_3305_, v___x_3308_, v_a_3296_, v_a_3299_);
if (v_isShared_3302_ == 0)
{
lean_ctor_set(v___x_3301_, 0, v___x_3309_);
v___x_3311_ = v___x_3301_;
goto v_reusejp_3310_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v___x_3309_);
v___x_3311_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3310_;
}
v_reusejp_3310_:
{
return v___x_3311_;
}
}
}
}
else
{
lean_dec(v_a_3296_);
return v___x_3298_;
}
}
else
{
lean_dec_ref(v_p_3284_);
return v___x_3295_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___boxed(lean_object* v_c_3325_, lean_object* v_x_3326_, lean_object* v_p_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_){
_start:
{
uint8_t v_a_boxed_3338_; lean_object* v_res_3339_; 
v_a_boxed_3338_ = lean_unbox(v_a_3331_);
v_res_3339_ = l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(v_c_3325_, v_x_3326_, v_p_3327_, v_a_3328_, v_a_3329_, v_a_3330_, v_a_boxed_3338_, v_a_3332_, v_a_3333_, v_a_3334_, v_a_3335_, v_a_3336_);
lean_dec(v_a_3336_);
lean_dec_ref(v_a_3335_);
lean_dec(v_a_3334_);
lean_dec_ref(v_a_3333_);
lean_dec(v_a_3332_);
lean_dec_ref(v_a_3330_);
lean_dec(v_a_3329_);
lean_dec(v_a_3328_);
lean_dec(v_x_3326_);
lean_dec(v_c_3325_);
return v_res_3339_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2(void){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
v___x_3346_ = lean_box(0);
v___x_3347_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1));
v___x_3348_ = l_Lean_Expr_const___override(v___x_3347_, v___x_3346_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(lean_object* v_c_3349_, lean_object* v_x_3350_, lean_object* v_p_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, uint8_t v_a_3355_, lean_object* v_a_3356_, lean_object* v_a_3357_, lean_object* v_a_3358_, lean_object* v_a_3359_, lean_object* v_a_3360_){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3353_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_);
if (lean_ptr_tag(v___x_3362_) == 0)
{
lean_object* v_a_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
v_a_3363_ = lean_ctor_get(v___x_3362_, 0);
lean_inc(v_a_3363_);
lean_dec_ref_known(v___x_3362_, 1);
v___x_3364_ = lean_box(v_a_3355_);
lean_inc(v_a_3360_);
lean_inc_ref(v_a_3359_);
lean_inc(v_a_3358_);
lean_inc_ref(v_a_3357_);
lean_inc(v_a_3356_);
lean_inc_ref(v_a_3354_);
lean_inc(v_a_3353_);
lean_inc(v_a_3352_);
v___x_3365_ = lean_apply_10(v_p_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v___x_3364_, v_a_3356_, v_a_3357_, v_a_3358_, v_a_3359_, v_a_3360_, lean_box(0));
if (lean_ptr_tag(v___x_3365_) == 0)
{
lean_object* v_a_3366_; lean_object* v___x_3368_; uint8_t v_isShared_3369_; uint8_t v_isSharedCheck_3391_; 
v_a_3366_ = lean_ctor_get(v___x_3365_, 0);
v_isSharedCheck_3391_ = !lean_is_exclusive(v___x_3365_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3368_ = v___x_3365_;
v_isShared_3369_ = v_isSharedCheck_3391_;
goto v_resetjp_3367_;
}
else
{
lean_inc(v_a_3366_);
lean_dec(v___x_3365_);
v___x_3368_ = lean_box(0);
v_isShared_3369_ = v_isSharedCheck_3391_;
goto v_resetjp_3367_;
}
v_resetjp_3367_:
{
lean_object* v___x_3370_; lean_object* v___y_3372_; lean_object* v___x_3380_; uint8_t v___x_3381_; 
v___x_3370_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2);
v___x_3380_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3381_ = lean_int_dec_le(v___x_3380_, v_c_3349_);
if (v___x_3381_ == 0)
{
lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; 
v___x_3382_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_3383_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_3384_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_3385_ = lean_int_neg(v_c_3349_);
v___x_3386_ = l_Int_toNat(v___x_3385_);
lean_dec(v___x_3385_);
v___x_3387_ = l_Lean_instToExprInt_mkNat(v___x_3386_);
v___x_3388_ = l_Lean_mkApp3(v___x_3382_, v___x_3383_, v___x_3384_, v___x_3387_);
v___y_3372_ = v___x_3388_;
goto v___jp_3371_;
}
else
{
lean_object* v___x_3389_; lean_object* v___x_3390_; 
v___x_3389_ = l_Int_toNat(v_c_3349_);
v___x_3390_ = l_Lean_instToExprInt_mkNat(v___x_3389_);
v___y_3372_ = v___x_3390_;
goto v___jp_3371_;
}
v___jp_3371_:
{
lean_object* v_nil_3373_; lean_object* v_cons_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3378_; 
v_nil_3373_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3374_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3375_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3373_, v_cons_3374_, v_x_3350_);
v___x_3376_ = l_Lean_mkApp4(v___x_3370_, v___y_3372_, v___x_3375_, v_a_3363_, v_a_3366_);
if (v_isShared_3369_ == 0)
{
lean_ctor_set(v___x_3368_, 0, v___x_3376_);
v___x_3378_ = v___x_3368_;
goto v_reusejp_3377_;
}
else
{
lean_object* v_reuseFailAlloc_3379_; 
v_reuseFailAlloc_3379_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3379_, 0, v___x_3376_);
v___x_3378_ = v_reuseFailAlloc_3379_;
goto v_reusejp_3377_;
}
v_reusejp_3377_:
{
return v___x_3378_;
}
}
}
}
else
{
lean_dec(v_a_3363_);
return v___x_3365_;
}
}
else
{
lean_dec_ref(v_p_3351_);
return v___x_3362_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed(lean_object* v_c_3392_, lean_object* v_x_3393_, lean_object* v_p_3394_, lean_object* v_a_3395_, lean_object* v_a_3396_, lean_object* v_a_3397_, lean_object* v_a_3398_, lean_object* v_a_3399_, lean_object* v_a_3400_, lean_object* v_a_3401_, lean_object* v_a_3402_, lean_object* v_a_3403_, lean_object* v_a_3404_){
_start:
{
uint8_t v_a_boxed_3405_; lean_object* v_res_3406_; 
v_a_boxed_3405_ = lean_unbox(v_a_3398_);
v_res_3406_ = l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(v_c_3392_, v_x_3393_, v_p_3394_, v_a_3395_, v_a_3396_, v_a_3397_, v_a_boxed_3405_, v_a_3399_, v_a_3400_, v_a_3401_, v_a_3402_, v_a_3403_);
lean_dec(v_a_3403_);
lean_dec_ref(v_a_3402_);
lean_dec(v_a_3401_);
lean_dec_ref(v_a_3400_);
lean_dec(v_a_3399_);
lean_dec_ref(v_a_3397_);
lean_dec(v_a_3396_);
lean_dec(v_a_3395_);
lean_dec(v_x_3393_);
lean_dec(v_c_3392_);
return v_res_3406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(lean_object* v_prf_x3f_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, uint8_t v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
if (!lean_is_scalar(v_prf_x3f_3407_))
{
lean_object* v_val_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v_val_3425_ = lean_ctor_get(v_prf_x3f_3407_, 0);
lean_inc(v_val_3425_);
lean_dec_ref_known(v_prf_x3f_3407_, 1);
v___x_3426_ = lean_box(v___y_3411_);
lean_inc(v___y_3416_);
lean_inc_ref(v___y_3415_);
lean_inc(v___y_3414_);
lean_inc_ref(v___y_3413_);
lean_inc(v___y_3412_);
lean_inc_ref(v___y_3410_);
lean_inc(v___y_3409_);
lean_inc(v___y_3408_);
v___x_3427_ = lean_apply_10(v_val_3425_, v___y_3408_, v___y_3409_, v___y_3410_, v___x_3426_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, lean_box(0));
return v___x_3427_;
}
else
{
lean_object* v___x_3418_; uint8_t v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
v___x_3418_ = lean_box(0);
v___x_3419_ = 0;
v___x_3420_ = lean_box(0);
v___x_3421_ = l_Lean_Meta_mkFreshExprMVar(v___x_3418_, v___x_3419_, v___x_3420_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
if (lean_ptr_tag(v___x_3421_) == 0)
{
lean_object* v_a_3422_; uint8_t v___x_3423_; lean_object* v___x_3424_; 
v_a_3422_ = lean_ctor_get(v___x_3421_, 0);
lean_inc(v_a_3422_);
lean_dec_ref_known(v___x_3421_, 1);
v___x_3423_ = 0;
v___x_3424_ = l_Lean_Meta_mkSorry(v_a_3422_, v___x_3423_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
return v___x_3424_;
}
else
{
return v___x_3421_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed(lean_object* v_prf_x3f_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
uint8_t v___y_777__boxed_3439_; lean_object* v_res_3440_; 
v___y_777__boxed_3439_ = lean_unbox(v___y_3432_);
v_res_3440_ = l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(v_prf_x3f_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_777__boxed_3439_, v___y_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_);
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec(v___y_3433_);
lean_dec_ref(v___y_3431_);
lean_dec(v___y_3430_);
lean_dec(v___y_3429_);
return v_res_3440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality(lean_object* v_p_3441_, lean_object* v_const_3442_, lean_object* v_coeffs_3443_, lean_object* v_prf_x3f_3444_){
_start:
{
lean_object* v_assumptions_3445_; lean_object* v_numVars_3446_; lean_object* v_constraints_3447_; lean_object* v_equalities_3448_; lean_object* v_eliminations_3449_; uint8_t v_possible_3450_; lean_object* v_proveFalse_x3f_3451_; lean_object* v_explanation_x3f_3452_; lean_object* v_prf_3453_; lean_object* v_i_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v_p_x27_3457_; lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v_f_3463_; lean_object* v_f_3464_; lean_object* v_f_3465_; lean_object* v___x_3466_; 
v_assumptions_3445_ = lean_ctor_get(v_p_3441_, 0);
v_numVars_3446_ = lean_ctor_get(v_p_3441_, 1);
v_constraints_3447_ = lean_ctor_get(v_p_3441_, 2);
v_equalities_3448_ = lean_ctor_get(v_p_3441_, 3);
v_eliminations_3449_ = lean_ctor_get(v_p_3441_, 4);
v_possible_3450_ = lean_ctor_get_uint8(v_p_3441_, sizeof(void*)*7);
v_proveFalse_x3f_3451_ = lean_ctor_get(v_p_3441_, 5);
v_explanation_x3f_3452_ = lean_ctor_get(v_p_3441_, 6);
v_prf_3453_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed), 11, 1);
lean_closure_set(v_prf_3453_, 0, v_prf_x3f_3444_);
v_i_3454_ = lean_array_get_size(v_assumptions_3445_);
lean_inc_n(v_coeffs_3443_, 2);
lean_inc(v_const_3442_);
v___x_3455_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___boxed), 13, 3);
lean_closure_set(v___x_3455_, 0, v_const_3442_);
lean_closure_set(v___x_3455_, 1, v_coeffs_3443_);
lean_closure_set(v___x_3455_, 2, v_prf_3453_);
lean_inc_ref(v_assumptions_3445_);
v___x_3456_ = lean_array_push(v_assumptions_3445_, v___x_3455_);
lean_inc_ref(v_explanation_x3f_3452_);
lean_inc(v_proveFalse_x3f_3451_);
lean_inc(v_eliminations_3449_);
lean_inc_ref(v_equalities_3448_);
lean_inc_ref(v_constraints_3447_);
lean_inc(v_numVars_3446_);
v_p_x27_3457_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_p_x27_3457_, 0, v___x_3456_);
lean_ctor_set(v_p_x27_3457_, 1, v_numVars_3446_);
lean_ctor_set(v_p_x27_3457_, 2, v_constraints_3447_);
lean_ctor_set(v_p_x27_3457_, 3, v_equalities_3448_);
lean_ctor_set(v_p_x27_3457_, 4, v_eliminations_3449_);
lean_ctor_set(v_p_x27_3457_, 5, v_proveFalse_x3f_3451_);
lean_ctor_set(v_p_x27_3457_, 6, v_explanation_x3f_3452_);
lean_ctor_set_uint8(v_p_x27_3457_, sizeof(void*)*7, v_possible_3450_);
v___x_3458_ = lean_int_neg(v_const_3442_);
lean_dec(v_const_3442_);
v___x_3459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3459_, 0, v___x_3458_);
v___x_3460_ = lean_box(0);
v___x_3461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3461_, 0, v___x_3459_);
lean_ctor_set(v___x_3461_, 1, v___x_3460_);
lean_inc_ref(v___x_3461_);
v___x_3462_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3462_, 0, v___x_3461_);
lean_ctor_set(v___x_3462_, 1, v_coeffs_3443_);
lean_ctor_set(v___x_3462_, 2, v_i_3454_);
v_f_3463_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_f_3463_, 0, v_coeffs_3443_);
lean_ctor_set(v_f_3463_, 1, v___x_3461_);
lean_ctor_set(v_f_3463_, 2, v___x_3462_);
v_f_3464_ = l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(v_p_3441_, v_f_3463_);
v_f_3465_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v_f_3464_);
v___x_3466_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_x27_3457_, v_f_3465_);
return v___x_3466_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality(lean_object* v_p_3467_, lean_object* v_const_3468_, lean_object* v_coeffs_3469_, lean_object* v_prf_x3f_3470_){
_start:
{
lean_object* v_assumptions_3471_; lean_object* v_numVars_3472_; lean_object* v_constraints_3473_; lean_object* v_equalities_3474_; lean_object* v_eliminations_3475_; uint8_t v_possible_3476_; lean_object* v_proveFalse_x3f_3477_; lean_object* v_explanation_x3f_3478_; lean_object* v_prf_3479_; lean_object* v_i_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v_p_x27_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; lean_object* v_f_3488_; lean_object* v_f_3489_; lean_object* v_f_3490_; lean_object* v___x_3491_; 
v_assumptions_3471_ = lean_ctor_get(v_p_3467_, 0);
v_numVars_3472_ = lean_ctor_get(v_p_3467_, 1);
v_constraints_3473_ = lean_ctor_get(v_p_3467_, 2);
v_equalities_3474_ = lean_ctor_get(v_p_3467_, 3);
v_eliminations_3475_ = lean_ctor_get(v_p_3467_, 4);
v_possible_3476_ = lean_ctor_get_uint8(v_p_3467_, sizeof(void*)*7);
v_proveFalse_x3f_3477_ = lean_ctor_get(v_p_3467_, 5);
v_explanation_x3f_3478_ = lean_ctor_get(v_p_3467_, 6);
v_prf_3479_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed), 11, 1);
lean_closure_set(v_prf_3479_, 0, v_prf_x3f_3470_);
v_i_3480_ = lean_array_get_size(v_assumptions_3471_);
lean_inc_n(v_coeffs_3469_, 2);
lean_inc(v_const_3468_);
v___x_3481_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed), 13, 3);
lean_closure_set(v___x_3481_, 0, v_const_3468_);
lean_closure_set(v___x_3481_, 1, v_coeffs_3469_);
lean_closure_set(v___x_3481_, 2, v_prf_3479_);
lean_inc_ref(v_assumptions_3471_);
v___x_3482_ = lean_array_push(v_assumptions_3471_, v___x_3481_);
lean_inc_ref(v_explanation_x3f_3478_);
lean_inc(v_proveFalse_x3f_3477_);
lean_inc(v_eliminations_3475_);
lean_inc_ref(v_equalities_3474_);
lean_inc_ref(v_constraints_3473_);
lean_inc(v_numVars_3472_);
v_p_x27_3483_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_p_x27_3483_, 0, v___x_3482_);
lean_ctor_set(v_p_x27_3483_, 1, v_numVars_3472_);
lean_ctor_set(v_p_x27_3483_, 2, v_constraints_3473_);
lean_ctor_set(v_p_x27_3483_, 3, v_equalities_3474_);
lean_ctor_set(v_p_x27_3483_, 4, v_eliminations_3475_);
lean_ctor_set(v_p_x27_3483_, 5, v_proveFalse_x3f_3477_);
lean_ctor_set(v_p_x27_3483_, 6, v_explanation_x3f_3478_);
lean_ctor_set_uint8(v_p_x27_3483_, sizeof(void*)*7, v_possible_3476_);
v___x_3484_ = lean_int_neg(v_const_3468_);
lean_dec(v_const_3468_);
v___x_3485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3485_, 0, v___x_3484_);
lean_inc_ref(v___x_3485_);
v___x_3486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3486_, 0, v___x_3485_);
lean_ctor_set(v___x_3486_, 1, v___x_3485_);
lean_inc_ref(v___x_3486_);
v___x_3487_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3486_);
lean_ctor_set(v___x_3487_, 1, v_coeffs_3469_);
lean_ctor_set(v___x_3487_, 2, v_i_3480_);
v_f_3488_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_f_3488_, 0, v_coeffs_3469_);
lean_ctor_set(v_f_3488_, 1, v___x_3486_);
lean_ctor_set(v_f_3488_, 2, v___x_3487_);
v_f_3489_ = l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(v_p_3467_, v_f_3488_);
v_f_3490_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v_f_3489_);
v___x_3491_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_x27_3483_, v_f_3490_);
return v___x_3491_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addInequalities_spec__0(lean_object* v_x_3492_, lean_object* v_x_3493_){
_start:
{
if (!lean_is_scalar(v_x_3493_))
{
lean_object* v_head_3494_; lean_object* v_snd_3495_; lean_object* v_tail_3496_; lean_object* v_fst_3497_; lean_object* v_fst_3498_; lean_object* v_snd_3499_; lean_object* v___x_3500_; 
v_head_3494_ = lean_ctor_get(v_x_3493_, 0);
lean_inc(v_head_3494_);
v_snd_3495_ = lean_ctor_get(v_head_3494_, 1);
lean_inc(v_snd_3495_);
v_tail_3496_ = lean_ctor_get(v_x_3493_, 1);
lean_inc(v_tail_3496_);
lean_dec_ref_known(v_x_3493_, 2);
v_fst_3497_ = lean_ctor_get(v_head_3494_, 0);
lean_inc(v_fst_3497_);
lean_dec(v_head_3494_);
v_fst_3498_ = lean_ctor_get(v_snd_3495_, 0);
lean_inc(v_fst_3498_);
v_snd_3499_ = lean_ctor_get(v_snd_3495_, 1);
lean_inc(v_snd_3499_);
lean_dec(v_snd_3495_);
v___x_3500_ = l_Lean_Elab_Tactic_Omega_Problem_addInequality(v_x_3492_, v_fst_3497_, v_fst_3498_, v_snd_3499_);
v_x_3492_ = v___x_3500_;
v_x_3493_ = v_tail_3496_;
goto _start;
}
else
{
return v_x_3492_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequalities(lean_object* v_p_3502_, lean_object* v_ineqs_3503_){
_start:
{
lean_object* v___x_3504_; 
v___x_3504_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addInequalities_spec__0(v_p_3502_, v_ineqs_3503_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addEqualities_spec__0(lean_object* v_x_3505_, lean_object* v_x_3506_){
_start:
{
if (!lean_is_scalar(v_x_3506_))
{
lean_object* v_head_3507_; lean_object* v_snd_3508_; lean_object* v_tail_3509_; lean_object* v_fst_3510_; lean_object* v_fst_3511_; lean_object* v_snd_3512_; lean_object* v___x_3513_; 
v_head_3507_ = lean_ctor_get(v_x_3506_, 0);
lean_inc(v_head_3507_);
v_snd_3508_ = lean_ctor_get(v_head_3507_, 1);
lean_inc(v_snd_3508_);
v_tail_3509_ = lean_ctor_get(v_x_3506_, 1);
lean_inc(v_tail_3509_);
lean_dec_ref_known(v_x_3506_, 2);
v_fst_3510_ = lean_ctor_get(v_head_3507_, 0);
lean_inc(v_fst_3510_);
lean_dec(v_head_3507_);
v_fst_3511_ = lean_ctor_get(v_snd_3508_, 0);
lean_inc(v_fst_3511_);
v_snd_3512_ = lean_ctor_get(v_snd_3508_, 1);
lean_inc(v_snd_3512_);
lean_dec(v_snd_3508_);
v___x_3513_ = l_Lean_Elab_Tactic_Omega_Problem_addEquality(v_x_3505_, v_fst_3510_, v_fst_3511_, v_snd_3512_);
v_x_3505_ = v___x_3513_;
v_x_3506_ = v_tail_3509_;
goto _start;
}
else
{
return v_x_3505_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEqualities(lean_object* v_p_3515_, lean_object* v_eqs_3516_){
_start:
{
lean_object* v___x_3517_; 
v___x_3517_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addEqualities_spec__0(v_p_3515_, v_eqs_3516_);
return v___x_3517_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__0(lean_object* v___x_3524_, lean_object* v_x_3525_){
_start:
{
lean_object* v_constraint_3526_; lean_object* v_coeffs_3527_; lean_object* v_lowerBound_3528_; lean_object* v_upperBound_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___y_3534_; lean_object* v___y_3535_; 
v_constraint_3526_ = lean_ctor_get(v_x_3525_, 1);
lean_inc_ref(v_constraint_3526_);
v_coeffs_3527_ = lean_ctor_get(v_x_3525_, 0);
lean_inc(v_coeffs_3527_);
lean_dec_ref(v_x_3525_);
v_lowerBound_3528_ = lean_ctor_get(v_constraint_3526_, 0);
lean_inc(v_lowerBound_3528_);
v_upperBound_3529_ = lean_ctor_get(v_constraint_3526_, 1);
lean_inc(v_upperBound_3529_);
lean_dec_ref(v_constraint_3526_);
v___x_3530_ = l_List_toString___redArg(v___x_3524_, v_coeffs_3527_);
v___x_3531_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_3532_ = lean_string_append(v___x_3530_, v___x_3531_);
if (!lean_is_scalar(v_lowerBound_3528_))
{
if (!lean_is_scalar(v_upperBound_3529_))
{
lean_object* v_val_3580_; lean_object* v_val_3581_; uint8_t v___x_3582_; 
v_val_3580_ = lean_ctor_get(v_lowerBound_3528_, 0);
lean_inc(v_val_3580_);
lean_dec_ref_known(v_lowerBound_3528_, 1);
v_val_3581_ = lean_ctor_get(v_upperBound_3529_, 0);
lean_inc(v_val_3581_);
lean_dec_ref_known(v_upperBound_3529_, 1);
v___x_3582_ = lean_int_dec_lt(v_val_3581_, v_val_3580_);
if (v___x_3582_ == 0)
{
uint8_t v___x_3583_; 
v___x_3583_ = lean_int_dec_eq(v_val_3580_, v_val_3581_);
if (v___x_3583_ == 0)
{
lean_object* v___x_3584_; lean_object* v___y_3586_; lean_object* v_intZero_3601_; uint8_t v_isNeg_3602_; 
v___x_3584_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3601_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3602_ = lean_int_dec_lt(v_val_3580_, v_intZero_3601_);
if (v_isNeg_3602_ == 0)
{
lean_object* v_a_3603_; lean_object* v___x_3604_; 
v_a_3603_ = lean_nat_abs(v_val_3580_);
lean_dec(v_val_3580_);
v___x_3604_ = l_Nat_reprFast(v_a_3603_);
lean_dec(v_a_3603_);
v___y_3586_ = v___x_3604_;
goto v___jp_3585_;
}
else
{
lean_object* v_abs_3605_; lean_object* v_one_3606_; lean_object* v_a_3607_; lean_object* v___x_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; 
v_abs_3605_ = lean_nat_abs(v_val_3580_);
lean_dec(v_val_3580_);
v_one_3606_ = lean_unsigned_to_nat(1u);
v_a_3607_ = lean_nat_sub(v_abs_3605_, v_one_3606_);
lean_dec(v_abs_3605_);
v___x_3608_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3609_ = lean_nat_add(v_a_3607_, v_one_3606_);
lean_dec(v_a_3607_);
v___x_3610_ = l_Nat_reprFast(v___x_3609_);
lean_dec(v___x_3609_);
v___x_3611_ = lean_string_append(v___x_3608_, v___x_3610_);
lean_dec_ref(v___x_3610_);
v___y_3586_ = v___x_3611_;
goto v___jp_3585_;
}
v___jp_3585_:
{
lean_object* v___x_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v_intZero_3590_; uint8_t v_isNeg_3591_; 
v___x_3587_ = lean_string_append(v___x_3584_, v___y_3586_);
lean_dec_ref(v___y_3586_);
v___x_3588_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_3589_ = lean_string_append(v___x_3587_, v___x_3588_);
v_intZero_3590_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3591_ = lean_int_dec_lt(v_val_3581_, v_intZero_3590_);
if (v_isNeg_3591_ == 0)
{
lean_object* v_a_3592_; lean_object* v___x_3593_; 
v_a_3592_ = lean_nat_abs(v_val_3581_);
lean_dec(v_val_3581_);
v___x_3593_ = l_Nat_reprFast(v_a_3592_);
lean_dec(v_a_3592_);
v___y_3534_ = v___x_3589_;
v___y_3535_ = v___x_3593_;
goto v___jp_3533_;
}
else
{
lean_object* v_abs_3594_; lean_object* v_one_3595_; lean_object* v_a_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
v_abs_3594_ = lean_nat_abs(v_val_3581_);
lean_dec(v_val_3581_);
v_one_3595_ = lean_unsigned_to_nat(1u);
v_a_3596_ = lean_nat_sub(v_abs_3594_, v_one_3595_);
lean_dec(v_abs_3594_);
v___x_3597_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3598_ = lean_nat_add(v_a_3596_, v_one_3595_);
lean_dec(v_a_3596_);
v___x_3599_ = l_Nat_reprFast(v___x_3598_);
lean_dec(v___x_3598_);
v___x_3600_ = lean_string_append(v___x_3597_, v___x_3599_);
lean_dec_ref(v___x_3599_);
v___y_3534_ = v___x_3589_;
v___y_3535_ = v___x_3600_;
goto v___jp_3533_;
}
}
}
else
{
lean_object* v___x_3612_; lean_object* v___y_3614_; lean_object* v_intZero_3619_; uint8_t v_isNeg_3620_; 
lean_dec(v_val_3581_);
v___x_3612_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_3619_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3620_ = lean_int_dec_lt(v_val_3580_, v_intZero_3619_);
if (v_isNeg_3620_ == 0)
{
lean_object* v_a_3621_; lean_object* v___x_3622_; 
v_a_3621_ = lean_nat_abs(v_val_3580_);
lean_dec(v_val_3580_);
v___x_3622_ = l_Nat_reprFast(v_a_3621_);
lean_dec(v_a_3621_);
v___y_3614_ = v___x_3622_;
goto v___jp_3613_;
}
else
{
lean_object* v_abs_3623_; lean_object* v_one_3624_; lean_object* v_a_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; 
v_abs_3623_ = lean_nat_abs(v_val_3580_);
lean_dec(v_val_3580_);
v_one_3624_ = lean_unsigned_to_nat(1u);
v_a_3625_ = lean_nat_sub(v_abs_3623_, v_one_3624_);
lean_dec(v_abs_3623_);
v___x_3626_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3627_ = lean_nat_add(v_a_3625_, v_one_3624_);
lean_dec(v_a_3625_);
v___x_3628_ = l_Nat_reprFast(v___x_3627_);
lean_dec(v___x_3627_);
v___x_3629_ = lean_string_append(v___x_3626_, v___x_3628_);
lean_dec_ref(v___x_3628_);
v___y_3614_ = v___x_3629_;
goto v___jp_3613_;
}
v___jp_3613_:
{
lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; 
v___x_3615_ = lean_string_append(v___x_3612_, v___y_3614_);
lean_dec_ref(v___y_3614_);
v___x_3616_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_3617_ = lean_string_append(v___x_3615_, v___x_3616_);
v___x_3618_ = lean_string_append(v___x_3532_, v___x_3617_);
lean_dec_ref(v___x_3617_);
return v___x_3618_;
}
}
}
else
{
lean_object* v___x_3630_; lean_object* v___x_3631_; 
lean_dec(v_val_3581_);
lean_dec(v_val_3580_);
v___x_3630_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_3631_ = lean_string_append(v___x_3532_, v___x_3630_);
return v___x_3631_;
}
}
else
{
lean_object* v_val_3561_; lean_object* v___x_3562_; lean_object* v___y_3564_; lean_object* v_intZero_3569_; uint8_t v_isNeg_3570_; 
v_val_3561_ = lean_ctor_get(v_lowerBound_3528_, 0);
lean_inc(v_val_3561_);
lean_dec_ref_known(v_lowerBound_3528_, 1);
v___x_3562_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3569_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3570_ = lean_int_dec_lt(v_val_3561_, v_intZero_3569_);
if (v_isNeg_3570_ == 0)
{
lean_object* v_a_3571_; lean_object* v___x_3572_; 
v_a_3571_ = lean_nat_abs(v_val_3561_);
lean_dec(v_val_3561_);
v___x_3572_ = l_Nat_reprFast(v_a_3571_);
lean_dec(v_a_3571_);
v___y_3564_ = v___x_3572_;
goto v___jp_3563_;
}
else
{
lean_object* v_abs_3573_; lean_object* v_one_3574_; lean_object* v_a_3575_; lean_object* v___x_3576_; lean_object* v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; 
v_abs_3573_ = lean_nat_abs(v_val_3561_);
lean_dec(v_val_3561_);
v_one_3574_ = lean_unsigned_to_nat(1u);
v_a_3575_ = lean_nat_sub(v_abs_3573_, v_one_3574_);
lean_dec(v_abs_3573_);
v___x_3576_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3577_ = lean_nat_add(v_a_3575_, v_one_3574_);
lean_dec(v_a_3575_);
v___x_3578_ = l_Nat_reprFast(v___x_3577_);
lean_dec(v___x_3577_);
v___x_3579_ = lean_string_append(v___x_3576_, v___x_3578_);
lean_dec_ref(v___x_3578_);
v___y_3564_ = v___x_3579_;
goto v___jp_3563_;
}
v___jp_3563_:
{
lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; 
v___x_3565_ = lean_string_append(v___x_3562_, v___y_3564_);
lean_dec_ref(v___y_3564_);
v___x_3566_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_3567_ = lean_string_append(v___x_3565_, v___x_3566_);
v___x_3568_ = lean_string_append(v___x_3532_, v___x_3567_);
lean_dec_ref(v___x_3567_);
return v___x_3568_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_3529_))
{
lean_object* v_val_3542_; lean_object* v___x_3543_; lean_object* v___y_3545_; lean_object* v_intZero_3550_; uint8_t v_isNeg_3551_; 
v_val_3542_ = lean_ctor_get(v_upperBound_3529_, 0);
lean_inc(v_val_3542_);
lean_dec_ref_known(v_upperBound_3529_, 1);
v___x_3543_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_3550_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3551_ = lean_int_dec_lt(v_val_3542_, v_intZero_3550_);
if (v_isNeg_3551_ == 0)
{
lean_object* v_a_3552_; lean_object* v___x_3553_; 
v_a_3552_ = lean_nat_abs(v_val_3542_);
lean_dec(v_val_3542_);
v___x_3553_ = l_Nat_reprFast(v_a_3552_);
lean_dec(v_a_3552_);
v___y_3545_ = v___x_3553_;
goto v___jp_3544_;
}
else
{
lean_object* v_abs_3554_; lean_object* v_one_3555_; lean_object* v_a_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; lean_object* v___x_3559_; lean_object* v___x_3560_; 
v_abs_3554_ = lean_nat_abs(v_val_3542_);
lean_dec(v_val_3542_);
v_one_3555_ = lean_unsigned_to_nat(1u);
v_a_3556_ = lean_nat_sub(v_abs_3554_, v_one_3555_);
lean_dec(v_abs_3554_);
v___x_3557_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3558_ = lean_nat_add(v_a_3556_, v_one_3555_);
lean_dec(v_a_3556_);
v___x_3559_ = l_Nat_reprFast(v___x_3558_);
lean_dec(v___x_3558_);
v___x_3560_ = lean_string_append(v___x_3557_, v___x_3559_);
lean_dec_ref(v___x_3559_);
v___y_3545_ = v___x_3560_;
goto v___jp_3544_;
}
v___jp_3544_:
{
lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; 
v___x_3546_ = lean_string_append(v___x_3543_, v___y_3545_);
lean_dec_ref(v___y_3545_);
v___x_3547_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3548_ = lean_string_append(v___x_3546_, v___x_3547_);
v___x_3549_ = lean_string_append(v___x_3532_, v___x_3548_);
lean_dec_ref(v___x_3548_);
return v___x_3549_;
}
}
else
{
lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3540_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_3541_ = lean_string_append(v___x_3532_, v___x_3540_);
return v___x_3541_;
}
}
v___jp_3533_:
{
lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v___x_3536_ = lean_string_append(v___y_3534_, v___y_3535_);
lean_dec_ref(v___y_3535_);
v___x_3537_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3538_ = lean_string_append(v___x_3536_, v___x_3537_);
v___x_3539_ = lean_string_append(v___x_3532_, v___x_3538_);
lean_dec_ref(v___x_3538_);
return v___x_3539_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__1(lean_object* v___x_3632_, lean_object* v_x_3633_){
_start:
{
lean_object* v_fst_3634_; lean_object* v_constraint_3635_; lean_object* v_coeffs_3636_; lean_object* v_lowerBound_3637_; lean_object* v_upperBound_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___y_3643_; lean_object* v___y_3644_; 
v_fst_3634_ = lean_ctor_get(v_x_3633_, 0);
lean_inc(v_fst_3634_);
lean_dec_ref(v_x_3633_);
v_constraint_3635_ = lean_ctor_get(v_fst_3634_, 1);
lean_inc_ref(v_constraint_3635_);
v_coeffs_3636_ = lean_ctor_get(v_fst_3634_, 0);
lean_inc(v_coeffs_3636_);
lean_dec(v_fst_3634_);
v_lowerBound_3637_ = lean_ctor_get(v_constraint_3635_, 0);
lean_inc(v_lowerBound_3637_);
v_upperBound_3638_ = lean_ctor_get(v_constraint_3635_, 1);
lean_inc(v_upperBound_3638_);
lean_dec_ref(v_constraint_3635_);
v___x_3639_ = l_List_toString___redArg(v___x_3632_, v_coeffs_3636_);
v___x_3640_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_3641_ = lean_string_append(v___x_3639_, v___x_3640_);
if (!lean_is_scalar(v_lowerBound_3637_))
{
if (!lean_is_scalar(v_upperBound_3638_))
{
lean_object* v_val_3689_; lean_object* v_val_3690_; uint8_t v___x_3691_; 
v_val_3689_ = lean_ctor_get(v_lowerBound_3637_, 0);
lean_inc(v_val_3689_);
lean_dec_ref_known(v_lowerBound_3637_, 1);
v_val_3690_ = lean_ctor_get(v_upperBound_3638_, 0);
lean_inc(v_val_3690_);
lean_dec_ref_known(v_upperBound_3638_, 1);
v___x_3691_ = lean_int_dec_lt(v_val_3690_, v_val_3689_);
if (v___x_3691_ == 0)
{
uint8_t v___x_3692_; 
v___x_3692_ = lean_int_dec_eq(v_val_3689_, v_val_3690_);
if (v___x_3692_ == 0)
{
lean_object* v___x_3693_; lean_object* v___y_3695_; lean_object* v_intZero_3710_; uint8_t v_isNeg_3711_; 
v___x_3693_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3710_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3711_ = lean_int_dec_lt(v_val_3689_, v_intZero_3710_);
if (v_isNeg_3711_ == 0)
{
lean_object* v_a_3712_; lean_object* v___x_3713_; 
v_a_3712_ = lean_nat_abs(v_val_3689_);
lean_dec(v_val_3689_);
v___x_3713_ = l_Nat_reprFast(v_a_3712_);
lean_dec(v_a_3712_);
v___y_3695_ = v___x_3713_;
goto v___jp_3694_;
}
else
{
lean_object* v_abs_3714_; lean_object* v_one_3715_; lean_object* v_a_3716_; lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; 
v_abs_3714_ = lean_nat_abs(v_val_3689_);
lean_dec(v_val_3689_);
v_one_3715_ = lean_unsigned_to_nat(1u);
v_a_3716_ = lean_nat_sub(v_abs_3714_, v_one_3715_);
lean_dec(v_abs_3714_);
v___x_3717_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3718_ = lean_nat_add(v_a_3716_, v_one_3715_);
lean_dec(v_a_3716_);
v___x_3719_ = l_Nat_reprFast(v___x_3718_);
lean_dec(v___x_3718_);
v___x_3720_ = lean_string_append(v___x_3717_, v___x_3719_);
lean_dec_ref(v___x_3719_);
v___y_3695_ = v___x_3720_;
goto v___jp_3694_;
}
v___jp_3694_:
{
lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v_intZero_3699_; uint8_t v_isNeg_3700_; 
v___x_3696_ = lean_string_append(v___x_3693_, v___y_3695_);
lean_dec_ref(v___y_3695_);
v___x_3697_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_3698_ = lean_string_append(v___x_3696_, v___x_3697_);
v_intZero_3699_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3700_ = lean_int_dec_lt(v_val_3690_, v_intZero_3699_);
if (v_isNeg_3700_ == 0)
{
lean_object* v_a_3701_; lean_object* v___x_3702_; 
v_a_3701_ = lean_nat_abs(v_val_3690_);
lean_dec(v_val_3690_);
v___x_3702_ = l_Nat_reprFast(v_a_3701_);
lean_dec(v_a_3701_);
v___y_3643_ = v___x_3698_;
v___y_3644_ = v___x_3702_;
goto v___jp_3642_;
}
else
{
lean_object* v_abs_3703_; lean_object* v_one_3704_; lean_object* v_a_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; 
v_abs_3703_ = lean_nat_abs(v_val_3690_);
lean_dec(v_val_3690_);
v_one_3704_ = lean_unsigned_to_nat(1u);
v_a_3705_ = lean_nat_sub(v_abs_3703_, v_one_3704_);
lean_dec(v_abs_3703_);
v___x_3706_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3707_ = lean_nat_add(v_a_3705_, v_one_3704_);
lean_dec(v_a_3705_);
v___x_3708_ = l_Nat_reprFast(v___x_3707_);
lean_dec(v___x_3707_);
v___x_3709_ = lean_string_append(v___x_3706_, v___x_3708_);
lean_dec_ref(v___x_3708_);
v___y_3643_ = v___x_3698_;
v___y_3644_ = v___x_3709_;
goto v___jp_3642_;
}
}
}
else
{
lean_object* v___x_3721_; lean_object* v___y_3723_; lean_object* v_intZero_3728_; uint8_t v_isNeg_3729_; 
lean_dec(v_val_3690_);
v___x_3721_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_3728_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3729_ = lean_int_dec_lt(v_val_3689_, v_intZero_3728_);
if (v_isNeg_3729_ == 0)
{
lean_object* v_a_3730_; lean_object* v___x_3731_; 
v_a_3730_ = lean_nat_abs(v_val_3689_);
lean_dec(v_val_3689_);
v___x_3731_ = l_Nat_reprFast(v_a_3730_);
lean_dec(v_a_3730_);
v___y_3723_ = v___x_3731_;
goto v___jp_3722_;
}
else
{
lean_object* v_abs_3732_; lean_object* v_one_3733_; lean_object* v_a_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; 
v_abs_3732_ = lean_nat_abs(v_val_3689_);
lean_dec(v_val_3689_);
v_one_3733_ = lean_unsigned_to_nat(1u);
v_a_3734_ = lean_nat_sub(v_abs_3732_, v_one_3733_);
lean_dec(v_abs_3732_);
v___x_3735_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3736_ = lean_nat_add(v_a_3734_, v_one_3733_);
lean_dec(v_a_3734_);
v___x_3737_ = l_Nat_reprFast(v___x_3736_);
lean_dec(v___x_3736_);
v___x_3738_ = lean_string_append(v___x_3735_, v___x_3737_);
lean_dec_ref(v___x_3737_);
v___y_3723_ = v___x_3738_;
goto v___jp_3722_;
}
v___jp_3722_:
{
lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; 
v___x_3724_ = lean_string_append(v___x_3721_, v___y_3723_);
lean_dec_ref(v___y_3723_);
v___x_3725_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_3726_ = lean_string_append(v___x_3724_, v___x_3725_);
v___x_3727_ = lean_string_append(v___x_3641_, v___x_3726_);
lean_dec_ref(v___x_3726_);
return v___x_3727_;
}
}
}
else
{
lean_object* v___x_3739_; lean_object* v___x_3740_; 
lean_dec(v_val_3690_);
lean_dec(v_val_3689_);
v___x_3739_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_3740_ = lean_string_append(v___x_3641_, v___x_3739_);
return v___x_3740_;
}
}
else
{
lean_object* v_val_3670_; lean_object* v___x_3671_; lean_object* v___y_3673_; lean_object* v_intZero_3678_; uint8_t v_isNeg_3679_; 
v_val_3670_ = lean_ctor_get(v_lowerBound_3637_, 0);
lean_inc(v_val_3670_);
lean_dec_ref_known(v_lowerBound_3637_, 1);
v___x_3671_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3678_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3679_ = lean_int_dec_lt(v_val_3670_, v_intZero_3678_);
if (v_isNeg_3679_ == 0)
{
lean_object* v_a_3680_; lean_object* v___x_3681_; 
v_a_3680_ = lean_nat_abs(v_val_3670_);
lean_dec(v_val_3670_);
v___x_3681_ = l_Nat_reprFast(v_a_3680_);
lean_dec(v_a_3680_);
v___y_3673_ = v___x_3681_;
goto v___jp_3672_;
}
else
{
lean_object* v_abs_3682_; lean_object* v_one_3683_; lean_object* v_a_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v_abs_3682_ = lean_nat_abs(v_val_3670_);
lean_dec(v_val_3670_);
v_one_3683_ = lean_unsigned_to_nat(1u);
v_a_3684_ = lean_nat_sub(v_abs_3682_, v_one_3683_);
lean_dec(v_abs_3682_);
v___x_3685_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3686_ = lean_nat_add(v_a_3684_, v_one_3683_);
lean_dec(v_a_3684_);
v___x_3687_ = l_Nat_reprFast(v___x_3686_);
lean_dec(v___x_3686_);
v___x_3688_ = lean_string_append(v___x_3685_, v___x_3687_);
lean_dec_ref(v___x_3687_);
v___y_3673_ = v___x_3688_;
goto v___jp_3672_;
}
v___jp_3672_:
{
lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; 
v___x_3674_ = lean_string_append(v___x_3671_, v___y_3673_);
lean_dec_ref(v___y_3673_);
v___x_3675_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_3676_ = lean_string_append(v___x_3674_, v___x_3675_);
v___x_3677_ = lean_string_append(v___x_3641_, v___x_3676_);
lean_dec_ref(v___x_3676_);
return v___x_3677_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_3638_))
{
lean_object* v_val_3651_; lean_object* v___x_3652_; lean_object* v___y_3654_; lean_object* v_intZero_3659_; uint8_t v_isNeg_3660_; 
v_val_3651_ = lean_ctor_get(v_upperBound_3638_, 0);
lean_inc(v_val_3651_);
lean_dec_ref_known(v_upperBound_3638_, 1);
v___x_3652_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_3659_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3660_ = lean_int_dec_lt(v_val_3651_, v_intZero_3659_);
if (v_isNeg_3660_ == 0)
{
lean_object* v_a_3661_; lean_object* v___x_3662_; 
v_a_3661_ = lean_nat_abs(v_val_3651_);
lean_dec(v_val_3651_);
v___x_3662_ = l_Nat_reprFast(v_a_3661_);
lean_dec(v_a_3661_);
v___y_3654_ = v___x_3662_;
goto v___jp_3653_;
}
else
{
lean_object* v_abs_3663_; lean_object* v_one_3664_; lean_object* v_a_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; lean_object* v___x_3668_; lean_object* v___x_3669_; 
v_abs_3663_ = lean_nat_abs(v_val_3651_);
lean_dec(v_val_3651_);
v_one_3664_ = lean_unsigned_to_nat(1u);
v_a_3665_ = lean_nat_sub(v_abs_3663_, v_one_3664_);
lean_dec(v_abs_3663_);
v___x_3666_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3667_ = lean_nat_add(v_a_3665_, v_one_3664_);
lean_dec(v_a_3665_);
v___x_3668_ = l_Nat_reprFast(v___x_3667_);
lean_dec(v___x_3667_);
v___x_3669_ = lean_string_append(v___x_3666_, v___x_3668_);
lean_dec_ref(v___x_3668_);
v___y_3654_ = v___x_3669_;
goto v___jp_3653_;
}
v___jp_3653_:
{
lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; 
v___x_3655_ = lean_string_append(v___x_3652_, v___y_3654_);
lean_dec_ref(v___y_3654_);
v___x_3656_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3657_ = lean_string_append(v___x_3655_, v___x_3656_);
v___x_3658_ = lean_string_append(v___x_3641_, v___x_3657_);
lean_dec_ref(v___x_3657_);
return v___x_3658_;
}
}
else
{
lean_object* v___x_3649_; lean_object* v___x_3650_; 
v___x_3649_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_3650_ = lean_string_append(v___x_3641_, v___x_3649_);
return v___x_3650_;
}
}
v___jp_3642_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3645_ = lean_string_append(v___y_3643_, v___y_3644_);
lean_dec_ref(v___y_3644_);
v___x_3646_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3647_ = lean_string_append(v___x_3645_, v___x_3646_);
v___x_3648_ = lean_string_append(v___x_3641_, v___x_3647_);
lean_dec_ref(v___x_3647_);
return v___x_3648_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2(lean_object* v___f_3745_, lean_object* v___f_3746_, lean_object* v___f_3747_, lean_object* v_d_3748_){
_start:
{
lean_object* v_var_3749_; lean_object* v_irrelevant_3750_; lean_object* v_lowerBounds_3751_; lean_object* v_upperBounds_3752_; lean_object* v___x_3753_; lean_object* v_irrelevant_3754_; lean_object* v_lowerBounds_3755_; lean_object* v_upperBounds_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; 
v_var_3749_ = lean_ctor_get(v_d_3748_, 0);
lean_inc(v_var_3749_);
v_irrelevant_3750_ = lean_ctor_get(v_d_3748_, 1);
lean_inc(v_irrelevant_3750_);
v_lowerBounds_3751_ = lean_ctor_get(v_d_3748_, 2);
lean_inc(v_lowerBounds_3751_);
v_upperBounds_3752_ = lean_ctor_get(v_d_3748_, 3);
lean_inc(v_upperBounds_3752_);
lean_dec_ref(v_d_3748_);
v___x_3753_ = lean_box(0);
v_irrelevant_3754_ = l_List_mapTR_loop___redArg(v___f_3745_, v_irrelevant_3750_, v___x_3753_);
lean_inc_ref(v___f_3746_);
v_lowerBounds_3755_ = l_List_mapTR_loop___redArg(v___f_3746_, v_lowerBounds_3751_, v___x_3753_);
v_upperBounds_3756_ = l_List_mapTR_loop___redArg(v___f_3746_, v_upperBounds_3752_, v___x_3753_);
v___x_3757_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__0));
v___x_3758_ = l_Nat_reprFast(v_var_3749_);
lean_dec(v_var_3749_);
v___x_3759_ = lean_string_append(v___x_3757_, v___x_3758_);
lean_dec_ref(v___x_3758_);
v___x_3760_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_3761_ = lean_string_append(v___x_3759_, v___x_3760_);
v___x_3762_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__1));
lean_inc_ref_n(v___f_3747_, 2);
v___x_3763_ = l_List_toString___redArg(v___f_3747_, v_irrelevant_3754_);
v___x_3764_ = lean_string_append(v___x_3762_, v___x_3763_);
lean_dec_ref(v___x_3763_);
v___x_3765_ = lean_string_append(v___x_3764_, v___x_3760_);
v___x_3766_ = lean_string_append(v___x_3761_, v___x_3765_);
lean_dec_ref(v___x_3765_);
v___x_3767_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__2));
v___x_3768_ = l_List_toString___redArg(v___f_3747_, v_lowerBounds_3755_);
v___x_3769_ = lean_string_append(v___x_3767_, v___x_3768_);
lean_dec_ref(v___x_3768_);
v___x_3770_ = lean_string_append(v___x_3769_, v___x_3760_);
v___x_3771_ = lean_string_append(v___x_3766_, v___x_3770_);
lean_dec_ref(v___x_3770_);
v___x_3772_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__3));
v___x_3773_ = l_List_toString___redArg(v___f_3747_, v_upperBounds_3756_);
v___x_3774_ = lean_string_append(v___x_3772_, v___x_3773_);
lean_dec_ref(v___x_3773_);
v___x_3775_ = lean_string_append(v___x_3771_, v___x_3774_);
lean_dec_ref(v___x_3774_);
return v___x_3775_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(lean_object* v_d_3786_){
_start:
{
lean_object* v_lowerBounds_3787_; lean_object* v_upperBounds_3788_; uint8_t v___x_3789_; 
v_lowerBounds_3787_ = lean_ctor_get(v_d_3786_, 2);
v_upperBounds_3788_ = lean_ctor_get(v_d_3786_, 3);
v___x_3789_ = l_List_isEmpty___redArg(v_lowerBounds_3787_);
if (v___x_3789_ == 0)
{
return v___x_3789_;
}
else
{
uint8_t v___x_3790_; 
v___x_3790_ = l_List_isEmpty___redArg(v_upperBounds_3788_);
return v___x_3790_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty___boxed(lean_object* v_d_3791_){
_start:
{
uint8_t v_res_3792_; lean_object* v_r_3793_; 
v_res_3792_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(v_d_3791_);
lean_dec_ref(v_d_3791_);
v_r_3793_ = lean_box(v_res_3792_);
return v_r_3793_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(lean_object* v_d_3794_){
_start:
{
lean_object* v_lowerBounds_3795_; lean_object* v_upperBounds_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; 
v_lowerBounds_3795_ = lean_ctor_get(v_d_3794_, 2);
v_upperBounds_3796_ = lean_ctor_get(v_d_3794_, 3);
v___x_3797_ = l_List_lengthTR___redArg(v_lowerBounds_3795_);
v___x_3798_ = l_List_lengthTR___redArg(v_upperBounds_3796_);
v___x_3799_ = lean_nat_mul(v___x_3797_, v___x_3798_);
lean_dec(v___x_3798_);
lean_dec(v___x_3797_);
return v___x_3799_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size___boxed(lean_object* v_d_3800_){
_start:
{
lean_object* v_res_3801_; 
v_res_3801_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v_d_3800_);
lean_dec_ref(v_d_3800_);
return v_res_3801_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(lean_object* v_d_3802_){
_start:
{
uint8_t v_lowerExact_3803_; 
v_lowerExact_3803_ = lean_ctor_get_uint8(v_d_3802_, sizeof(void*)*4);
if (v_lowerExact_3803_ == 0)
{
uint8_t v_upperExact_3804_; 
v_upperExact_3804_ = lean_ctor_get_uint8(v_d_3802_, sizeof(void*)*4 + 1);
return v_upperExact_3804_;
}
else
{
return v_lowerExact_3803_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact___boxed(lean_object* v_d_3805_){
_start:
{
uint8_t v_res_3806_; lean_object* v_r_3807_; 
v_res_3806_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v_d_3805_);
lean_dec_ref(v_d_3805_);
v_r_3807_ = lean_box(v_res_3806_);
return v_r_3807_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(lean_object* v_x_3808_, lean_object* v_x_3809_){
_start:
{
if (!lean_is_scalar(v_x_3809_))
{
lean_object* v_head_3810_; lean_object* v_tail_3811_; lean_object* v___x_3812_; uint8_t v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; 
v_head_3810_ = lean_ctor_get(v_x_3809_, 0);
v_tail_3811_ = lean_ctor_get(v_x_3809_, 1);
v___x_3812_ = lean_box(0);
v___x_3813_ = 1;
lean_inc(v_head_3810_);
v___x_3814_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3814_, 0, v_head_3810_);
lean_ctor_set(v___x_3814_, 1, v___x_3812_);
lean_ctor_set(v___x_3814_, 2, v___x_3812_);
lean_ctor_set(v___x_3814_, 3, v___x_3812_);
lean_ctor_set_uint8(v___x_3814_, sizeof(void*)*4, v___x_3813_);
lean_ctor_set_uint8(v___x_3814_, sizeof(void*)*4 + 1, v___x_3813_);
v___x_3815_ = lean_array_push(v_x_3808_, v___x_3814_);
v_x_3808_ = v___x_3815_;
v_x_3809_ = v_tail_3811_;
goto _start;
}
else
{
return v_x_3808_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2___boxed(lean_object* v_x_3817_, lean_object* v_x_3818_){
_start:
{
lean_object* v_res_3819_; 
v_res_3819_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(v_x_3817_, v_x_3818_);
lean_dec(v_x_3818_);
return v_res_3819_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(lean_object* v_upperBound_3820_, lean_object* v_b_3821_, lean_object* v___x_3822_, uint8_t v___x_3823_, lean_object* v_____r_3824_, lean_object* v_d_x27_3825_){
_start:
{
if (!lean_is_scalar(v_upperBound_3820_))
{
lean_object* v_var_3826_; lean_object* v_irrelevant_3827_; lean_object* v_lowerBounds_3828_; lean_object* v_upperBounds_3829_; uint8_t v_lowerExact_3830_; uint8_t v_upperExact_3831_; lean_object* v___x_3833_; uint8_t v_isShared_3834_; uint8_t v_isSharedCheck_3846_; 
v_var_3826_ = lean_ctor_get(v_d_x27_3825_, 0);
v_irrelevant_3827_ = lean_ctor_get(v_d_x27_3825_, 1);
v_lowerBounds_3828_ = lean_ctor_get(v_d_x27_3825_, 2);
v_upperBounds_3829_ = lean_ctor_get(v_d_x27_3825_, 3);
v_lowerExact_3830_ = lean_ctor_get_uint8(v_d_x27_3825_, sizeof(void*)*4);
v_upperExact_3831_ = lean_ctor_get_uint8(v_d_x27_3825_, sizeof(void*)*4 + 1);
v_isSharedCheck_3846_ = !lean_is_exclusive(v_d_x27_3825_);
if (v_isSharedCheck_3846_ == 0)
{
v___x_3833_ = v_d_x27_3825_;
v_isShared_3834_ = v_isSharedCheck_3846_;
goto v_resetjp_3832_;
}
else
{
lean_inc(v_upperBounds_3829_);
lean_inc(v_lowerBounds_3828_);
lean_inc(v_irrelevant_3827_);
lean_inc(v_var_3826_);
lean_dec(v_d_x27_3825_);
v___x_3833_ = lean_box(0);
v_isShared_3834_ = v_isSharedCheck_3846_;
goto v_resetjp_3832_;
}
v_resetjp_3832_:
{
lean_object* v___x_3835_; lean_object* v___x_3836_; 
lean_inc(v___x_3822_);
v___x_3835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3835_, 0, v_b_3821_);
lean_ctor_set(v___x_3835_, 1, v___x_3822_);
v___x_3836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3836_, 0, v___x_3835_);
lean_ctor_set(v___x_3836_, 1, v_upperBounds_3829_);
if (v_upperExact_3831_ == 0)
{
lean_object* v___x_3838_; 
lean_dec(v___x_3822_);
if (v_isShared_3834_ == 0)
{
lean_ctor_set(v___x_3833_, 3, v___x_3836_);
v___x_3838_ = v___x_3833_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v_var_3826_);
lean_ctor_set(v_reuseFailAlloc_3839_, 1, v_irrelevant_3827_);
lean_ctor_set(v_reuseFailAlloc_3839_, 2, v_lowerBounds_3828_);
lean_ctor_set(v_reuseFailAlloc_3839_, 3, v___x_3836_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, sizeof(void*)*4, v_lowerExact_3830_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
lean_ctor_set_uint8(v___x_3838_, sizeof(void*)*4 + 1, v___x_3823_);
return v___x_3838_;
}
}
else
{
lean_object* v___x_3840_; lean_object* v___x_3841_; uint8_t v___x_3842_; lean_object* v___x_3844_; 
v___x_3840_ = lean_nat_abs(v___x_3822_);
lean_dec(v___x_3822_);
v___x_3841_ = lean_unsigned_to_nat(1u);
v___x_3842_ = lean_nat_dec_eq(v___x_3840_, v___x_3841_);
lean_dec(v___x_3840_);
if (v_isShared_3834_ == 0)
{
lean_ctor_set(v___x_3833_, 3, v___x_3836_);
v___x_3844_ = v___x_3833_;
goto v_reusejp_3843_;
}
else
{
lean_object* v_reuseFailAlloc_3845_; 
v_reuseFailAlloc_3845_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3845_, 0, v_var_3826_);
lean_ctor_set(v_reuseFailAlloc_3845_, 1, v_irrelevant_3827_);
lean_ctor_set(v_reuseFailAlloc_3845_, 2, v_lowerBounds_3828_);
lean_ctor_set(v_reuseFailAlloc_3845_, 3, v___x_3836_);
lean_ctor_set_uint8(v_reuseFailAlloc_3845_, sizeof(void*)*4, v_lowerExact_3830_);
v___x_3844_ = v_reuseFailAlloc_3845_;
goto v_reusejp_3843_;
}
v_reusejp_3843_:
{
lean_ctor_set_uint8(v___x_3844_, sizeof(void*)*4 + 1, v___x_3842_);
return v___x_3844_;
}
}
}
}
else
{
lean_dec(v___x_3822_);
lean_dec_ref(v_b_3821_);
return v_d_x27_3825_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0___boxed(lean_object* v_upperBound_3847_, lean_object* v_b_3848_, lean_object* v___x_3849_, lean_object* v___x_3850_, lean_object* v_____r_3851_, lean_object* v_d_x27_3852_){
_start:
{
uint8_t v___x_1444__boxed_3853_; lean_object* v_res_3854_; 
v___x_1444__boxed_3853_ = lean_unbox(v___x_3850_);
v_res_3854_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3847_, v_b_3848_, v___x_3849_, v___x_1444__boxed_3853_, v_____r_3851_, v_d_x27_3852_);
lean_dec(v_upperBound_3847_);
return v_res_3854_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(lean_object* v_upperBound_3855_, lean_object* v_coeffs_3856_, lean_object* v_constraint_3857_, lean_object* v_b_3858_, lean_object* v_a_3859_, lean_object* v_b_3860_){
_start:
{
lean_object* v_a_3862_; uint8_t v___x_3866_; 
v___x_3866_ = lean_nat_dec_lt(v_a_3859_, v_upperBound_3855_);
if (v___x_3866_ == 0)
{
lean_dec(v_a_3859_);
lean_dec_ref(v_b_3858_);
lean_dec_ref(v_constraint_3857_);
return v_b_3860_;
}
else
{
lean_object* v___x_3867_; uint8_t v___x_3868_; 
v___x_3867_ = lean_array_get_size(v_b_3860_);
v___x_3868_ = lean_nat_dec_lt(v_a_3859_, v___x_3867_);
if (v___x_3868_ == 0)
{
v_a_3862_ = v_b_3860_;
goto v___jp_3861_;
}
else
{
lean_object* v___x_3869_; lean_object* v_xs_3870_; lean_object* v_v_3871_; lean_object* v___x_3872_; lean_object* v_xs_x27_3873_; lean_object* v___y_3875_; lean_object* v___x_3877_; uint8_t v___x_3878_; 
lean_inc(v_a_3859_);
v___x_3869_ = l_Lean_Omega_IntList_get(v_coeffs_3856_, v_a_3859_);
v_xs_3870_ = lean_ensure_exclusive_array(v_b_3860_);
v_v_3871_ = lean_array_fget_borrowed(v_xs_3870_, v_a_3859_);
v___x_3872_ = lean_box(0);
v_xs_x27_3873_ = lean_array_fset_exclusive_no_dec(v_xs_3870_, v_a_3859_, v___x_3872_);
v___x_3877_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3878_ = lean_int_dec_eq(v___x_3869_, v___x_3877_);
if (v___x_3878_ == 0)
{
lean_object* v___x_3879_; lean_object* v_lowerBound_3880_; 
lean_inc_ref(v_constraint_3857_);
lean_inc(v___x_3869_);
v___x_3879_ = l_Lean_Omega_Constraint_scale(v___x_3869_, v_constraint_3857_);
v_lowerBound_3880_ = lean_ctor_get(v___x_3879_, 0);
if (!lean_is_scalar(v_lowerBound_3880_))
{
lean_object* v_upperBound_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3910_; 
v_upperBound_3883_ = lean_ctor_get(v___x_3879_, 1);
v_isSharedCheck_3910_ = !lean_is_exclusive(v___x_3879_);
if (v_isSharedCheck_3910_ == 0)
{
lean_object* v_unused_3911_; 
v_unused_3911_ = lean_ctor_get(v___x_3879_, 0);
lean_dec(v_unused_3911_);
v___x_3885_ = v___x_3879_;
v_isShared_3886_ = v_isSharedCheck_3910_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_upperBound_3883_);
lean_dec(v___x_3879_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3910_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v_var_3887_; lean_object* v_irrelevant_3888_; lean_object* v_lowerBounds_3889_; lean_object* v_upperBounds_3890_; uint8_t v_lowerExact_3891_; uint8_t v_upperExact_3892_; lean_object* v___x_3894_; uint8_t v_isShared_3895_; uint8_t v_isSharedCheck_3909_; 
v_var_3887_ = lean_ctor_get(v_v_3871_, 0);
v_irrelevant_3888_ = lean_ctor_get(v_v_3871_, 1);
v_lowerBounds_3889_ = lean_ctor_get(v_v_3871_, 2);
v_upperBounds_3890_ = lean_ctor_get(v_v_3871_, 3);
v_lowerExact_3891_ = lean_ctor_get_uint8(v_v_3871_, sizeof(void*)*4);
v_upperExact_3892_ = lean_ctor_get_uint8(v_v_3871_, sizeof(void*)*4 + 1);
v_isSharedCheck_3909_ = !lean_is_exclusive(v_v_3871_);
if (v_isSharedCheck_3909_ == 0)
{
v___x_3894_ = v_v_3871_;
v_isShared_3895_ = v_isSharedCheck_3909_;
goto v_resetjp_3893_;
}
else
{
lean_inc(v_upperBounds_3890_);
lean_inc(v_lowerBounds_3889_);
lean_inc(v_irrelevant_3888_);
lean_inc(v_var_3887_);
lean_dec(v_v_3871_);
v___x_3894_ = lean_box(0);
v_isShared_3895_ = v_isSharedCheck_3909_;
goto v_resetjp_3893_;
}
v_resetjp_3893_:
{
lean_object* v___x_3897_; 
lean_inc(v___x_3869_);
lean_inc_ref(v_b_3858_);
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 1, v___x_3869_);
lean_ctor_set(v___x_3885_, 0, v_b_3858_);
v___x_3897_ = v___x_3885_;
goto v_reusejp_3896_;
}
else
{
lean_object* v_reuseFailAlloc_3908_; 
v_reuseFailAlloc_3908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3908_, 0, v_b_3858_);
lean_ctor_set(v_reuseFailAlloc_3908_, 1, v___x_3869_);
v___x_3897_ = v_reuseFailAlloc_3908_;
goto v_reusejp_3896_;
}
v_reusejp_3896_:
{
lean_object* v___x_3898_; uint8_t v___y_3900_; 
v___x_3898_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3898_, 0, v___x_3897_);
lean_ctor_set(v___x_3898_, 1, v_lowerBounds_3889_);
if (v_lowerExact_3891_ == 0)
{
v___y_3900_ = v___x_3878_;
goto v___jp_3899_;
}
else
{
lean_object* v___x_3905_; lean_object* v___x_3906_; uint8_t v___x_3907_; 
v___x_3905_ = lean_nat_abs(v___x_3869_);
v___x_3906_ = lean_unsigned_to_nat(1u);
v___x_3907_ = lean_nat_dec_eq(v___x_3905_, v___x_3906_);
lean_dec(v___x_3905_);
v___y_3900_ = v___x_3907_;
goto v___jp_3899_;
}
v___jp_3899_:
{
lean_object* v___x_3902_; 
if (v_isShared_3895_ == 0)
{
lean_ctor_set(v___x_3894_, 2, v___x_3898_);
v___x_3902_ = v___x_3894_;
goto v_reusejp_3901_;
}
else
{
lean_object* v_reuseFailAlloc_3904_; 
v_reuseFailAlloc_3904_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3904_, 0, v_var_3887_);
lean_ctor_set(v_reuseFailAlloc_3904_, 1, v_irrelevant_3888_);
lean_ctor_set(v_reuseFailAlloc_3904_, 2, v___x_3898_);
lean_ctor_set(v_reuseFailAlloc_3904_, 3, v_upperBounds_3890_);
lean_ctor_set_uint8(v_reuseFailAlloc_3904_, sizeof(void*)*4 + 1, v_upperExact_3892_);
v___x_3902_ = v_reuseFailAlloc_3904_;
goto v_reusejp_3901_;
}
v_reusejp_3901_:
{
lean_object* v___x_3903_; 
lean_ctor_set_uint8(v___x_3902_, sizeof(void*)*4, v___y_3900_);
lean_inc_ref(v_b_3858_);
v___x_3903_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3883_, v_b_3858_, v___x_3869_, v___x_3878_, v___x_3872_, v___x_3902_);
lean_dec(v_upperBound_3883_);
v___y_3875_ = v___x_3903_;
goto v___jp_3874_;
}
}
}
}
}
}
else
{
lean_object* v_upperBound_3881_; lean_object* v___x_3882_; 
v_upperBound_3881_ = lean_ctor_get(v___x_3879_, 1);
lean_inc(v_upperBound_3881_);
lean_dec_ref(v___x_3879_);
lean_inc_ref(v_b_3858_);
v___x_3882_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3881_, v_b_3858_, v___x_3869_, v___x_3878_, v___x_3872_, v_v_3871_);
lean_dec(v_upperBound_3881_);
v___y_3875_ = v___x_3882_;
goto v___jp_3874_;
}
}
else
{
lean_object* v_var_3912_; lean_object* v_irrelevant_3913_; lean_object* v_lowerBounds_3914_; lean_object* v_upperBounds_3915_; uint8_t v_lowerExact_3916_; uint8_t v_upperExact_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3925_; 
lean_dec(v___x_3869_);
v_var_3912_ = lean_ctor_get(v_v_3871_, 0);
v_irrelevant_3913_ = lean_ctor_get(v_v_3871_, 1);
v_lowerBounds_3914_ = lean_ctor_get(v_v_3871_, 2);
v_upperBounds_3915_ = lean_ctor_get(v_v_3871_, 3);
v_lowerExact_3916_ = lean_ctor_get_uint8(v_v_3871_, sizeof(void*)*4);
v_upperExact_3917_ = lean_ctor_get_uint8(v_v_3871_, sizeof(void*)*4 + 1);
v_isSharedCheck_3925_ = !lean_is_exclusive(v_v_3871_);
if (v_isSharedCheck_3925_ == 0)
{
v___x_3919_ = v_v_3871_;
v_isShared_3920_ = v_isSharedCheck_3925_;
goto v_resetjp_3918_;
}
else
{
lean_inc(v_upperBounds_3915_);
lean_inc(v_lowerBounds_3914_);
lean_inc(v_irrelevant_3913_);
lean_inc(v_var_3912_);
lean_dec(v_v_3871_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3925_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v___x_3921_; lean_object* v___x_3923_; 
lean_inc_ref(v_b_3858_);
v___x_3921_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3921_, 0, v_b_3858_);
lean_ctor_set(v___x_3921_, 1, v_irrelevant_3913_);
if (v_isShared_3920_ == 0)
{
lean_ctor_set(v___x_3919_, 1, v___x_3921_);
v___x_3923_ = v___x_3919_;
goto v_reusejp_3922_;
}
else
{
lean_object* v_reuseFailAlloc_3924_; 
v_reuseFailAlloc_3924_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3924_, 0, v_var_3912_);
lean_ctor_set(v_reuseFailAlloc_3924_, 1, v___x_3921_);
lean_ctor_set(v_reuseFailAlloc_3924_, 2, v_lowerBounds_3914_);
lean_ctor_set(v_reuseFailAlloc_3924_, 3, v_upperBounds_3915_);
lean_ctor_set_uint8(v_reuseFailAlloc_3924_, sizeof(void*)*4, v_lowerExact_3916_);
lean_ctor_set_uint8(v_reuseFailAlloc_3924_, sizeof(void*)*4 + 1, v_upperExact_3917_);
v___x_3923_ = v_reuseFailAlloc_3924_;
goto v_reusejp_3922_;
}
v_reusejp_3922_:
{
v___y_3875_ = v___x_3923_;
goto v___jp_3874_;
}
}
}
v___jp_3874_:
{
lean_object* v___x_3876_; 
v___x_3876_ = lean_array_fset(v_xs_x27_3873_, v_a_3859_, v___y_3875_);
v_a_3862_ = v___x_3876_;
goto v___jp_3861_;
}
}
}
v___jp_3861_:
{
lean_object* v___x_3863_; lean_object* v___x_3864_; 
v___x_3863_ = lean_unsigned_to_nat(1u);
v___x_3864_ = lean_nat_add(v_a_3859_, v___x_3863_);
lean_dec(v_a_3859_);
v_a_3859_ = v___x_3864_;
v_b_3860_ = v_a_3862_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___boxed(lean_object* v_upperBound_3926_, lean_object* v_coeffs_3927_, lean_object* v_constraint_3928_, lean_object* v_b_3929_, lean_object* v_a_3930_, lean_object* v_b_3931_){
_start:
{
lean_object* v_res_3932_; 
v_res_3932_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_upperBound_3926_, v_coeffs_3927_, v_constraint_3928_, v_b_3929_, v_a_3930_, v_b_3931_);
lean_dec(v_coeffs_3927_);
lean_dec(v_upperBound_3926_);
return v_res_3932_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(lean_object* v_n_3933_, lean_object* v_a_3934_, lean_object* v_a_3935_){
_start:
{
if (!lean_is_scalar(v_a_3934_))
{
lean_object* v_value_3937_; lean_object* v_tail_3938_; lean_object* v_coeffs_3939_; lean_object* v_constraint_3940_; lean_object* v___x_3941_; lean_object* v___x_3942_; 
v_value_3937_ = lean_ctor_get(v_a_3934_, 1);
lean_inc(v_value_3937_);
v_tail_3938_ = lean_ctor_get(v_a_3934_, 2);
lean_inc(v_tail_3938_);
lean_dec_ref_known(v_a_3934_, 3);
v_coeffs_3939_ = lean_ctor_get(v_value_3937_, 0);
lean_inc(v_coeffs_3939_);
v_constraint_3940_ = lean_ctor_get(v_value_3937_, 1);
lean_inc_ref(v_constraint_3940_);
v___x_3941_ = lean_unsigned_to_nat(0u);
v___x_3942_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_n_3933_, v_coeffs_3939_, v_constraint_3940_, v_value_3937_, v___x_3941_, v_a_3935_);
lean_dec(v_coeffs_3939_);
v_a_3934_ = v_tail_3938_;
v_a_3935_ = v___x_3942_;
goto _start;
}
else
{
lean_object* v___x_3936_; 
v___x_3936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3936_, 0, v_a_3935_);
return v___x_3936_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1___boxed(lean_object* v_n_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_){
_start:
{
lean_object* v_res_3947_; 
v_res_3947_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(v_n_3944_, v_a_3945_, v_a_3946_);
lean_dec(v_n_3944_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(lean_object* v_n_3948_, lean_object* v_as_3949_, size_t v_sz_3950_, size_t v_i_3951_, lean_object* v_b_3952_){
_start:
{
uint8_t v___x_3953_; 
v___x_3953_ = lean_usize_dec_lt(v_i_3951_, v_sz_3950_);
if (v___x_3953_ == 0)
{
return v_b_3952_;
}
else
{
lean_object* v_a_3954_; lean_object* v___x_3955_; 
v_a_3954_ = lean_array_uget_borrowed(v_as_3949_, v_i_3951_);
lean_inc(v_a_3954_);
v___x_3955_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(v_n_3948_, v_a_3954_, v_b_3952_);
if (lean_ptr_tag(v___x_3955_) == 0)
{
lean_object* v_a_3956_; 
v_a_3956_ = lean_ctor_get(v___x_3955_, 0);
lean_inc(v_a_3956_);
lean_dec_ref_known(v___x_3955_, 1);
return v_a_3956_;
}
else
{
lean_object* v_a_3957_; size_t v___x_3958_; size_t v___x_3959_; 
v_a_3957_ = lean_ctor_get(v___x_3955_, 0);
lean_inc(v_a_3957_);
lean_dec_ref_known(v___x_3955_, 1);
v___x_3958_ = ((size_t)1ULL);
v___x_3959_ = lean_usize_add(v_i_3951_, v___x_3958_);
v_i_3951_ = v___x_3959_;
v_b_3952_ = v_a_3957_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3___boxed(lean_object* v_n_3961_, lean_object* v_as_3962_, lean_object* v_sz_3963_, lean_object* v_i_3964_, lean_object* v_b_3965_){
_start:
{
size_t v_sz_boxed_3966_; size_t v_i_boxed_3967_; lean_object* v_res_3968_; 
v_sz_boxed_3966_ = lean_unbox_usize(v_sz_3963_);
lean_dec(v_sz_3963_);
v_i_boxed_3967_ = lean_unbox_usize(v_i_3964_);
lean_dec(v_i_3964_);
v_res_3968_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(v_n_3961_, v_as_3962_, v_sz_boxed_3966_, v_i_boxed_3967_, v_b_3965_);
lean_dec_ref(v_as_3962_);
lean_dec(v_n_3961_);
return v_res_3968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData(lean_object* v_p_3971_){
_start:
{
lean_object* v_constraints_3972_; lean_object* v_numVars_3973_; lean_object* v_buckets_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v_data_3977_; size_t v_sz_3978_; size_t v___x_3979_; lean_object* v___x_3980_; 
v_constraints_3972_ = lean_ctor_get(v_p_3971_, 2);
lean_inc_ref(v_constraints_3972_);
v_numVars_3973_ = lean_ctor_get(v_p_3971_, 1);
lean_inc_n(v_numVars_3973_, 2);
lean_dec_ref(v_p_3971_);
v_buckets_3974_ = lean_ctor_get(v_constraints_3972_, 1);
lean_inc_ref(v_buckets_3974_);
lean_dec_ref(v_constraints_3972_);
v___x_3975_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0));
v___x_3976_ = l_List_range(v_numVars_3973_);
v_data_3977_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(v___x_3975_, v___x_3976_);
lean_dec(v___x_3976_);
v_sz_3978_ = lean_array_size(v_buckets_3974_);
v___x_3979_ = ((size_t)0ULL);
v___x_3980_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(v_numVars_3973_, v_buckets_3974_, v_sz_3978_, v___x_3979_, v_data_3977_);
lean_dec_ref(v_buckets_3974_);
lean_dec(v_numVars_3973_);
return v___x_3980_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0(lean_object* v_upperBound_3981_, lean_object* v_coeffs_3982_, lean_object* v_constraint_3983_, lean_object* v_b_3984_, lean_object* v_inst_3985_, lean_object* v_R_3986_, lean_object* v_a_3987_, lean_object* v_b_3988_, lean_object* v_c_3989_){
_start:
{
lean_object* v___x_3990_; 
v___x_3990_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_upperBound_3981_, v_coeffs_3982_, v_constraint_3983_, v_b_3984_, v_a_3987_, v_b_3988_);
return v___x_3990_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___boxed(lean_object* v_upperBound_3991_, lean_object* v_coeffs_3992_, lean_object* v_constraint_3993_, lean_object* v_b_3994_, lean_object* v_inst_3995_, lean_object* v_R_3996_, lean_object* v_a_3997_, lean_object* v_b_3998_, lean_object* v_c_3999_){
_start:
{
lean_object* v_res_4000_; 
v_res_4000_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0(v_upperBound_3991_, v_coeffs_3992_, v_constraint_3993_, v_b_3994_, v_inst_3995_, v_R_3996_, v_a_3997_, v_b_3998_, v_c_3999_);
lean_dec(v_coeffs_3992_);
lean_dec(v_upperBound_3991_);
return v_res_4000_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(lean_object* v_cls_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_){
_start:
{
lean_object* v_toCold_4010_; lean_object* v_options_4011_; uint8_t v_hasTrace_4012_; 
v_toCold_4010_ = lean_ctor_get(v___y_4007_, 0);
v_options_4011_ = lean_ctor_get(v_toCold_4010_, 2);
v_hasTrace_4012_ = lean_ctor_get_uint8(v_options_4011_, sizeof(void*)*1);
if (v_hasTrace_4012_ == 0)
{
lean_object* v___x_4013_; lean_object* v___x_4014_; 
lean_dec(v_cls_4004_);
v___x_4013_ = lean_box(v_hasTrace_4012_);
v___x_4014_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4013_);
return v___x_4014_;
}
else
{
lean_object* v_inheritedTraceOptions_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; uint8_t v___x_4018_; lean_object* v___x_4019_; lean_object* v___x_4020_; 
v_inheritedTraceOptions_4015_ = lean_ctor_get(v_toCold_4010_, 11);
v___x_4016_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1));
v___x_4017_ = l_Lean_Name_append(v___x_4016_, v_cls_4004_);
v___x_4018_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4015_, v_options_4011_, v___x_4017_);
lean_dec(v___x_4017_);
v___x_4019_ = lean_box(v___x_4018_);
v___x_4020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4020_, 0, v___x_4019_);
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___boxed(lean_object* v_cls_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_){
_start:
{
lean_object* v_res_4027_; 
v_res_4027_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(v_cls_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
lean_dec(v___y_4025_);
lean_dec_ref(v___y_4024_);
lean_dec(v___y_4023_);
lean_dec_ref(v___y_4022_);
return v_res_4027_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(lean_object* v___x_4028_, lean_object* v_fst_4029_, lean_object* v_snd_4030_, lean_object* v_fst_4031_, lean_object* v_____r_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4040_; lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; 
v___x_4038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4038_, 0, v___x_4028_);
v___x_4039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4039_, 0, v_fst_4029_);
lean_ctor_set(v___x_4039_, 1, v_snd_4030_);
v___x_4040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4040_, 0, v_fst_4031_);
lean_ctor_set(v___x_4040_, 1, v___x_4039_);
v___x_4041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4041_, 0, v___x_4038_);
lean_ctor_set(v___x_4041_, 1, v___x_4040_);
v___x_4042_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4042_, 0, v___x_4041_);
v___x_4043_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4042_);
return v___x_4043_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0___boxed(lean_object* v___x_4044_, lean_object* v_fst_4045_, lean_object* v_snd_4046_, lean_object* v_fst_4047_, lean_object* v_____r_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_){
_start:
{
lean_object* v_res_4054_; 
v_res_4054_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_4044_, v_fst_4045_, v_snd_4046_, v_fst_4047_, v_____r_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
lean_dec(v___y_4052_);
lean_dec_ref(v___y_4051_);
lean_dec(v___y_4050_);
lean_dec_ref(v___y_4049_);
return v_res_4054_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(lean_object* v_cls_4057_, lean_object* v_msg_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_){
_start:
{
lean_object* v_ref_4064_; lean_object* v___x_4065_; lean_object* v_a_4066_; lean_object* v___x_4068_; uint8_t v_isShared_4069_; uint8_t v_isSharedCheck_4111_; 
v_ref_4064_ = lean_ctor_get(v___y_4061_, 2);
v___x_4065_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_4058_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_);
v_a_4066_ = lean_ctor_get(v___x_4065_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4065_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4068_ = v___x_4065_;
v_isShared_4069_ = v_isSharedCheck_4111_;
goto v_resetjp_4067_;
}
else
{
lean_inc(v_a_4066_);
lean_dec(v___x_4065_);
v___x_4068_ = lean_box(0);
v_isShared_4069_ = v_isSharedCheck_4111_;
goto v_resetjp_4067_;
}
v_resetjp_4067_:
{
lean_object* v___x_4070_; lean_object* v_traceState_4071_; lean_object* v_env_4072_; lean_object* v_nextMacroScope_4073_; lean_object* v_ngen_4074_; lean_object* v_auxDeclNGen_4075_; lean_object* v_cache_4076_; lean_object* v_recordedDeps_4077_; lean_object* v_messages_4078_; lean_object* v_infoState_4079_; lean_object* v_snapshotTasks_4080_; lean_object* v___x_4082_; uint8_t v_isShared_4083_; uint8_t v_isSharedCheck_4110_; 
v___x_4070_ = lean_st_ref_take(v___y_4062_);
v_traceState_4071_ = lean_ctor_get(v___x_4070_, 4);
v_env_4072_ = lean_ctor_get(v___x_4070_, 0);
v_nextMacroScope_4073_ = lean_ctor_get(v___x_4070_, 1);
v_ngen_4074_ = lean_ctor_get(v___x_4070_, 2);
v_auxDeclNGen_4075_ = lean_ctor_get(v___x_4070_, 3);
v_cache_4076_ = lean_ctor_get(v___x_4070_, 5);
v_recordedDeps_4077_ = lean_ctor_get(v___x_4070_, 6);
v_messages_4078_ = lean_ctor_get(v___x_4070_, 7);
v_infoState_4079_ = lean_ctor_get(v___x_4070_, 8);
v_snapshotTasks_4080_ = lean_ctor_get(v___x_4070_, 9);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___x_4070_);
if (v_isSharedCheck_4110_ == 0)
{
v___x_4082_ = v___x_4070_;
v_isShared_4083_ = v_isSharedCheck_4110_;
goto v_resetjp_4081_;
}
else
{
lean_inc(v_snapshotTasks_4080_);
lean_inc(v_infoState_4079_);
lean_inc(v_messages_4078_);
lean_inc(v_recordedDeps_4077_);
lean_inc(v_cache_4076_);
lean_inc(v_traceState_4071_);
lean_inc(v_auxDeclNGen_4075_);
lean_inc(v_ngen_4074_);
lean_inc(v_nextMacroScope_4073_);
lean_inc(v_env_4072_);
lean_dec(v___x_4070_);
v___x_4082_ = lean_box(0);
v_isShared_4083_ = v_isSharedCheck_4110_;
goto v_resetjp_4081_;
}
v_resetjp_4081_:
{
uint64_t v_tid_4084_; lean_object* v_traces_4085_; lean_object* v___x_4087_; uint8_t v_isShared_4088_; uint8_t v_isSharedCheck_4109_; 
v_tid_4084_ = lean_ctor_get_uint64(v_traceState_4071_, sizeof(void*)*1);
v_traces_4085_ = lean_ctor_get(v_traceState_4071_, 0);
v_isSharedCheck_4109_ = !lean_is_exclusive(v_traceState_4071_);
if (v_isSharedCheck_4109_ == 0)
{
v___x_4087_ = v_traceState_4071_;
v_isShared_4088_ = v_isSharedCheck_4109_;
goto v_resetjp_4086_;
}
else
{
lean_inc(v_traces_4085_);
lean_dec(v_traceState_4071_);
v___x_4087_ = lean_box(0);
v_isShared_4088_ = v_isSharedCheck_4109_;
goto v_resetjp_4086_;
}
v_resetjp_4086_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; double v___x_4091_; uint8_t v___x_4092_; lean_object* v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4100_; 
v___x_4089_ = lean_box(0);
v___x_4090_ = lean_box(0);
v___x_4091_ = lean_float_of_bits(0ULL);
v___x_4092_ = 0;
v___x_4093_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_4094_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4094_, 0, v_cls_4057_);
lean_ctor_set(v___x_4094_, 1, v___x_4090_);
lean_ctor_set(v___x_4094_, 2, v___x_4093_);
lean_ctor_set_float(v___x_4094_, sizeof(void*)*3, v___x_4091_);
lean_ctor_set_float(v___x_4094_, sizeof(void*)*3 + 8, v___x_4091_);
lean_ctor_set_uint8(v___x_4094_, sizeof(void*)*3 + 16, v___x_4092_);
v___x_4095_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0));
v___x_4096_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4096_, 0, v___x_4094_);
lean_ctor_set(v___x_4096_, 1, v_a_4066_);
lean_ctor_set(v___x_4096_, 2, v___x_4095_);
lean_inc(v_ref_4064_);
v___x_4097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4097_, 0, v_ref_4064_);
lean_ctor_set(v___x_4097_, 1, v___x_4096_);
v___x_4098_ = l_Lean_PersistentArray_push___redArg(v_traces_4085_, v___x_4097_);
if (v_isShared_4088_ == 0)
{
lean_ctor_set(v___x_4087_, 0, v___x_4098_);
v___x_4100_ = v___x_4087_;
goto v_reusejp_4099_;
}
else
{
lean_object* v_reuseFailAlloc_4108_; 
v_reuseFailAlloc_4108_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4108_, 0, v___x_4098_);
lean_ctor_set_uint64(v_reuseFailAlloc_4108_, sizeof(void*)*1, v_tid_4084_);
v___x_4100_ = v_reuseFailAlloc_4108_;
goto v_reusejp_4099_;
}
v_reusejp_4099_:
{
lean_object* v___x_4102_; 
if (v_isShared_4083_ == 0)
{
lean_ctor_set(v___x_4082_, 4, v___x_4100_);
v___x_4102_ = v___x_4082_;
goto v_reusejp_4101_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v_env_4072_);
lean_ctor_set(v_reuseFailAlloc_4107_, 1, v_nextMacroScope_4073_);
lean_ctor_set(v_reuseFailAlloc_4107_, 2, v_ngen_4074_);
lean_ctor_set(v_reuseFailAlloc_4107_, 3, v_auxDeclNGen_4075_);
lean_ctor_set(v_reuseFailAlloc_4107_, 4, v___x_4100_);
lean_ctor_set(v_reuseFailAlloc_4107_, 5, v_cache_4076_);
lean_ctor_set(v_reuseFailAlloc_4107_, 6, v_recordedDeps_4077_);
lean_ctor_set(v_reuseFailAlloc_4107_, 7, v_messages_4078_);
lean_ctor_set(v_reuseFailAlloc_4107_, 8, v_infoState_4079_);
lean_ctor_set(v_reuseFailAlloc_4107_, 9, v_snapshotTasks_4080_);
v___x_4102_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4101_;
}
v_reusejp_4101_:
{
lean_object* v___x_4103_; lean_object* v___x_4105_; 
v___x_4103_ = lean_st_ref_put(v___y_4062_, v___x_4102_);
if (v_isShared_4069_ == 0)
{
lean_ctor_set(v___x_4068_, 0, v___x_4089_);
v___x_4105_ = v___x_4068_;
goto v_reusejp_4104_;
}
else
{
lean_object* v_reuseFailAlloc_4106_; 
v_reuseFailAlloc_4106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4106_, 0, v___x_4089_);
v___x_4105_ = v_reuseFailAlloc_4106_;
goto v_reusejp_4104_;
}
v_reusejp_4104_:
{
return v___x_4105_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___boxed(lean_object* v_cls_4112_, lean_object* v_msg_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_){
_start:
{
lean_object* v_res_4119_; 
v_res_4119_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4112_, v_msg_4113_, v___y_4114_, v___y_4115_, v___y_4116_, v___y_4117_);
lean_dec(v___y_4117_);
lean_dec_ref(v___y_4116_);
lean_dec(v___y_4115_);
lean_dec_ref(v___y_4114_);
return v_res_4119_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v_cls_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; 
v_cls_4120_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4121_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1));
v___x_4122_ = l_Lean_Name_append(v___x_4121_, v_cls_4120_);
return v___x_4122_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_4124_; lean_object* v___x_4125_; 
v___x_4124_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1));
v___x_4125_ = l_Lean_stringToMessageData(v___x_4124_);
return v___x_4125_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(lean_object* v_upperBound_4126_, lean_object* v___y_4127_, lean_object* v_a_4128_, lean_object* v_b_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_){
_start:
{
lean_object* v_a_4136_; lean_object* v___y_4141_; uint8_t v___x_4160_; 
v___x_4160_ = lean_nat_dec_lt(v_a_4128_, v_upperBound_4126_);
if (v___x_4160_ == 0)
{
lean_object* v___x_4161_; 
lean_dec(v_a_4128_);
v___x_4161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4161_, 0, v_b_4129_);
return v___x_4161_;
}
else
{
lean_object* v_snd_4162_; lean_object* v___x_4164_; uint8_t v_isShared_4165_; uint8_t v_isSharedCheck_4232_; 
v_snd_4162_ = lean_ctor_get(v_b_4129_, 1);
v_isSharedCheck_4232_ = !lean_is_exclusive(v_b_4129_);
if (v_isSharedCheck_4232_ == 0)
{
lean_object* v_unused_4233_; 
v_unused_4233_ = lean_ctor_get(v_b_4129_, 0);
lean_dec(v_unused_4233_);
v___x_4164_ = v_b_4129_;
v_isShared_4165_ = v_isSharedCheck_4232_;
goto v_resetjp_4163_;
}
else
{
lean_inc(v_snd_4162_);
lean_dec(v_b_4129_);
v___x_4164_ = lean_box(0);
v_isShared_4165_ = v_isSharedCheck_4232_;
goto v_resetjp_4163_;
}
v_resetjp_4163_:
{
lean_object* v_snd_4166_; lean_object* v_fst_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4231_; 
v_snd_4166_ = lean_ctor_get(v_snd_4162_, 1);
v_fst_4167_ = lean_ctor_get(v_snd_4162_, 0);
v_isSharedCheck_4231_ = !lean_is_exclusive(v_snd_4162_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4169_ = v_snd_4162_;
v_isShared_4170_ = v_isSharedCheck_4231_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_snd_4166_);
lean_inc(v_fst_4167_);
lean_dec(v_snd_4162_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4231_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v_fst_4171_; lean_object* v_snd_4172_; lean_object* v___x_4174_; uint8_t v_isShared_4175_; uint8_t v_isSharedCheck_4230_; 
v_fst_4171_ = lean_ctor_get(v_snd_4166_, 0);
v_snd_4172_ = lean_ctor_get(v_snd_4166_, 1);
v_isSharedCheck_4230_ = !lean_is_exclusive(v_snd_4166_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4174_ = v_snd_4166_;
v_isShared_4175_ = v_isSharedCheck_4230_;
goto v_resetjp_4173_;
}
else
{
lean_inc(v_snd_4172_);
lean_inc(v_fst_4171_);
lean_dec(v_snd_4166_);
v___x_4174_ = lean_box(0);
v_isShared_4175_ = v_isSharedCheck_4230_;
goto v_resetjp_4173_;
}
v_resetjp_4173_:
{
lean_object* v___x_4176_; lean_object* v_bestIdx_4187_; lean_object* v_cls_4188_; lean_object* v___x_4189_; uint8_t v___x_4193_; lean_object* v___x_4194_; uint8_t v___x_4195_; 
v___x_4176_ = lean_box(0);
v_bestIdx_4187_ = lean_unsigned_to_nat(0u);
v_cls_4188_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4189_ = lean_array_fget_borrowed(v___y_4127_, v_a_4128_);
v___x_4193_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v___x_4189_);
v___x_4194_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v___x_4189_);
v___x_4195_ = lean_nat_dec_eq(v___x_4194_, v_bestIdx_4187_);
if (v___x_4195_ == 0)
{
uint8_t v___x_4229_; 
v___x_4229_ = lean_unbox(v_snd_4172_);
if (v___x_4229_ == 0)
{
if (v___x_4193_ == 0)
{
goto v___jp_4226_;
}
else
{
lean_del_object(v___x_4174_);
lean_del_object(v___x_4169_);
lean_del_object(v___x_4164_);
goto v___jp_4196_;
}
}
else
{
goto v___jp_4226_;
}
}
else
{
lean_del_object(v___x_4174_);
lean_del_object(v___x_4169_);
lean_del_object(v___x_4164_);
goto v___jp_4196_;
}
v___jp_4177_:
{
lean_object* v___x_4179_; 
if (v_isShared_4175_ == 0)
{
v___x_4179_ = v___x_4174_;
goto v_reusejp_4178_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v_fst_4171_);
lean_ctor_set(v_reuseFailAlloc_4186_, 1, v_snd_4172_);
v___x_4179_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4178_;
}
v_reusejp_4178_:
{
lean_object* v___x_4181_; 
if (v_isShared_4170_ == 0)
{
lean_ctor_set(v___x_4169_, 1, v___x_4179_);
v___x_4181_ = v___x_4169_;
goto v_reusejp_4180_;
}
else
{
lean_object* v_reuseFailAlloc_4185_; 
v_reuseFailAlloc_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4185_, 0, v_fst_4167_);
lean_ctor_set(v_reuseFailAlloc_4185_, 1, v___x_4179_);
v___x_4181_ = v_reuseFailAlloc_4185_;
goto v_reusejp_4180_;
}
v_reusejp_4180_:
{
lean_object* v___x_4183_; 
if (v_isShared_4165_ == 0)
{
lean_ctor_set(v___x_4164_, 1, v___x_4181_);
lean_ctor_set(v___x_4164_, 0, v___x_4176_);
v___x_4183_ = v___x_4164_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v___x_4176_);
lean_ctor_set(v_reuseFailAlloc_4184_, 1, v___x_4181_);
v___x_4183_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
v_a_4136_ = v___x_4183_;
goto v___jp_4135_;
}
}
}
}
v___jp_4190_:
{
lean_object* v___x_4191_; lean_object* v___x_4192_; 
v___x_4191_ = lean_box(0);
lean_inc(v___x_4189_);
v___x_4192_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_4189_, v_fst_4171_, v_snd_4172_, v_fst_4167_, v___x_4191_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_);
v___y_4141_ = v___x_4192_;
goto v___jp_4140_;
}
v___jp_4196_:
{
if (v___x_4195_ == 0)
{
lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; 
lean_dec(v_snd_4172_);
lean_dec(v_fst_4171_);
lean_dec(v_fst_4167_);
v___x_4197_ = lean_box(v___x_4193_);
v___x_4198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4198_, 0, v___x_4194_);
lean_ctor_set(v___x_4198_, 1, v___x_4197_);
lean_inc(v_a_4128_);
v___x_4199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4199_, 0, v_a_4128_);
lean_ctor_set(v___x_4199_, 1, v___x_4198_);
v___x_4200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4200_, 0, v___x_4176_);
lean_ctor_set(v___x_4200_, 1, v___x_4199_);
v_a_4136_ = v___x_4200_;
goto v___jp_4135_;
}
else
{
lean_object* v_toCold_4201_; lean_object* v_options_4202_; uint8_t v_hasTrace_4203_; 
lean_dec(v___x_4194_);
v_toCold_4201_ = lean_ctor_get(v___y_4132_, 0);
v_options_4202_ = lean_ctor_get(v_toCold_4201_, 2);
v_hasTrace_4203_ = lean_ctor_get_uint8(v_options_4202_, sizeof(void*)*1);
if (v_hasTrace_4203_ == 0)
{
goto v___jp_4190_;
}
else
{
lean_object* v_inheritedTraceOptions_4204_; lean_object* v___x_4205_; uint8_t v___x_4206_; 
v_inheritedTraceOptions_4204_ = lean_ctor_get(v_toCold_4201_, 11);
v___x_4205_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_4206_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4204_, v_options_4202_, v___x_4205_);
if (v___x_4206_ == 0)
{
goto v___jp_4190_;
}
else
{
lean_object* v_var_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; 
v_var_4207_ = lean_ctor_get(v___x_4189_, 0);
v___x_4208_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4209_ = l_Nat_reprFast(v_var_4207_);
v___x_4210_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4210_, 0, v___x_4209_);
v___x_4211_ = l_Lean_MessageData_ofFormat(v___x_4210_);
v___x_4212_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4212_, 0, v___x_4208_);
lean_ctor_set(v___x_4212_, 1, v___x_4211_);
v___x_4213_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4188_, v___x_4212_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_);
if (lean_ptr_tag(v___x_4213_) == 0)
{
lean_object* v_a_4214_; lean_object* v___x_4215_; 
v_a_4214_ = lean_ctor_get(v___x_4213_, 0);
lean_inc(v_a_4214_);
lean_dec_ref_known(v___x_4213_, 1);
lean_inc(v___x_4189_);
v___x_4215_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_4189_, v_fst_4171_, v_snd_4172_, v_fst_4167_, v_a_4214_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_);
v___y_4141_ = v___x_4215_;
goto v___jp_4140_;
}
else
{
lean_object* v_a_4216_; lean_object* v___x_4218_; uint8_t v_isShared_4219_; uint8_t v_isSharedCheck_4223_; 
lean_dec(v_snd_4172_);
lean_dec(v_fst_4171_);
lean_dec(v_fst_4167_);
lean_dec(v_a_4128_);
v_a_4216_ = lean_ctor_get(v___x_4213_, 0);
v_isSharedCheck_4223_ = !lean_is_exclusive(v___x_4213_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4218_ = v___x_4213_;
v_isShared_4219_ = v_isSharedCheck_4223_;
goto v_resetjp_4217_;
}
else
{
lean_inc(v_a_4216_);
lean_dec(v___x_4213_);
v___x_4218_ = lean_box(0);
v_isShared_4219_ = v_isSharedCheck_4223_;
goto v_resetjp_4217_;
}
v_resetjp_4217_:
{
lean_object* v___x_4221_; 
if (v_isShared_4219_ == 0)
{
v___x_4221_ = v___x_4218_;
goto v_reusejp_4220_;
}
else
{
lean_object* v_reuseFailAlloc_4222_; 
v_reuseFailAlloc_4222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4222_, 0, v_a_4216_);
v___x_4221_ = v_reuseFailAlloc_4222_;
goto v_reusejp_4220_;
}
v_reusejp_4220_:
{
return v___x_4221_;
}
}
}
}
}
}
}
v___jp_4224_:
{
uint8_t v___x_4225_; 
v___x_4225_ = lean_nat_dec_lt(v___x_4194_, v_fst_4171_);
if (v___x_4225_ == 0)
{
lean_dec(v___x_4194_);
goto v___jp_4177_;
}
else
{
lean_del_object(v___x_4174_);
lean_del_object(v___x_4169_);
lean_del_object(v___x_4164_);
goto v___jp_4196_;
}
}
v___jp_4226_:
{
if (v___x_4193_ == 0)
{
uint8_t v___x_4227_; 
v___x_4227_ = lean_unbox(v_snd_4172_);
if (v___x_4227_ == 0)
{
goto v___jp_4224_;
}
else
{
lean_dec(v___x_4194_);
goto v___jp_4177_;
}
}
else
{
uint8_t v___x_4228_; 
v___x_4228_ = lean_unbox(v_snd_4172_);
if (v___x_4228_ == 0)
{
lean_dec(v___x_4194_);
goto v___jp_4177_;
}
else
{
goto v___jp_4224_;
}
}
}
}
}
}
}
v___jp_4135_:
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
v___x_4137_ = lean_unsigned_to_nat(1u);
v___x_4138_ = lean_nat_add(v_a_4128_, v___x_4137_);
lean_dec(v_a_4128_);
v_a_4128_ = v___x_4138_;
v_b_4129_ = v_a_4136_;
goto _start;
}
v___jp_4140_:
{
if (lean_ptr_tag(v___y_4141_) == 0)
{
lean_object* v_a_4142_; lean_object* v___x_4144_; uint8_t v_isShared_4145_; uint8_t v_isSharedCheck_4151_; 
v_a_4142_ = lean_ctor_get(v___y_4141_, 0);
v_isSharedCheck_4151_ = !lean_is_exclusive(v___y_4141_);
if (v_isSharedCheck_4151_ == 0)
{
v___x_4144_ = v___y_4141_;
v_isShared_4145_ = v_isSharedCheck_4151_;
goto v_resetjp_4143_;
}
else
{
lean_inc(v_a_4142_);
lean_dec(v___y_4141_);
v___x_4144_ = lean_box(0);
v_isShared_4145_ = v_isSharedCheck_4151_;
goto v_resetjp_4143_;
}
v_resetjp_4143_:
{
if (lean_obj_tag(v_a_4142_) == 0)
{
lean_object* v_a_4146_; lean_object* v___x_4148_; 
lean_dec(v_a_4128_);
v_a_4146_ = lean_ctor_get(v_a_4142_, 0);
lean_inc(v_a_4146_);
lean_dec_ref_known(v_a_4142_, 1);
if (v_isShared_4145_ == 0)
{
lean_ctor_set(v___x_4144_, 0, v_a_4146_);
v___x_4148_ = v___x_4144_;
goto v_reusejp_4147_;
}
else
{
lean_object* v_reuseFailAlloc_4149_; 
v_reuseFailAlloc_4149_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4149_, 0, v_a_4146_);
v___x_4148_ = v_reuseFailAlloc_4149_;
goto v_reusejp_4147_;
}
v_reusejp_4147_:
{
return v___x_4148_;
}
}
else
{
lean_object* v_a_4150_; 
lean_del_object(v___x_4144_);
v_a_4150_ = lean_ctor_get(v_a_4142_, 0);
lean_inc(v_a_4150_);
lean_dec_ref_known(v_a_4142_, 1);
v_a_4136_ = v_a_4150_;
goto v___jp_4135_;
}
}
}
else
{
lean_object* v_a_4152_; lean_object* v___x_4154_; uint8_t v_isShared_4155_; uint8_t v_isSharedCheck_4159_; 
lean_dec(v_a_4128_);
v_a_4152_ = lean_ctor_get(v___y_4141_, 0);
v_isSharedCheck_4159_ = !lean_is_exclusive(v___y_4141_);
if (v_isSharedCheck_4159_ == 0)
{
v___x_4154_ = v___y_4141_;
v_isShared_4155_ = v_isSharedCheck_4159_;
goto v_resetjp_4153_;
}
else
{
lean_inc(v_a_4152_);
lean_dec(v___y_4141_);
v___x_4154_ = lean_box(0);
v_isShared_4155_ = v_isSharedCheck_4159_;
goto v_resetjp_4153_;
}
v_resetjp_4153_:
{
lean_object* v___x_4157_; 
if (v_isShared_4155_ == 0)
{
v___x_4157_ = v___x_4154_;
goto v_reusejp_4156_;
}
else
{
lean_object* v_reuseFailAlloc_4158_; 
v_reuseFailAlloc_4158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4158_, 0, v_a_4152_);
v___x_4157_ = v_reuseFailAlloc_4158_;
goto v_reusejp_4156_;
}
v_reusejp_4156_:
{
return v___x_4157_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___boxed(lean_object* v_upperBound_4234_, lean_object* v___y_4235_, lean_object* v_a_4236_, lean_object* v_b_4237_, lean_object* v___y_4238_, lean_object* v___y_4239_, lean_object* v___y_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_){
_start:
{
lean_object* v_res_4243_; 
v_res_4243_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v_upperBound_4234_, v___y_4235_, v_a_4236_, v_b_4237_, v___y_4238_, v___y_4239_, v___y_4240_, v___y_4241_);
lean_dec(v___y_4241_);
lean_dec_ref(v___y_4240_);
lean_dec(v___y_4239_);
lean_dec_ref(v___y_4238_);
lean_dec_ref(v___y_4235_);
lean_dec(v_upperBound_4234_);
return v_res_4243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(lean_object* v_as_4244_, size_t v_i_4245_, size_t v_stop_4246_, lean_object* v_b_4247_){
_start:
{
lean_object* v___y_4249_; uint8_t v___x_4253_; 
v___x_4253_ = lean_usize_dec_eq(v_i_4245_, v_stop_4246_);
if (v___x_4253_ == 0)
{
lean_object* v___x_4254_; uint8_t v___x_4255_; 
v___x_4254_ = lean_array_uget_borrowed(v_as_4244_, v_i_4245_);
v___x_4255_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(v___x_4254_);
if (v___x_4255_ == 0)
{
lean_object* v___x_4256_; 
lean_inc(v___x_4254_);
v___x_4256_ = lean_array_push(v_b_4247_, v___x_4254_);
v___y_4249_ = v___x_4256_;
goto v___jp_4248_;
}
else
{
v___y_4249_ = v_b_4247_;
goto v___jp_4248_;
}
}
else
{
return v_b_4247_;
}
v___jp_4248_:
{
size_t v___x_4250_; size_t v___x_4251_; 
v___x_4250_ = ((size_t)1ULL);
v___x_4251_ = lean_usize_add(v_i_4245_, v___x_4250_);
v_i_4245_ = v___x_4251_;
v_b_4247_ = v___y_4249_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4___boxed(lean_object* v_as_4257_, lean_object* v_i_4258_, lean_object* v_stop_4259_, lean_object* v_b_4260_){
_start:
{
size_t v_i_boxed_4261_; size_t v_stop_boxed_4262_; lean_object* v_res_4263_; 
v_i_boxed_4261_ = lean_unbox_usize(v_i_4258_);
lean_dec(v_i_4258_);
v_stop_boxed_4262_ = lean_unbox_usize(v_stop_4259_);
lean_dec(v_stop_4259_);
v_res_4263_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(v_as_4257_, v_i_boxed_4261_, v_stop_boxed_4262_, v_b_4260_);
lean_dec_ref(v_as_4257_);
return v_res_4263_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2(void){
_start:
{
lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4267_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1));
v___x_4268_ = l_Lean_MessageData_ofFormat(v___x_4267_);
return v___x_4268_;
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4269_ = lean_box(1);
v___x_4270_ = l_Lean_MessageData_ofFormat(v___x_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3(lean_object* v_a_4272_, lean_object* v_a_4273_){
_start:
{
if (!lean_is_scalar(v_a_4272_))
{
lean_object* v_head_4275_; lean_object* v_snd_4276_; lean_object* v_tail_4277_; lean_object* v___x_4279_; uint8_t v_isShared_4280_; uint8_t v_isSharedCheck_4324_; 
v_head_4275_ = lean_ctor_get(v_a_4272_, 0);
lean_inc(v_head_4275_);
v_snd_4276_ = lean_ctor_get(v_head_4275_, 1);
lean_inc(v_snd_4276_);
v_tail_4277_ = lean_ctor_get(v_a_4272_, 1);
v_isSharedCheck_4324_ = !lean_is_exclusive(v_a_4272_);
if (v_isSharedCheck_4324_ == 0)
{
lean_object* v_unused_4325_; 
v_unused_4325_ = lean_ctor_get(v_a_4272_, 0);
lean_dec(v_unused_4325_);
v___x_4279_ = v_a_4272_;
v_isShared_4280_ = v_isSharedCheck_4324_;
goto v_resetjp_4278_;
}
else
{
lean_inc(v_tail_4277_);
lean_dec(v_a_4272_);
v___x_4279_ = lean_box(0);
v_isShared_4280_ = v_isSharedCheck_4324_;
goto v_resetjp_4278_;
}
v_resetjp_4278_:
{
lean_object* v_fst_4281_; lean_object* v___x_4283_; uint8_t v_isShared_4284_; uint8_t v_isSharedCheck_4322_; 
v_fst_4281_ = lean_ctor_get(v_head_4275_, 0);
v_isSharedCheck_4322_ = !lean_is_exclusive(v_head_4275_);
if (v_isSharedCheck_4322_ == 0)
{
lean_object* v_unused_4323_; 
v_unused_4323_ = lean_ctor_get(v_head_4275_, 1);
lean_dec(v_unused_4323_);
v___x_4283_ = v_head_4275_;
v_isShared_4284_ = v_isSharedCheck_4322_;
goto v_resetjp_4282_;
}
else
{
lean_inc(v_fst_4281_);
lean_dec(v_head_4275_);
v___x_4283_ = lean_box(0);
v_isShared_4284_ = v_isSharedCheck_4322_;
goto v_resetjp_4282_;
}
v_resetjp_4282_:
{
lean_object* v_fst_4285_; lean_object* v_snd_4286_; lean_object* v___x_4288_; uint8_t v_isShared_4289_; uint8_t v_isSharedCheck_4321_; 
v_fst_4285_ = lean_ctor_get(v_snd_4276_, 0);
v_snd_4286_ = lean_ctor_get(v_snd_4276_, 1);
v_isSharedCheck_4321_ = !lean_is_exclusive(v_snd_4276_);
if (v_isSharedCheck_4321_ == 0)
{
v___x_4288_ = v_snd_4276_;
v_isShared_4289_ = v_isSharedCheck_4321_;
goto v_resetjp_4287_;
}
else
{
lean_inc(v_snd_4286_);
lean_inc(v_fst_4285_);
lean_dec(v_snd_4276_);
v___x_4288_ = lean_box(0);
v_isShared_4289_ = v_isSharedCheck_4321_;
goto v_resetjp_4287_;
}
v_resetjp_4287_:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___x_4295_; 
v___x_4290_ = l_Nat_reprFast(v_fst_4281_);
lean_dec(v_fst_4281_);
v___x_4291_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4291_, 0, v___x_4290_);
v___x_4292_ = l_Lean_MessageData_ofFormat(v___x_4291_);
v___x_4293_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2, &l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2_once, _init_l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2);
if (v_isShared_4289_ == 0)
{
lean_ctor_set_tag(v___x_4288_, 7);
lean_ctor_set(v___x_4288_, 1, v___x_4293_);
lean_ctor_set(v___x_4288_, 0, v___x_4292_);
v___x_4295_ = v___x_4288_;
goto v_reusejp_4294_;
}
else
{
lean_object* v_reuseFailAlloc_4320_; 
v_reuseFailAlloc_4320_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4320_, 0, v___x_4292_);
lean_ctor_set(v_reuseFailAlloc_4320_, 1, v___x_4293_);
v___x_4295_ = v_reuseFailAlloc_4320_;
goto v_reusejp_4294_;
}
v_reusejp_4294_:
{
lean_object* v___x_4296_; lean_object* v___x_4298_; 
v___x_4296_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3, &l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3_once, _init_l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3);
if (v_isShared_4284_ == 0)
{
lean_ctor_set_tag(v___x_4283_, 7);
lean_ctor_set(v___x_4283_, 1, v___x_4296_);
lean_ctor_set(v___x_4283_, 0, v___x_4295_);
v___x_4298_ = v___x_4283_;
goto v_reusejp_4297_;
}
else
{
lean_object* v_reuseFailAlloc_4319_; 
v_reuseFailAlloc_4319_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4319_, 0, v___x_4295_);
lean_ctor_set(v_reuseFailAlloc_4319_, 1, v___x_4296_);
v___x_4298_ = v_reuseFailAlloc_4319_;
goto v_reusejp_4297_;
}
v_reusejp_4297_:
{
lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___y_4305_; uint8_t v___x_4316_; 
v___x_4299_ = l_Nat_reprFast(v_fst_4285_);
lean_dec(v_fst_4285_);
v___x_4300_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4300_, 0, v___x_4299_);
v___x_4301_ = l_Lean_MessageData_ofFormat(v___x_4300_);
v___x_4302_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4302_, 0, v___x_4301_);
lean_ctor_set(v___x_4302_, 1, v___x_4293_);
v___x_4303_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4302_);
lean_ctor_set(v___x_4303_, 1, v___x_4296_);
v___x_4316_ = lean_unbox(v_snd_4286_);
lean_dec(v_snd_4286_);
if (v___x_4316_ == 0)
{
lean_object* v___x_4317_; 
v___x_4317_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__4));
v___y_4305_ = v___x_4317_;
goto v___jp_4304_;
}
else
{
lean_object* v___x_4318_; 
v___x_4318_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4));
v___y_4305_ = v___x_4318_;
goto v___jp_4304_;
}
v___jp_4304_:
{
lean_object* v___x_4306_; lean_object* v___x_4307_; lean_object* v___x_4308_; lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4313_; 
lean_inc_ref(v___y_4305_);
v___x_4306_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4306_, 0, v___y_4305_);
v___x_4307_ = l_Lean_MessageData_ofFormat(v___x_4306_);
v___x_4308_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4308_, 0, v___x_4303_);
lean_ctor_set(v___x_4308_, 1, v___x_4307_);
v___x_4309_ = l_Lean_MessageData_paren(v___x_4308_);
v___x_4310_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4310_, 0, v___x_4298_);
lean_ctor_set(v___x_4310_, 1, v___x_4309_);
v___x_4311_ = l_Lean_MessageData_paren(v___x_4310_);
if (v_isShared_4280_ == 0)
{
lean_ctor_set(v___x_4279_, 1, v_a_4273_);
lean_ctor_set(v___x_4279_, 0, v___x_4311_);
v___x_4313_ = v___x_4279_;
goto v_reusejp_4312_;
}
else
{
lean_object* v_reuseFailAlloc_4315_; 
v_reuseFailAlloc_4315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4315_, 0, v___x_4311_);
lean_ctor_set(v_reuseFailAlloc_4315_, 1, v_a_4273_);
v___x_4313_ = v_reuseFailAlloc_4315_;
goto v_reusejp_4312_;
}
v_reusejp_4312_:
{
v_a_4272_ = v_tail_4277_;
v_a_4273_ = v___x_4313_;
goto _start;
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
lean_object* v___x_4274_; 
v___x_4274_ = l_List_reverse___redArg(v_a_4273_);
return v___x_4274_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(size_t v_sz_4326_, size_t v_i_4327_, lean_object* v_bs_4328_){
_start:
{
uint8_t v___x_4329_; 
v___x_4329_ = lean_usize_dec_lt(v_i_4327_, v_sz_4326_);
if (v___x_4329_ == 0)
{
return v_bs_4328_;
}
else
{
lean_object* v_v_4330_; lean_object* v_var_4331_; lean_object* v___x_4332_; lean_object* v_bs_x27_4333_; lean_object* v___x_4334_; uint8_t v___x_4335_; lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v___x_4338_; size_t v___x_4339_; size_t v___x_4340_; lean_object* v___x_4341_; 
v_v_4330_ = lean_array_uget(v_bs_4328_, v_i_4327_);
v_var_4331_ = lean_ctor_get(v_v_4330_, 0);
lean_inc(v_var_4331_);
v___x_4332_ = lean_unsigned_to_nat(0u);
v_bs_x27_4333_ = lean_array_uset(v_bs_4328_, v_i_4327_, v___x_4332_);
v___x_4334_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v_v_4330_);
v___x_4335_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v_v_4330_);
lean_dec(v_v_4330_);
v___x_4336_ = lean_box(v___x_4335_);
v___x_4337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4337_, 0, v___x_4334_);
lean_ctor_set(v___x_4337_, 1, v___x_4336_);
v___x_4338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4338_, 0, v_var_4331_);
lean_ctor_set(v___x_4338_, 1, v___x_4337_);
v___x_4339_ = ((size_t)1ULL);
v___x_4340_ = lean_usize_add(v_i_4327_, v___x_4339_);
v___x_4341_ = lean_array_uset(v_bs_x27_4333_, v_i_4327_, v___x_4338_);
v_i_4327_ = v___x_4340_;
v_bs_4328_ = v___x_4341_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2___boxed(lean_object* v_sz_4343_, lean_object* v_i_4344_, lean_object* v_bs_4345_){
_start:
{
size_t v_sz_boxed_4346_; size_t v_i_boxed_4347_; lean_object* v_res_4348_; 
v_sz_boxed_4346_ = lean_unbox_usize(v_sz_4343_);
lean_dec(v_sz_4343_);
v_i_boxed_4347_ = lean_unbox_usize(v_i_4344_);
lean_dec(v_i_4344_);
v_res_4348_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(v_sz_boxed_4346_, v_i_boxed_4347_, v_bs_4345_);
return v_res_4348_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1(void){
_start:
{
lean_object* v___x_4350_; lean_object* v___x_4351_; 
v___x_4350_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__0));
v___x_4351_ = l_Lean_stringToMessageData(v___x_4350_);
return v___x_4351_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4(void){
_start:
{
lean_object* v___x_4355_; lean_object* v___x_4356_; 
v___x_4355_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__3));
v___x_4356_ = l_Lean_stringToMessageData(v___x_4355_);
return v___x_4356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(lean_object* v_data_4357_, lean_object* v_a_4358_, lean_object* v_a_4359_, lean_object* v_a_4360_, lean_object* v_a_4361_){
_start:
{
lean_object* v___x_4363_; lean_object* v___y_4365_; lean_object* v___y_4366_; lean_object* v_bestIdx_4369_; lean_object* v___y_4371_; lean_object* v___y_4372_; lean_object* v___y_4373_; lean_object* v___y_4374_; lean_object* v___y_4375_; lean_object* v___y_4376_; lean_object* v___y_4377_; lean_object* v___y_4497_; lean_object* v___x_4521_; lean_object* v___x_4522_; uint8_t v___x_4523_; 
v___x_4363_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default));
v_bestIdx_4369_ = lean_unsigned_to_nat(0u);
v___x_4521_ = lean_array_get_size(v_data_4357_);
v___x_4522_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0));
v___x_4523_ = lean_nat_dec_lt(v_bestIdx_4369_, v___x_4521_);
if (v___x_4523_ == 0)
{
v___y_4497_ = v___x_4522_;
goto v___jp_4496_;
}
else
{
size_t v___x_4524_; size_t v___x_4525_; lean_object* v___x_4526_; 
v___x_4524_ = ((size_t)0ULL);
v___x_4525_ = lean_usize_of_nat(v___x_4521_);
v___x_4526_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(v_data_4357_, v___x_4524_, v___x_4525_, v___x_4522_);
v___y_4497_ = v___x_4526_;
goto v___jp_4496_;
}
v___jp_4364_:
{
lean_object* v___x_4367_; lean_object* v___x_4368_; 
v___x_4367_ = lean_array_get(v___x_4363_, v___y_4365_, v___y_4366_);
lean_dec(v___y_4366_);
lean_dec_ref(v___y_4365_);
v___x_4368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4368_, 0, v___x_4367_);
return v___x_4368_;
}
v___jp_4370_:
{
lean_object* v___x_4378_; lean_object* v___x_4379_; uint8_t v___x_4380_; 
v___x_4378_ = lean_array_get_borrowed(v___x_4363_, v___y_4371_, v_bestIdx_4369_);
v___x_4379_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v___x_4378_);
v___x_4380_ = lean_nat_dec_eq(v___x_4379_, v_bestIdx_4369_);
if (v___x_4380_ == 0)
{
lean_object* v___x_4381_; lean_object* v___x_4382_; uint8_t v___x_4383_; lean_object* v___x_4384_; lean_object* v___x_4385_; lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4388_; lean_object* v___x_4389_; 
v___x_4381_ = lean_unsigned_to_nat(1u);
v___x_4382_ = lean_array_get_size(v___y_4371_);
v___x_4383_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v___x_4378_);
v___x_4384_ = lean_box(0);
v___x_4385_ = lean_box(v___x_4383_);
v___x_4386_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4386_, 0, v___x_4379_);
lean_ctor_set(v___x_4386_, 1, v___x_4385_);
v___x_4387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4387_, 0, v_bestIdx_4369_);
lean_ctor_set(v___x_4387_, 1, v___x_4386_);
v___x_4388_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4388_, 0, v___x_4384_);
lean_ctor_set(v___x_4388_, 1, v___x_4387_);
v___x_4389_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v___x_4382_, v___y_4371_, v___x_4381_, v___x_4388_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_);
if (lean_ptr_tag(v___x_4389_) == 0)
{
lean_object* v_a_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4444_; 
v_a_4390_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4444_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4444_ == 0)
{
v___x_4392_ = v___x_4389_;
v_isShared_4393_ = v_isSharedCheck_4444_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_a_4390_);
lean_dec(v___x_4389_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4444_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v_fst_4394_; 
v_fst_4394_ = lean_ctor_get(v_a_4390_, 0);
if (!lean_is_scalar(v_fst_4394_))
{
lean_object* v_val_4440_; lean_object* v___x_4442_; 
lean_inc_ref(v_fst_4394_);
lean_dec(v_a_4390_);
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
v_val_4440_ = lean_ctor_get(v_fst_4394_, 0);
lean_inc(v_val_4440_);
lean_dec_ref_known(v_fst_4394_, 1);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 0, v_val_4440_);
v___x_4442_ = v___x_4392_;
goto v_reusejp_4441_;
}
else
{
lean_object* v_reuseFailAlloc_4443_; 
v_reuseFailAlloc_4443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4443_, 0, v_val_4440_);
v___x_4442_ = v_reuseFailAlloc_4443_;
goto v_reusejp_4441_;
}
v_reusejp_4441_:
{
return v___x_4442_;
}
}
else
{
lean_object* v_snd_4395_; lean_object* v___x_4397_; uint8_t v_isShared_4398_; uint8_t v_isSharedCheck_4438_; 
lean_del_object(v___x_4392_);
v_snd_4395_ = lean_ctor_get(v_a_4390_, 1);
v_isSharedCheck_4438_ = !lean_is_exclusive(v_a_4390_);
if (v_isSharedCheck_4438_ == 0)
{
lean_object* v_unused_4439_; 
v_unused_4439_ = lean_ctor_get(v_a_4390_, 0);
lean_dec(v_unused_4439_);
v___x_4397_ = v_a_4390_;
v_isShared_4398_ = v_isSharedCheck_4438_;
goto v_resetjp_4396_;
}
else
{
lean_inc(v_snd_4395_);
lean_dec(v_a_4390_);
v___x_4397_ = lean_box(0);
v_isShared_4398_ = v_isSharedCheck_4438_;
goto v_resetjp_4396_;
}
v_resetjp_4396_:
{
lean_object* v_fst_4399_; lean_object* v___x_4401_; uint8_t v_isShared_4402_; uint8_t v_isSharedCheck_4436_; 
v_fst_4399_ = lean_ctor_get(v_snd_4395_, 0);
v_isSharedCheck_4436_ = !lean_is_exclusive(v_snd_4395_);
if (v_isSharedCheck_4436_ == 0)
{
lean_object* v_unused_4437_; 
v_unused_4437_ = lean_ctor_get(v_snd_4395_, 1);
lean_dec(v_unused_4437_);
v___x_4401_ = v_snd_4395_;
v_isShared_4402_ = v_isSharedCheck_4436_;
goto v_resetjp_4400_;
}
else
{
lean_inc(v_fst_4399_);
lean_dec(v_snd_4395_);
v___x_4401_ = lean_box(0);
v_isShared_4402_ = v_isSharedCheck_4436_;
goto v_resetjp_4400_;
}
v_resetjp_4400_:
{
lean_object* v___x_4403_; 
lean_inc_ref(v___y_4373_);
lean_inc(v___y_4377_);
lean_inc_ref(v___y_4376_);
lean_inc(v___y_4375_);
lean_inc_ref(v___y_4374_);
v___x_4403_ = lean_apply_5(v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_, lean_box(0));
if (lean_ptr_tag(v___x_4403_) == 0)
{
lean_object* v_a_4404_; uint8_t v___x_4405_; 
v_a_4404_ = lean_ctor_get(v___x_4403_, 0);
lean_inc(v_a_4404_);
lean_dec_ref_known(v___x_4403_, 1);
v___x_4405_ = lean_unbox(v_a_4404_);
lean_dec(v_a_4404_);
if (v___x_4405_ == 0)
{
lean_del_object(v___x_4401_);
lean_del_object(v___x_4397_);
lean_dec(v___y_4372_);
v___y_4365_ = v___y_4371_;
v___y_4366_ = v_fst_4399_;
goto v___jp_4364_;
}
else
{
lean_object* v___x_4406_; lean_object* v_var_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4410_; lean_object* v___x_4411_; lean_object* v___x_4413_; 
v___x_4406_ = lean_array_get_borrowed(v___x_4363_, v___y_4371_, v_fst_4399_);
v_var_4407_ = lean_ctor_get(v___x_4406_, 0);
v___x_4408_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4409_ = l_Nat_reprFast(v_var_4407_);
v___x_4410_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4410_, 0, v___x_4409_);
v___x_4411_ = l_Lean_MessageData_ofFormat(v___x_4410_);
if (v_isShared_4402_ == 0)
{
lean_ctor_set_tag(v___x_4401_, 7);
lean_ctor_set(v___x_4401_, 1, v___x_4411_);
lean_ctor_set(v___x_4401_, 0, v___x_4408_);
v___x_4413_ = v___x_4401_;
goto v_reusejp_4412_;
}
else
{
lean_object* v_reuseFailAlloc_4427_; 
v_reuseFailAlloc_4427_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4427_, 0, v___x_4408_);
lean_ctor_set(v_reuseFailAlloc_4427_, 1, v___x_4411_);
v___x_4413_ = v_reuseFailAlloc_4427_;
goto v_reusejp_4412_;
}
v_reusejp_4412_:
{
lean_object* v___x_4414_; lean_object* v___x_4416_; 
v___x_4414_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1);
if (v_isShared_4398_ == 0)
{
lean_ctor_set_tag(v___x_4397_, 7);
lean_ctor_set(v___x_4397_, 1, v___x_4414_);
lean_ctor_set(v___x_4397_, 0, v___x_4413_);
v___x_4416_ = v___x_4397_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4426_; 
v_reuseFailAlloc_4426_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4426_, 0, v___x_4413_);
lean_ctor_set(v_reuseFailAlloc_4426_, 1, v___x_4414_);
v___x_4416_ = v_reuseFailAlloc_4426_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
lean_object* v___x_4417_; 
v___x_4417_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v___y_4372_, v___x_4416_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_);
if (lean_ptr_tag(v___x_4417_) == 0)
{
lean_dec_ref_known(v___x_4417_, 1);
v___y_4365_ = v___y_4371_;
v___y_4366_ = v_fst_4399_;
goto v___jp_4364_;
}
else
{
lean_object* v_a_4418_; lean_object* v___x_4420_; uint8_t v_isShared_4421_; uint8_t v_isSharedCheck_4425_; 
lean_dec(v_fst_4399_);
lean_dec_ref(v___y_4371_);
v_a_4418_ = lean_ctor_get(v___x_4417_, 0);
v_isSharedCheck_4425_ = !lean_is_exclusive(v___x_4417_);
if (v_isSharedCheck_4425_ == 0)
{
v___x_4420_ = v___x_4417_;
v_isShared_4421_ = v_isSharedCheck_4425_;
goto v_resetjp_4419_;
}
else
{
lean_inc(v_a_4418_);
lean_dec(v___x_4417_);
v___x_4420_ = lean_box(0);
v_isShared_4421_ = v_isSharedCheck_4425_;
goto v_resetjp_4419_;
}
v_resetjp_4419_:
{
lean_object* v___x_4423_; 
if (v_isShared_4421_ == 0)
{
v___x_4423_ = v___x_4420_;
goto v_reusejp_4422_;
}
else
{
lean_object* v_reuseFailAlloc_4424_; 
v_reuseFailAlloc_4424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4424_, 0, v_a_4418_);
v___x_4423_ = v_reuseFailAlloc_4424_;
goto v_reusejp_4422_;
}
v_reusejp_4422_:
{
return v___x_4423_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4435_; 
lean_del_object(v___x_4401_);
lean_dec(v_fst_4399_);
lean_del_object(v___x_4397_);
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
v_a_4428_ = lean_ctor_get(v___x_4403_, 0);
v_isSharedCheck_4435_ = !lean_is_exclusive(v___x_4403_);
if (v_isSharedCheck_4435_ == 0)
{
v___x_4430_ = v___x_4403_;
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_a_4428_);
lean_dec(v___x_4403_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4433_; 
if (v_isShared_4431_ == 0)
{
v___x_4433_ = v___x_4430_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4434_; 
v_reuseFailAlloc_4434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4434_, 0, v_a_4428_);
v___x_4433_ = v_reuseFailAlloc_4434_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
return v___x_4433_;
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
lean_object* v_a_4445_; lean_object* v___x_4447_; uint8_t v_isShared_4448_; uint8_t v_isSharedCheck_4452_; 
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
v_a_4445_ = lean_ctor_get(v___x_4389_, 0);
v_isSharedCheck_4452_ = !lean_is_exclusive(v___x_4389_);
if (v_isSharedCheck_4452_ == 0)
{
v___x_4447_ = v___x_4389_;
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
else
{
lean_inc(v_a_4445_);
lean_dec(v___x_4389_);
v___x_4447_ = lean_box(0);
v_isShared_4448_ = v_isSharedCheck_4452_;
goto v_resetjp_4446_;
}
v_resetjp_4446_:
{
lean_object* v___x_4450_; 
if (v_isShared_4448_ == 0)
{
v___x_4450_ = v___x_4447_;
goto v_reusejp_4449_;
}
else
{
lean_object* v_reuseFailAlloc_4451_; 
v_reuseFailAlloc_4451_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4451_, 0, v_a_4445_);
v___x_4450_ = v_reuseFailAlloc_4451_;
goto v_reusejp_4449_;
}
v_reusejp_4449_:
{
return v___x_4450_;
}
}
}
}
else
{
lean_object* v___x_4453_; 
lean_inc(v___x_4378_);
lean_dec(v___x_4379_);
lean_dec_ref(v___y_4371_);
lean_inc_ref(v___y_4373_);
lean_inc(v___y_4377_);
lean_inc_ref(v___y_4376_);
lean_inc(v___y_4375_);
lean_inc_ref(v___y_4374_);
v___x_4453_ = lean_apply_5(v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_, lean_box(0));
if (lean_ptr_tag(v___x_4453_) == 0)
{
lean_object* v_a_4454_; lean_object* v___x_4456_; uint8_t v_isShared_4457_; uint8_t v_isSharedCheck_4487_; 
v_a_4454_ = lean_ctor_get(v___x_4453_, 0);
v_isSharedCheck_4487_ = !lean_is_exclusive(v___x_4453_);
if (v_isSharedCheck_4487_ == 0)
{
v___x_4456_ = v___x_4453_;
v_isShared_4457_ = v_isSharedCheck_4487_;
goto v_resetjp_4455_;
}
else
{
lean_inc(v_a_4454_);
lean_dec(v___x_4453_);
v___x_4456_ = lean_box(0);
v_isShared_4457_ = v_isSharedCheck_4487_;
goto v_resetjp_4455_;
}
v_resetjp_4455_:
{
uint8_t v___x_4458_; 
v___x_4458_ = lean_unbox(v_a_4454_);
lean_dec(v_a_4454_);
if (v___x_4458_ == 0)
{
lean_object* v___x_4460_; 
lean_dec(v___y_4372_);
if (v_isShared_4457_ == 0)
{
lean_ctor_set(v___x_4456_, 0, v___x_4378_);
v___x_4460_ = v___x_4456_;
goto v_reusejp_4459_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v___x_4378_);
v___x_4460_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4459_;
}
v_reusejp_4459_:
{
return v___x_4460_;
}
}
else
{
lean_object* v_var_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; 
lean_del_object(v___x_4456_);
v_var_4462_ = lean_ctor_get(v___x_4378_, 0);
v___x_4463_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4464_ = l_Nat_reprFast(v_var_4462_);
v___x_4465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4465_, 0, v___x_4464_);
v___x_4466_ = l_Lean_MessageData_ofFormat(v___x_4465_);
v___x_4467_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4467_, 0, v___x_4463_);
lean_ctor_set(v___x_4467_, 1, v___x_4466_);
v___x_4468_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1);
v___x_4469_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4467_);
lean_ctor_set(v___x_4469_, 1, v___x_4468_);
v___x_4470_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v___y_4372_, v___x_4469_, v___y_4374_, v___y_4375_, v___y_4376_, v___y_4377_);
if (lean_ptr_tag(v___x_4470_) == 0)
{
lean_object* v___x_4472_; uint8_t v_isShared_4473_; uint8_t v_isSharedCheck_4477_; 
v_isSharedCheck_4477_ = !lean_is_exclusive(v___x_4470_);
if (v_isSharedCheck_4477_ == 0)
{
lean_object* v_unused_4478_; 
v_unused_4478_ = lean_ctor_get(v___x_4470_, 0);
lean_dec(v_unused_4478_);
v___x_4472_ = v___x_4470_;
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
else
{
lean_dec(v___x_4470_);
v___x_4472_ = lean_box(0);
v_isShared_4473_ = v_isSharedCheck_4477_;
goto v_resetjp_4471_;
}
v_resetjp_4471_:
{
lean_object* v___x_4475_; 
if (v_isShared_4473_ == 0)
{
lean_ctor_set(v___x_4472_, 0, v___x_4378_);
v___x_4475_ = v___x_4472_;
goto v_reusejp_4474_;
}
else
{
lean_object* v_reuseFailAlloc_4476_; 
v_reuseFailAlloc_4476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4476_, 0, v___x_4378_);
v___x_4475_ = v_reuseFailAlloc_4476_;
goto v_reusejp_4474_;
}
v_reusejp_4474_:
{
return v___x_4475_;
}
}
}
else
{
lean_object* v_a_4479_; lean_object* v___x_4481_; uint8_t v_isShared_4482_; uint8_t v_isSharedCheck_4486_; 
lean_dec(v___x_4378_);
v_a_4479_ = lean_ctor_get(v___x_4470_, 0);
v_isSharedCheck_4486_ = !lean_is_exclusive(v___x_4470_);
if (v_isSharedCheck_4486_ == 0)
{
v___x_4481_ = v___x_4470_;
v_isShared_4482_ = v_isSharedCheck_4486_;
goto v_resetjp_4480_;
}
else
{
lean_inc(v_a_4479_);
lean_dec(v___x_4470_);
v___x_4481_ = lean_box(0);
v_isShared_4482_ = v_isSharedCheck_4486_;
goto v_resetjp_4480_;
}
v_resetjp_4480_:
{
lean_object* v___x_4484_; 
if (v_isShared_4482_ == 0)
{
v___x_4484_ = v___x_4481_;
goto v_reusejp_4483_;
}
else
{
lean_object* v_reuseFailAlloc_4485_; 
v_reuseFailAlloc_4485_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4485_, 0, v_a_4479_);
v___x_4484_ = v_reuseFailAlloc_4485_;
goto v_reusejp_4483_;
}
v_reusejp_4483_:
{
return v___x_4484_;
}
}
}
}
}
}
else
{
lean_object* v_a_4488_; lean_object* v___x_4490_; uint8_t v_isShared_4491_; uint8_t v_isSharedCheck_4495_; 
lean_dec(v___x_4378_);
lean_dec(v___y_4372_);
v_a_4488_ = lean_ctor_get(v___x_4453_, 0);
v_isSharedCheck_4495_ = !lean_is_exclusive(v___x_4453_);
if (v_isSharedCheck_4495_ == 0)
{
v___x_4490_ = v___x_4453_;
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
else
{
lean_inc(v_a_4488_);
lean_dec(v___x_4453_);
v___x_4490_ = lean_box(0);
v_isShared_4491_ = v_isSharedCheck_4495_;
goto v_resetjp_4489_;
}
v_resetjp_4489_:
{
lean_object* v___x_4493_; 
if (v_isShared_4491_ == 0)
{
v___x_4493_ = v___x_4490_;
goto v_reusejp_4492_;
}
else
{
lean_object* v_reuseFailAlloc_4494_; 
v_reuseFailAlloc_4494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4494_, 0, v_a_4488_);
v___x_4493_ = v_reuseFailAlloc_4494_;
goto v_reusejp_4492_;
}
v_reusejp_4492_:
{
return v___x_4493_;
}
}
}
}
}
v___jp_4496_:
{
lean_object* v_cls_4498_; lean_object* v___f_4499_; lean_object* v___x_4500_; lean_object* v_a_4501_; uint8_t v___x_4502_; 
v_cls_4498_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___f_4499_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__2));
v___x_4500_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(v_cls_4498_, v_a_4358_, v_a_4359_, v_a_4360_, v_a_4361_);
v_a_4501_ = lean_ctor_get(v___x_4500_, 0);
lean_inc(v_a_4501_);
lean_dec_ref(v___x_4500_);
v___x_4502_ = lean_unbox(v_a_4501_);
lean_dec(v_a_4501_);
if (v___x_4502_ == 0)
{
v___y_4371_ = v___y_4497_;
v___y_4372_ = v_cls_4498_;
v___y_4373_ = v___f_4499_;
v___y_4374_ = v_a_4358_;
v___y_4375_ = v_a_4359_;
v___y_4376_ = v_a_4360_;
v___y_4377_ = v_a_4361_;
goto v___jp_4370_;
}
else
{
lean_object* v___x_4503_; size_t v_sz_4504_; size_t v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; 
v___x_4503_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4);
v_sz_4504_ = lean_array_size(v___y_4497_);
v___x_4505_ = ((size_t)0ULL);
lean_inc_ref(v___y_4497_);
v___x_4506_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(v_sz_4504_, v___x_4505_, v___y_4497_);
v___x_4507_ = lean_array_to_list(v___x_4506_);
v___x_4508_ = lean_box(0);
v___x_4509_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3(v___x_4507_, v___x_4508_);
v___x_4510_ = l_Lean_MessageData_ofList(v___x_4509_);
v___x_4511_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4511_, 0, v___x_4503_);
lean_ctor_set(v___x_4511_, 1, v___x_4510_);
v___x_4512_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4498_, v___x_4511_, v_a_4358_, v_a_4359_, v_a_4360_, v_a_4361_);
if (lean_ptr_tag(v___x_4512_) == 0)
{
lean_dec_ref_known(v___x_4512_, 1);
v___y_4371_ = v___y_4497_;
v___y_4372_ = v_cls_4498_;
v___y_4373_ = v___f_4499_;
v___y_4374_ = v_a_4358_;
v___y_4375_ = v_a_4359_;
v___y_4376_ = v_a_4360_;
v___y_4377_ = v_a_4361_;
goto v___jp_4370_;
}
else
{
lean_object* v_a_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4520_; 
lean_dec_ref(v___y_4497_);
v_a_4513_ = lean_ctor_get(v___x_4512_, 0);
v_isSharedCheck_4520_ = !lean_is_exclusive(v___x_4512_);
if (v_isSharedCheck_4520_ == 0)
{
v___x_4515_ = v___x_4512_;
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_a_4513_);
lean_dec(v___x_4512_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4520_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4518_; 
if (v_isShared_4516_ == 0)
{
v___x_4518_ = v___x_4515_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4519_; 
v_reuseFailAlloc_4519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4519_, 0, v_a_4513_);
v___x_4518_ = v_reuseFailAlloc_4519_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
return v___x_4518_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___boxed(lean_object* v_data_4527_, lean_object* v_a_4528_, lean_object* v_a_4529_, lean_object* v_a_4530_, lean_object* v_a_4531_, lean_object* v_a_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(v_data_4527_, v_a_4528_, v_a_4529_, v_a_4530_, v_a_4531_);
lean_dec(v_a_4531_);
lean_dec_ref(v_a_4530_);
lean_dec(v_a_4529_);
lean_dec_ref(v_a_4528_);
lean_dec_ref(v_data_4527_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(lean_object* v_upperBound_4534_, lean_object* v___y_4535_, lean_object* v_inst_4536_, lean_object* v_R_4537_, lean_object* v_a_4538_, lean_object* v_b_4539_, lean_object* v_c_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_){
_start:
{
lean_object* v___x_4546_; 
v___x_4546_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v_upperBound_4534_, v___y_4535_, v_a_4538_, v_b_4539_, v___y_4541_, v___y_4542_, v___y_4543_, v___y_4544_);
return v___x_4546_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___boxed(lean_object* v_upperBound_4547_, lean_object* v___y_4548_, lean_object* v_inst_4549_, lean_object* v_R_4550_, lean_object* v_a_4551_, lean_object* v_b_4552_, lean_object* v_c_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_, lean_object* v___y_4557_, lean_object* v___y_4558_){
_start:
{
lean_object* v_res_4559_; 
v_res_4559_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(v_upperBound_4547_, v___y_4548_, v_inst_4549_, v_R_4550_, v_a_4551_, v_b_4552_, v_c_4553_, v___y_4554_, v___y_4555_, v___y_4556_, v___y_4557_);
lean_dec(v___y_4557_);
lean_dec_ref(v___y_4556_);
lean_dec(v___y_4555_);
lean_dec_ref(v___y_4554_);
lean_dec_ref(v___y_4548_);
lean_dec(v_upperBound_4547_);
return v_res_4559_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(lean_object* v_snd_4560_, lean_object* v_fst_4561_, lean_object* v_as_x27_4562_, lean_object* v_b_4563_){
_start:
{
if (!lean_is_scalar(v_as_x27_4562_))
{
lean_object* v_head_4566_; lean_object* v_tail_4567_; lean_object* v_fst_4568_; lean_object* v_snd_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; 
v_head_4566_ = lean_ctor_get(v_as_x27_4562_, 0);
v_tail_4567_ = lean_ctor_get(v_as_x27_4562_, 1);
v_fst_4568_ = lean_ctor_get(v_head_4566_, 0);
v_snd_4569_ = lean_ctor_get(v_head_4566_, 1);
v___x_4570_ = lean_int_neg(v_snd_4560_);
lean_inc(v_fst_4568_);
lean_inc_ref(v_fst_4561_);
lean_inc(v_snd_4569_);
v___x_4571_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v_snd_4569_, v_fst_4561_, v___x_4570_, v_fst_4568_);
v___x_4572_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v___x_4571_);
v___x_4573_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_b_4563_, v___x_4572_);
v_as_x27_4562_ = v_tail_4567_;
v_b_4563_ = v___x_4573_;
goto _start;
}
else
{
lean_object* v___x_4565_; 
lean_dec_ref(v_fst_4561_);
v___x_4565_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4565_, 0, v_b_4563_);
return v___x_4565_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg___boxed(lean_object* v_snd_4575_, lean_object* v_fst_4576_, lean_object* v_as_x27_4577_, lean_object* v_b_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v_res_4580_; 
v_res_4580_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4575_, v_fst_4576_, v_as_x27_4577_, v_b_4578_);
lean_dec(v_as_x27_4577_);
lean_dec(v_snd_4575_);
return v_res_4580_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(lean_object* v_upperBounds_4581_, lean_object* v_as_x27_4582_, lean_object* v_b_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_, lean_object* v___y_4587_){
_start:
{
if (!lean_is_scalar(v_as_x27_4582_))
{
lean_object* v_head_4590_; lean_object* v_tail_4591_; lean_object* v_fst_4592_; lean_object* v_snd_4593_; lean_object* v___x_4594_; lean_object* v_a_4595_; 
v_head_4590_ = lean_ctor_get(v_as_x27_4582_, 0);
v_tail_4591_ = lean_ctor_get(v_as_x27_4582_, 1);
v_fst_4592_ = lean_ctor_get(v_head_4590_, 0);
v_snd_4593_ = lean_ctor_get(v_head_4590_, 1);
lean_inc(v_fst_4592_);
v___x_4594_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4593_, v_fst_4592_, v_upperBounds_4581_, v_b_4583_);
v_a_4595_ = lean_ctor_get(v___x_4594_, 0);
lean_inc(v_a_4595_);
lean_dec_ref(v___x_4594_);
v_as_x27_4582_ = v_tail_4591_;
v_b_4583_ = v_a_4595_;
goto _start;
}
else
{
lean_object* v___x_4589_; 
v___x_4589_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4589_, 0, v_b_4583_);
return v___x_4589_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg___boxed(lean_object* v_upperBounds_4597_, lean_object* v_as_x27_4598_, lean_object* v_b_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_){
_start:
{
lean_object* v_res_4605_; 
v_res_4605_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4597_, v_as_x27_4598_, v_b_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_);
lean_dec(v___y_4603_);
lean_dec_ref(v___y_4602_);
lean_dec(v___y_4601_);
lean_dec_ref(v___y_4600_);
lean_dec(v_as_x27_4598_);
lean_dec(v_upperBounds_4597_);
return v_res_4605_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(lean_object* v_as_x27_4606_, lean_object* v_b_4607_){
_start:
{
if (!lean_is_scalar(v_as_x27_4606_))
{
lean_object* v_head_4610_; lean_object* v_tail_4611_; lean_object* v___x_4612_; 
v_head_4610_ = lean_ctor_get(v_as_x27_4606_, 0);
v_tail_4611_ = lean_ctor_get(v_as_x27_4606_, 1);
lean_inc(v_head_4610_);
v___x_4612_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_b_4607_, v_head_4610_);
v_as_x27_4606_ = v_tail_4611_;
v_b_4607_ = v___x_4612_;
goto _start;
}
else
{
lean_object* v___x_4609_; 
v___x_4609_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4609_, 0, v_b_4607_);
return v___x_4609_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg___boxed(lean_object* v_as_x27_4614_, lean_object* v_b_4615_, lean_object* v___y_4616_){
_start:
{
lean_object* v_res_4617_; 
v_res_4617_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_as_x27_4614_, v_b_4615_);
lean_dec(v_as_x27_4614_);
return v_res_4617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(lean_object* v_p_4618_, lean_object* v_a_4619_, lean_object* v_a_4620_, lean_object* v_a_4621_, lean_object* v_a_4622_){
_start:
{
lean_object* v_data_4624_; lean_object* v___x_4625_; 
lean_inc_ref(v_p_4618_);
v_data_4624_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData(v_p_4618_);
v___x_4625_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(v_data_4624_, v_a_4619_, v_a_4620_, v_a_4621_, v_a_4622_);
lean_dec_ref(v_data_4624_);
if (lean_ptr_tag(v___x_4625_) == 0)
{
lean_object* v_a_4626_; lean_object* v_irrelevant_4627_; lean_object* v_lowerBounds_4628_; lean_object* v_upperBounds_4629_; lean_object* v_assumptions_4630_; lean_object* v_eliminations_4631_; lean_object* v___x_4633_; uint8_t v_isShared_4634_; uint8_t v_isSharedCheck_4646_; 
v_a_4626_ = lean_ctor_get(v___x_4625_, 0);
lean_inc(v_a_4626_);
lean_dec_ref_known(v___x_4625_, 1);
v_irrelevant_4627_ = lean_ctor_get(v_a_4626_, 1);
lean_inc(v_irrelevant_4627_);
v_lowerBounds_4628_ = lean_ctor_get(v_a_4626_, 2);
lean_inc(v_lowerBounds_4628_);
v_upperBounds_4629_ = lean_ctor_get(v_a_4626_, 3);
lean_inc(v_upperBounds_4629_);
lean_dec(v_a_4626_);
v_assumptions_4630_ = lean_ctor_get(v_p_4618_, 0);
v_eliminations_4631_ = lean_ctor_get(v_p_4618_, 4);
v_isSharedCheck_4646_ = !lean_is_exclusive(v_p_4618_);
if (v_isSharedCheck_4646_ == 0)
{
lean_object* v_unused_4647_; lean_object* v_unused_4648_; lean_object* v_unused_4649_; lean_object* v_unused_4650_; lean_object* v_unused_4651_; 
v_unused_4647_ = lean_ctor_get(v_p_4618_, 6);
lean_dec(v_unused_4647_);
v_unused_4648_ = lean_ctor_get(v_p_4618_, 5);
lean_dec(v_unused_4648_);
v_unused_4649_ = lean_ctor_get(v_p_4618_, 3);
lean_dec(v_unused_4649_);
v_unused_4650_ = lean_ctor_get(v_p_4618_, 2);
lean_dec(v_unused_4650_);
v_unused_4651_ = lean_ctor_get(v_p_4618_, 1);
lean_dec(v_unused_4651_);
v___x_4633_ = v_p_4618_;
v_isShared_4634_ = v_isSharedCheck_4646_;
goto v_resetjp_4632_;
}
else
{
lean_inc(v_eliminations_4631_);
lean_inc(v_assumptions_4630_);
lean_dec(v_p_4618_);
v___x_4633_ = lean_box(0);
v_isShared_4634_ = v_isSharedCheck_4646_;
goto v_resetjp_4632_;
}
v_resetjp_4632_:
{
lean_object* v___x_4635_; lean_object* v___x_4636_; uint8_t v___x_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; lean_object* v___x_4641_; 
v___x_4635_ = lean_unsigned_to_nat(0u);
v___x_4636_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2);
v___x_4637_ = 1;
v___x_4638_ = lean_box(0);
v___x_4639_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3);
if (v_isShared_4634_ == 0)
{
lean_ctor_set(v___x_4633_, 6, v___x_4639_);
lean_ctor_set(v___x_4633_, 5, v___x_4638_);
lean_ctor_set(v___x_4633_, 3, v___x_4636_);
lean_ctor_set(v___x_4633_, 2, v___x_4636_);
lean_ctor_set(v___x_4633_, 1, v___x_4635_);
v___x_4641_ = v___x_4633_;
goto v_reusejp_4640_;
}
else
{
lean_object* v_reuseFailAlloc_4645_; 
v_reuseFailAlloc_4645_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4645_, 0, v_assumptions_4630_);
lean_ctor_set(v_reuseFailAlloc_4645_, 1, v___x_4635_);
lean_ctor_set(v_reuseFailAlloc_4645_, 2, v___x_4636_);
lean_ctor_set(v_reuseFailAlloc_4645_, 3, v___x_4636_);
lean_ctor_set(v_reuseFailAlloc_4645_, 4, v_eliminations_4631_);
lean_ctor_set(v_reuseFailAlloc_4645_, 5, v___x_4638_);
lean_ctor_set(v_reuseFailAlloc_4645_, 6, v___x_4639_);
v___x_4641_ = v_reuseFailAlloc_4645_;
goto v_reusejp_4640_;
}
v_reusejp_4640_:
{
lean_object* v___x_4642_; lean_object* v_a_4643_; lean_object* v___x_4644_; 
lean_ctor_set_uint8(v___x_4641_, sizeof(void*)*7, v___x_4637_);
v___x_4642_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_irrelevant_4627_, v___x_4641_);
lean_dec(v_irrelevant_4627_);
v_a_4643_ = lean_ctor_get(v___x_4642_, 0);
lean_inc(v_a_4643_);
lean_dec_ref(v___x_4642_);
v___x_4644_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4629_, v_lowerBounds_4628_, v_a_4643_, v_a_4619_, v_a_4620_, v_a_4621_, v_a_4622_);
lean_dec(v_lowerBounds_4628_);
lean_dec(v_upperBounds_4629_);
return v___x_4644_;
}
}
}
else
{
lean_object* v_a_4652_; lean_object* v___x_4654_; uint8_t v_isShared_4655_; uint8_t v_isSharedCheck_4659_; 
lean_dec_ref(v_p_4618_);
v_a_4652_ = lean_ctor_get(v___x_4625_, 0);
v_isSharedCheck_4659_ = !lean_is_exclusive(v___x_4625_);
if (v_isSharedCheck_4659_ == 0)
{
v___x_4654_ = v___x_4625_;
v_isShared_4655_ = v_isSharedCheck_4659_;
goto v_resetjp_4653_;
}
else
{
lean_inc(v_a_4652_);
lean_dec(v___x_4625_);
v___x_4654_ = lean_box(0);
v_isShared_4655_ = v_isSharedCheck_4659_;
goto v_resetjp_4653_;
}
v_resetjp_4653_:
{
lean_object* v___x_4657_; 
if (v_isShared_4655_ == 0)
{
v___x_4657_ = v___x_4654_;
goto v_reusejp_4656_;
}
else
{
lean_object* v_reuseFailAlloc_4658_; 
v_reuseFailAlloc_4658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4658_, 0, v_a_4652_);
v___x_4657_ = v_reuseFailAlloc_4658_;
goto v_reusejp_4656_;
}
v_reusejp_4656_:
{
return v___x_4657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin___boxed(lean_object* v_p_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_){
_start:
{
lean_object* v_res_4666_; 
v_res_4666_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(v_p_4660_, v_a_4661_, v_a_4662_, v_a_4663_, v_a_4664_);
lean_dec(v_a_4664_);
lean_dec_ref(v_a_4663_);
lean_dec(v_a_4662_);
lean_dec_ref(v_a_4661_);
return v_res_4666_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(lean_object* v_snd_4667_, lean_object* v_fst_4668_, lean_object* v_as_4669_, lean_object* v_as_x27_4670_, lean_object* v_b_4671_, lean_object* v_a_4672_, lean_object* v___y_4673_, lean_object* v___y_4674_, lean_object* v___y_4675_, lean_object* v___y_4676_){
_start:
{
lean_object* v___x_4678_; 
v___x_4678_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4667_, v_fst_4668_, v_as_x27_4670_, v_b_4671_);
return v___x_4678_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___boxed(lean_object* v_snd_4679_, lean_object* v_fst_4680_, lean_object* v_as_4681_, lean_object* v_as_x27_4682_, lean_object* v_b_4683_, lean_object* v_a_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_, lean_object* v___y_4687_, lean_object* v___y_4688_, lean_object* v___y_4689_){
_start:
{
lean_object* v_res_4690_; 
v_res_4690_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(v_snd_4679_, v_fst_4680_, v_as_4681_, v_as_x27_4682_, v_b_4683_, v_a_4684_, v___y_4685_, v___y_4686_, v___y_4687_, v___y_4688_);
lean_dec(v___y_4688_);
lean_dec_ref(v___y_4687_);
lean_dec(v___y_4686_);
lean_dec_ref(v___y_4685_);
lean_dec(v_as_x27_4682_);
lean_dec(v_as_4681_);
lean_dec(v_snd_4679_);
return v_res_4690_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(lean_object* v_as_4691_, lean_object* v_as_x27_4692_, lean_object* v_b_4693_, lean_object* v_a_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_, lean_object* v___y_4697_, lean_object* v___y_4698_){
_start:
{
lean_object* v___x_4700_; 
v___x_4700_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_as_x27_4692_, v_b_4693_);
return v___x_4700_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___boxed(lean_object* v_as_4701_, lean_object* v_as_x27_4702_, lean_object* v_b_4703_, lean_object* v_a_4704_, lean_object* v___y_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_){
_start:
{
lean_object* v_res_4710_; 
v_res_4710_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(v_as_4701_, v_as_x27_4702_, v_b_4703_, v_a_4704_, v___y_4705_, v___y_4706_, v___y_4707_, v___y_4708_);
lean_dec(v___y_4708_);
lean_dec_ref(v___y_4707_);
lean_dec(v___y_4706_);
lean_dec_ref(v___y_4705_);
lean_dec(v_as_x27_4702_);
lean_dec(v_as_4701_);
return v_res_4710_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(lean_object* v_upperBounds_4711_, lean_object* v_as_4712_, lean_object* v_as_x27_4713_, lean_object* v_b_4714_, lean_object* v_a_4715_, lean_object* v___y_4716_, lean_object* v___y_4717_, lean_object* v___y_4718_, lean_object* v___y_4719_){
_start:
{
lean_object* v___x_4721_; 
v___x_4721_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4711_, v_as_x27_4713_, v_b_4714_, v___y_4716_, v___y_4717_, v___y_4718_, v___y_4719_);
return v___x_4721_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___boxed(lean_object* v_upperBounds_4722_, lean_object* v_as_4723_, lean_object* v_as_x27_4724_, lean_object* v_b_4725_, lean_object* v_a_4726_, lean_object* v___y_4727_, lean_object* v___y_4728_, lean_object* v___y_4729_, lean_object* v___y_4730_, lean_object* v___y_4731_){
_start:
{
lean_object* v_res_4732_; 
v_res_4732_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(v_upperBounds_4722_, v_as_4723_, v_as_x27_4724_, v_b_4725_, v_a_4726_, v___y_4727_, v___y_4728_, v___y_4729_, v___y_4730_);
lean_dec(v___y_4730_);
lean_dec_ref(v___y_4729_);
lean_dec(v___y_4728_);
lean_dec_ref(v___y_4727_);
lean_dec(v_as_x27_4724_);
lean_dec(v_as_4723_);
lean_dec(v_upperBounds_4722_);
return v_res_4732_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(lean_object* v_x_4733_, lean_object* v_x_4734_){
_start:
{
if (!lean_is_scalar(v_x_4734_))
{
lean_object* v_key_4735_; lean_object* v_value_4736_; lean_object* v_tail_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; 
v_key_4735_ = lean_ctor_get(v_x_4734_, 0);
v_value_4736_ = lean_ctor_get(v_x_4734_, 1);
v_tail_4737_ = lean_ctor_get(v_x_4734_, 2);
v___x_4738_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_x_4733_, v_tail_4737_);
lean_inc(v_value_4736_);
lean_inc(v_key_4735_);
v___x_4739_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4739_, 0, v_key_4735_);
lean_ctor_set(v___x_4739_, 1, v_value_4736_);
v___x_4740_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4740_, 0, v___x_4739_);
lean_ctor_set(v___x_4740_, 1, v___x_4738_);
return v___x_4740_;
}
else
{
lean_inc(v_x_4733_);
return v_x_4733_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2___boxed(lean_object* v_x_4741_, lean_object* v_x_4742_){
_start:
{
lean_object* v_res_4743_; 
v_res_4743_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_x_4741_, v_x_4742_);
lean_dec(v_x_4742_);
lean_dec(v_x_4741_);
return v_res_4743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(lean_object* v_as_4744_, size_t v_i_4745_, size_t v_stop_4746_, lean_object* v_b_4747_){
_start:
{
uint8_t v___x_4748_; 
v___x_4748_ = lean_usize_dec_eq(v_i_4745_, v_stop_4746_);
if (v___x_4748_ == 0)
{
size_t v___x_4749_; size_t v___x_4750_; lean_object* v___x_4751_; lean_object* v___x_4752_; 
v___x_4749_ = ((size_t)1ULL);
v___x_4750_ = lean_usize_sub(v_i_4745_, v___x_4749_);
v___x_4751_ = lean_array_uget_borrowed(v_as_4744_, v___x_4750_);
v___x_4752_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_b_4747_, v___x_4751_);
lean_dec(v_b_4747_);
v_i_4745_ = v___x_4750_;
v_b_4747_ = v___x_4752_;
goto _start;
}
else
{
return v_b_4747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3___boxed(lean_object* v_as_4754_, lean_object* v_i_4755_, lean_object* v_stop_4756_, lean_object* v_b_4757_){
_start:
{
size_t v_i_boxed_4758_; size_t v_stop_boxed_4759_; lean_object* v_res_4760_; 
v_i_boxed_4758_ = lean_unbox_usize(v_i_4755_);
lean_dec(v_i_4755_);
v_stop_boxed_4759_ = lean_unbox_usize(v_stop_4756_);
lean_dec(v_stop_4756_);
v_res_4760_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_as_4754_, v_i_boxed_4758_, v_stop_boxed_4759_, v_b_4757_);
lean_dec_ref(v_as_4754_);
return v_res_4760_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(lean_object* v_a_4761_, lean_object* v_a_4762_){
_start:
{
if (!lean_is_scalar(v_a_4761_))
{
lean_object* v_head_4764_; lean_object* v_tail_4765_; lean_object* v___x_4767_; uint8_t v_isShared_4768_; uint8_t v_isSharedCheck_4882_; 
v_head_4764_ = lean_ctor_get(v_a_4761_, 0);
v_tail_4765_ = lean_ctor_get(v_a_4761_, 1);
v_isSharedCheck_4882_ = !lean_is_exclusive(v_a_4761_);
if (v_isSharedCheck_4882_ == 0)
{
v___x_4767_ = v_a_4761_;
v_isShared_4768_ = v_isSharedCheck_4882_;
goto v_resetjp_4766_;
}
else
{
lean_inc(v_tail_4765_);
lean_inc(v_head_4764_);
lean_dec(v_a_4761_);
v___x_4767_ = lean_box(0);
v_isShared_4768_ = v_isSharedCheck_4882_;
goto v_resetjp_4766_;
}
v_resetjp_4766_:
{
lean_object* v___y_4770_; lean_object* v_snd_4775_; lean_object* v_constraint_4776_; lean_object* v_fst_4777_; lean_object* v_lowerBound_4778_; lean_object* v_upperBound_4779_; lean_object* v___x_4780_; lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___y_4784_; lean_object* v___y_4785_; 
v_snd_4775_ = lean_ctor_get(v_head_4764_, 1);
v_constraint_4776_ = lean_ctor_get(v_snd_4775_, 1);
lean_inc_ref(v_constraint_4776_);
v_fst_4777_ = lean_ctor_get(v_head_4764_, 0);
lean_inc(v_fst_4777_);
lean_dec(v_head_4764_);
v_lowerBound_4778_ = lean_ctor_get(v_constraint_4776_, 0);
lean_inc(v_lowerBound_4778_);
v_upperBound_4779_ = lean_ctor_get(v_constraint_4776_, 1);
lean_inc(v_upperBound_4779_);
lean_dec_ref(v_constraint_4776_);
v___x_4780_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_fst_4777_);
lean_dec(v_fst_4777_);
v___x_4781_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_4782_ = lean_string_append(v___x_4780_, v___x_4781_);
if (!lean_is_scalar(v_lowerBound_4778_))
{
if (!lean_is_scalar(v_upperBound_4779_))
{
lean_object* v_val_4830_; lean_object* v_val_4831_; uint8_t v___x_4832_; 
v_val_4830_ = lean_ctor_get(v_lowerBound_4778_, 0);
lean_inc(v_val_4830_);
lean_dec_ref_known(v_lowerBound_4778_, 1);
v_val_4831_ = lean_ctor_get(v_upperBound_4779_, 0);
lean_inc(v_val_4831_);
lean_dec_ref_known(v_upperBound_4779_, 1);
v___x_4832_ = lean_int_dec_lt(v_val_4831_, v_val_4830_);
if (v___x_4832_ == 0)
{
uint8_t v___x_4833_; 
v___x_4833_ = lean_int_dec_eq(v_val_4830_, v_val_4831_);
if (v___x_4833_ == 0)
{
lean_object* v___x_4834_; lean_object* v___y_4836_; lean_object* v_intZero_4851_; uint8_t v_isNeg_4852_; 
v___x_4834_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_4851_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4852_ = lean_int_dec_lt(v_val_4830_, v_intZero_4851_);
if (v_isNeg_4852_ == 0)
{
lean_object* v_a_4853_; lean_object* v___x_4854_; 
v_a_4853_ = lean_nat_abs(v_val_4830_);
lean_dec(v_val_4830_);
v___x_4854_ = l_Nat_reprFast(v_a_4853_);
lean_dec(v_a_4853_);
v___y_4836_ = v___x_4854_;
goto v___jp_4835_;
}
else
{
lean_object* v_abs_4855_; lean_object* v_one_4856_; lean_object* v_a_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; 
v_abs_4855_ = lean_nat_abs(v_val_4830_);
lean_dec(v_val_4830_);
v_one_4856_ = lean_unsigned_to_nat(1u);
v_a_4857_ = lean_nat_sub(v_abs_4855_, v_one_4856_);
lean_dec(v_abs_4855_);
v___x_4858_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4859_ = lean_nat_add(v_a_4857_, v_one_4856_);
lean_dec(v_a_4857_);
v___x_4860_ = l_Nat_reprFast(v___x_4859_);
lean_dec(v___x_4859_);
v___x_4861_ = lean_string_append(v___x_4858_, v___x_4860_);
lean_dec_ref(v___x_4860_);
v___y_4836_ = v___x_4861_;
goto v___jp_4835_;
}
v___jp_4835_:
{
lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v_intZero_4840_; uint8_t v_isNeg_4841_; 
v___x_4837_ = lean_string_append(v___x_4834_, v___y_4836_);
lean_dec_ref(v___y_4836_);
v___x_4838_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_4839_ = lean_string_append(v___x_4837_, v___x_4838_);
v_intZero_4840_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4841_ = lean_int_dec_lt(v_val_4831_, v_intZero_4840_);
if (v_isNeg_4841_ == 0)
{
lean_object* v_a_4842_; lean_object* v___x_4843_; 
v_a_4842_ = lean_nat_abs(v_val_4831_);
lean_dec(v_val_4831_);
v___x_4843_ = l_Nat_reprFast(v_a_4842_);
lean_dec(v_a_4842_);
v___y_4784_ = v___x_4839_;
v___y_4785_ = v___x_4843_;
goto v___jp_4783_;
}
else
{
lean_object* v_abs_4844_; lean_object* v_one_4845_; lean_object* v_a_4846_; lean_object* v___x_4847_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; 
v_abs_4844_ = lean_nat_abs(v_val_4831_);
lean_dec(v_val_4831_);
v_one_4845_ = lean_unsigned_to_nat(1u);
v_a_4846_ = lean_nat_sub(v_abs_4844_, v_one_4845_);
lean_dec(v_abs_4844_);
v___x_4847_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4848_ = lean_nat_add(v_a_4846_, v_one_4845_);
lean_dec(v_a_4846_);
v___x_4849_ = l_Nat_reprFast(v___x_4848_);
lean_dec(v___x_4848_);
v___x_4850_ = lean_string_append(v___x_4847_, v___x_4849_);
lean_dec_ref(v___x_4849_);
v___y_4784_ = v___x_4839_;
v___y_4785_ = v___x_4850_;
goto v___jp_4783_;
}
}
}
else
{
lean_object* v___x_4862_; lean_object* v___y_4864_; lean_object* v_intZero_4869_; uint8_t v_isNeg_4870_; 
lean_dec(v_val_4831_);
v___x_4862_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_4869_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4870_ = lean_int_dec_lt(v_val_4830_, v_intZero_4869_);
if (v_isNeg_4870_ == 0)
{
lean_object* v_a_4871_; lean_object* v___x_4872_; 
v_a_4871_ = lean_nat_abs(v_val_4830_);
lean_dec(v_val_4830_);
v___x_4872_ = l_Nat_reprFast(v_a_4871_);
lean_dec(v_a_4871_);
v___y_4864_ = v___x_4872_;
goto v___jp_4863_;
}
else
{
lean_object* v_abs_4873_; lean_object* v_one_4874_; lean_object* v_a_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; 
v_abs_4873_ = lean_nat_abs(v_val_4830_);
lean_dec(v_val_4830_);
v_one_4874_ = lean_unsigned_to_nat(1u);
v_a_4875_ = lean_nat_sub(v_abs_4873_, v_one_4874_);
lean_dec(v_abs_4873_);
v___x_4876_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4877_ = lean_nat_add(v_a_4875_, v_one_4874_);
lean_dec(v_a_4875_);
v___x_4878_ = l_Nat_reprFast(v___x_4877_);
lean_dec(v___x_4877_);
v___x_4879_ = lean_string_append(v___x_4876_, v___x_4878_);
lean_dec_ref(v___x_4878_);
v___y_4864_ = v___x_4879_;
goto v___jp_4863_;
}
v___jp_4863_:
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4865_ = lean_string_append(v___x_4862_, v___y_4864_);
lean_dec_ref(v___y_4864_);
v___x_4866_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_4867_ = lean_string_append(v___x_4865_, v___x_4866_);
v___x_4868_ = lean_string_append(v___x_4782_, v___x_4867_);
lean_dec_ref(v___x_4867_);
v___y_4770_ = v___x_4868_;
goto v___jp_4769_;
}
}
}
else
{
lean_object* v___x_4880_; lean_object* v___x_4881_; 
lean_dec(v_val_4831_);
lean_dec(v_val_4830_);
v___x_4880_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_4881_ = lean_string_append(v___x_4782_, v___x_4880_);
v___y_4770_ = v___x_4881_;
goto v___jp_4769_;
}
}
else
{
lean_object* v_val_4811_; lean_object* v___x_4812_; lean_object* v___y_4814_; lean_object* v_intZero_4819_; uint8_t v_isNeg_4820_; 
v_val_4811_ = lean_ctor_get(v_lowerBound_4778_, 0);
lean_inc(v_val_4811_);
lean_dec_ref_known(v_lowerBound_4778_, 1);
v___x_4812_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_4819_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4820_ = lean_int_dec_lt(v_val_4811_, v_intZero_4819_);
if (v_isNeg_4820_ == 0)
{
lean_object* v_a_4821_; lean_object* v___x_4822_; 
v_a_4821_ = lean_nat_abs(v_val_4811_);
lean_dec(v_val_4811_);
v___x_4822_ = l_Nat_reprFast(v_a_4821_);
lean_dec(v_a_4821_);
v___y_4814_ = v___x_4822_;
goto v___jp_4813_;
}
else
{
lean_object* v_abs_4823_; lean_object* v_one_4824_; lean_object* v_a_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; 
v_abs_4823_ = lean_nat_abs(v_val_4811_);
lean_dec(v_val_4811_);
v_one_4824_ = lean_unsigned_to_nat(1u);
v_a_4825_ = lean_nat_sub(v_abs_4823_, v_one_4824_);
lean_dec(v_abs_4823_);
v___x_4826_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4827_ = lean_nat_add(v_a_4825_, v_one_4824_);
lean_dec(v_a_4825_);
v___x_4828_ = l_Nat_reprFast(v___x_4827_);
lean_dec(v___x_4827_);
v___x_4829_ = lean_string_append(v___x_4826_, v___x_4828_);
lean_dec_ref(v___x_4828_);
v___y_4814_ = v___x_4829_;
goto v___jp_4813_;
}
v___jp_4813_:
{
lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; 
v___x_4815_ = lean_string_append(v___x_4812_, v___y_4814_);
lean_dec_ref(v___y_4814_);
v___x_4816_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_4817_ = lean_string_append(v___x_4815_, v___x_4816_);
v___x_4818_ = lean_string_append(v___x_4782_, v___x_4817_);
lean_dec_ref(v___x_4817_);
v___y_4770_ = v___x_4818_;
goto v___jp_4769_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_4779_))
{
lean_object* v_val_4792_; lean_object* v___x_4793_; lean_object* v___y_4795_; lean_object* v_intZero_4800_; uint8_t v_isNeg_4801_; 
v_val_4792_ = lean_ctor_get(v_upperBound_4779_, 0);
lean_inc(v_val_4792_);
lean_dec_ref_known(v_upperBound_4779_, 1);
v___x_4793_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_4800_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4801_ = lean_int_dec_lt(v_val_4792_, v_intZero_4800_);
if (v_isNeg_4801_ == 0)
{
lean_object* v_a_4802_; lean_object* v___x_4803_; 
v_a_4802_ = lean_nat_abs(v_val_4792_);
lean_dec(v_val_4792_);
v___x_4803_ = l_Nat_reprFast(v_a_4802_);
lean_dec(v_a_4802_);
v___y_4795_ = v___x_4803_;
goto v___jp_4794_;
}
else
{
lean_object* v_abs_4804_; lean_object* v_one_4805_; lean_object* v_a_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; 
v_abs_4804_ = lean_nat_abs(v_val_4792_);
lean_dec(v_val_4792_);
v_one_4805_ = lean_unsigned_to_nat(1u);
v_a_4806_ = lean_nat_sub(v_abs_4804_, v_one_4805_);
lean_dec(v_abs_4804_);
v___x_4807_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4808_ = lean_nat_add(v_a_4806_, v_one_4805_);
lean_dec(v_a_4806_);
v___x_4809_ = l_Nat_reprFast(v___x_4808_);
lean_dec(v___x_4808_);
v___x_4810_ = lean_string_append(v___x_4807_, v___x_4809_);
lean_dec_ref(v___x_4809_);
v___y_4795_ = v___x_4810_;
goto v___jp_4794_;
}
v___jp_4794_:
{
lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; 
v___x_4796_ = lean_string_append(v___x_4793_, v___y_4795_);
lean_dec_ref(v___y_4795_);
v___x_4797_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_4798_ = lean_string_append(v___x_4796_, v___x_4797_);
v___x_4799_ = lean_string_append(v___x_4782_, v___x_4798_);
lean_dec_ref(v___x_4798_);
v___y_4770_ = v___x_4799_;
goto v___jp_4769_;
}
}
else
{
lean_object* v___x_4790_; lean_object* v___x_4791_; 
v___x_4790_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_4791_ = lean_string_append(v___x_4782_, v___x_4790_);
v___y_4770_ = v___x_4791_;
goto v___jp_4769_;
}
}
v___jp_4769_:
{
lean_object* v___x_4772_; 
if (v_isShared_4768_ == 0)
{
lean_ctor_set(v___x_4767_, 1, v_a_4762_);
lean_ctor_set(v___x_4767_, 0, v___y_4770_);
v___x_4772_ = v___x_4767_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4774_; 
v_reuseFailAlloc_4774_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4774_, 0, v___y_4770_);
lean_ctor_set(v_reuseFailAlloc_4774_, 1, v_a_4762_);
v___x_4772_ = v_reuseFailAlloc_4774_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
v_a_4761_ = v_tail_4765_;
v_a_4762_ = v___x_4772_;
goto _start;
}
}
v___jp_4783_:
{
lean_object* v___x_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; 
v___x_4786_ = lean_string_append(v___y_4784_, v___y_4785_);
lean_dec_ref(v___y_4785_);
v___x_4787_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_4788_ = lean_string_append(v___x_4786_, v___x_4787_);
v___x_4789_ = lean_string_append(v___x_4782_, v___x_4788_);
lean_dec_ref(v___x_4788_);
v___y_4770_ = v___x_4789_;
goto v___jp_4769_;
}
}
}
else
{
lean_object* v___x_4763_; 
v___x_4763_ = l_List_reverse___redArg(v_a_4762_);
return v___x_4763_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(lean_object* v_cls_4883_, lean_object* v_msg_4884_, lean_object* v___y_4885_, lean_object* v___y_4886_, lean_object* v___y_4887_, lean_object* v___y_4888_){
_start:
{
lean_object* v_ref_4890_; lean_object* v___x_4891_; lean_object* v_a_4892_; lean_object* v___x_4894_; uint8_t v_isShared_4895_; uint8_t v_isSharedCheck_4937_; 
v_ref_4890_ = lean_ctor_get(v___y_4887_, 2);
v___x_4891_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_4884_, v___y_4885_, v___y_4886_, v___y_4887_, v___y_4888_);
v_a_4892_ = lean_ctor_get(v___x_4891_, 0);
v_isSharedCheck_4937_ = !lean_is_exclusive(v___x_4891_);
if (v_isSharedCheck_4937_ == 0)
{
v___x_4894_ = v___x_4891_;
v_isShared_4895_ = v_isSharedCheck_4937_;
goto v_resetjp_4893_;
}
else
{
lean_inc(v_a_4892_);
lean_dec(v___x_4891_);
v___x_4894_ = lean_box(0);
v_isShared_4895_ = v_isSharedCheck_4937_;
goto v_resetjp_4893_;
}
v_resetjp_4893_:
{
lean_object* v___x_4896_; lean_object* v_traceState_4897_; lean_object* v_env_4898_; lean_object* v_nextMacroScope_4899_; lean_object* v_ngen_4900_; lean_object* v_auxDeclNGen_4901_; lean_object* v_cache_4902_; lean_object* v_recordedDeps_4903_; lean_object* v_messages_4904_; lean_object* v_infoState_4905_; lean_object* v_snapshotTasks_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4936_; 
v___x_4896_ = lean_st_ref_take(v___y_4888_);
v_traceState_4897_ = lean_ctor_get(v___x_4896_, 4);
v_env_4898_ = lean_ctor_get(v___x_4896_, 0);
v_nextMacroScope_4899_ = lean_ctor_get(v___x_4896_, 1);
v_ngen_4900_ = lean_ctor_get(v___x_4896_, 2);
v_auxDeclNGen_4901_ = lean_ctor_get(v___x_4896_, 3);
v_cache_4902_ = lean_ctor_get(v___x_4896_, 5);
v_recordedDeps_4903_ = lean_ctor_get(v___x_4896_, 6);
v_messages_4904_ = lean_ctor_get(v___x_4896_, 7);
v_infoState_4905_ = lean_ctor_get(v___x_4896_, 8);
v_snapshotTasks_4906_ = lean_ctor_get(v___x_4896_, 9);
v_isSharedCheck_4936_ = !lean_is_exclusive(v___x_4896_);
if (v_isSharedCheck_4936_ == 0)
{
v___x_4908_ = v___x_4896_;
v_isShared_4909_ = v_isSharedCheck_4936_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_snapshotTasks_4906_);
lean_inc(v_infoState_4905_);
lean_inc(v_messages_4904_);
lean_inc(v_recordedDeps_4903_);
lean_inc(v_cache_4902_);
lean_inc(v_traceState_4897_);
lean_inc(v_auxDeclNGen_4901_);
lean_inc(v_ngen_4900_);
lean_inc(v_nextMacroScope_4899_);
lean_inc(v_env_4898_);
lean_dec(v___x_4896_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4936_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
uint64_t v_tid_4910_; lean_object* v_traces_4911_; lean_object* v___x_4913_; uint8_t v_isShared_4914_; uint8_t v_isSharedCheck_4935_; 
v_tid_4910_ = lean_ctor_get_uint64(v_traceState_4897_, sizeof(void*)*1);
v_traces_4911_ = lean_ctor_get(v_traceState_4897_, 0);
v_isSharedCheck_4935_ = !lean_is_exclusive(v_traceState_4897_);
if (v_isSharedCheck_4935_ == 0)
{
v___x_4913_ = v_traceState_4897_;
v_isShared_4914_ = v_isSharedCheck_4935_;
goto v_resetjp_4912_;
}
else
{
lean_inc(v_traces_4911_);
lean_dec(v_traceState_4897_);
v___x_4913_ = lean_box(0);
v_isShared_4914_ = v_isSharedCheck_4935_;
goto v_resetjp_4912_;
}
v_resetjp_4912_:
{
lean_object* v___x_4915_; lean_object* v___x_4916_; double v___x_4917_; uint8_t v___x_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4926_; 
v___x_4915_ = lean_box(0);
v___x_4916_ = lean_box(0);
v___x_4917_ = lean_float_of_bits(0ULL);
v___x_4918_ = 0;
v___x_4919_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_4920_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4920_, 0, v_cls_4883_);
lean_ctor_set(v___x_4920_, 1, v___x_4916_);
lean_ctor_set(v___x_4920_, 2, v___x_4919_);
lean_ctor_set_float(v___x_4920_, sizeof(void*)*3, v___x_4917_);
lean_ctor_set_float(v___x_4920_, sizeof(void*)*3 + 8, v___x_4917_);
lean_ctor_set_uint8(v___x_4920_, sizeof(void*)*3 + 16, v___x_4918_);
v___x_4921_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0));
v___x_4922_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_4922_, 0, v___x_4920_);
lean_ctor_set(v___x_4922_, 1, v_a_4892_);
lean_ctor_set(v___x_4922_, 2, v___x_4921_);
lean_inc(v_ref_4890_);
v___x_4923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4923_, 0, v_ref_4890_);
lean_ctor_set(v___x_4923_, 1, v___x_4922_);
v___x_4924_ = l_Lean_PersistentArray_push___redArg(v_traces_4911_, v___x_4923_);
if (v_isShared_4914_ == 0)
{
lean_ctor_set(v___x_4913_, 0, v___x_4924_);
v___x_4926_ = v___x_4913_;
goto v_reusejp_4925_;
}
else
{
lean_object* v_reuseFailAlloc_4934_; 
v_reuseFailAlloc_4934_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4934_, 0, v___x_4924_);
lean_ctor_set_uint64(v_reuseFailAlloc_4934_, sizeof(void*)*1, v_tid_4910_);
v___x_4926_ = v_reuseFailAlloc_4934_;
goto v_reusejp_4925_;
}
v_reusejp_4925_:
{
lean_object* v___x_4928_; 
if (v_isShared_4909_ == 0)
{
lean_ctor_set(v___x_4908_, 4, v___x_4926_);
v___x_4928_ = v___x_4908_;
goto v_reusejp_4927_;
}
else
{
lean_object* v_reuseFailAlloc_4933_; 
v_reuseFailAlloc_4933_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4933_, 0, v_env_4898_);
lean_ctor_set(v_reuseFailAlloc_4933_, 1, v_nextMacroScope_4899_);
lean_ctor_set(v_reuseFailAlloc_4933_, 2, v_ngen_4900_);
lean_ctor_set(v_reuseFailAlloc_4933_, 3, v_auxDeclNGen_4901_);
lean_ctor_set(v_reuseFailAlloc_4933_, 4, v___x_4926_);
lean_ctor_set(v_reuseFailAlloc_4933_, 5, v_cache_4902_);
lean_ctor_set(v_reuseFailAlloc_4933_, 6, v_recordedDeps_4903_);
lean_ctor_set(v_reuseFailAlloc_4933_, 7, v_messages_4904_);
lean_ctor_set(v_reuseFailAlloc_4933_, 8, v_infoState_4905_);
lean_ctor_set(v_reuseFailAlloc_4933_, 9, v_snapshotTasks_4906_);
v___x_4928_ = v_reuseFailAlloc_4933_;
goto v_reusejp_4927_;
}
v_reusejp_4927_:
{
lean_object* v___x_4929_; lean_object* v___x_4931_; 
v___x_4929_ = lean_st_ref_put(v___y_4888_, v___x_4928_);
if (v_isShared_4895_ == 0)
{
lean_ctor_set(v___x_4894_, 0, v___x_4915_);
v___x_4931_ = v___x_4894_;
goto v_reusejp_4930_;
}
else
{
lean_object* v_reuseFailAlloc_4932_; 
v_reuseFailAlloc_4932_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4932_, 0, v___x_4915_);
v___x_4931_ = v_reuseFailAlloc_4932_;
goto v_reusejp_4930_;
}
v_reusejp_4930_:
{
return v___x_4931_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg___boxed(lean_object* v_cls_4938_, lean_object* v_msg_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_, lean_object* v___y_4943_, lean_object* v___y_4944_){
_start:
{
lean_object* v_res_4945_; 
v_res_4945_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4938_, v_msg_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_);
lean_dec(v___y_4943_);
lean_dec_ref(v___y_4942_);
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
return v_res_4945_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1(void){
_start:
{
lean_object* v___x_4947_; lean_object* v___x_4948_; 
v___x_4947_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0));
v___x_4948_ = l_Lean_stringToMessageData(v___x_4947_);
return v___x_4948_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1(void){
_start:
{
lean_object* v___x_4950_; lean_object* v___x_4951_; 
v___x_4950_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0));
v___x_4951_ = l_Lean_stringToMessageData(v___x_4950_);
return v___x_4951_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega(lean_object* v_p_4952_, lean_object* v_a_4953_, lean_object* v_a_4954_, lean_object* v_a_4955_, uint8_t v_a_4956_, lean_object* v_a_4957_, lean_object* v_a_4958_, lean_object* v_a_4959_, lean_object* v_a_4960_, lean_object* v_a_4961_){
_start:
{
lean_object* v___y_4964_; lean_object* v___y_4965_; lean_object* v___y_4966_; uint8_t v___y_4967_; lean_object* v___y_4968_; lean_object* v___y_4969_; lean_object* v___y_4970_; lean_object* v___y_4971_; lean_object* v___y_4972_; lean_object* v_toCold_4978_; lean_object* v_options_4979_; uint8_t v_hasTrace_4980_; 
v_toCold_4978_ = lean_ctor_get(v_a_4960_, 0);
v_options_4979_ = lean_ctor_get(v_toCold_4978_, 2);
v_hasTrace_4980_ = lean_ctor_get_uint8(v_options_4979_, sizeof(void*)*1);
if (v_hasTrace_4980_ == 0)
{
v___y_4964_ = v_a_4953_;
v___y_4965_ = v_a_4954_;
v___y_4966_ = v_a_4955_;
v___y_4967_ = v_a_4956_;
v___y_4968_ = v_a_4957_;
v___y_4969_ = v_a_4958_;
v___y_4970_ = v_a_4959_;
v___y_4971_ = v_a_4960_;
v___y_4972_ = v_a_4961_;
goto v___jp_4963_;
}
else
{
lean_object* v_inheritedTraceOptions_4981_; lean_object* v_cls_4982_; lean_object* v___x_4983_; uint8_t v___x_4984_; 
v_inheritedTraceOptions_4981_ = lean_ctor_get(v_toCold_4978_, 11);
v_cls_4982_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4983_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_4984_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4981_, v_options_4979_, v___x_4983_);
if (v___x_4984_ == 0)
{
v___y_4964_ = v_a_4953_;
v___y_4965_ = v_a_4954_;
v___y_4966_ = v_a_4955_;
v___y_4967_ = v_a_4956_;
v___y_4968_ = v_a_4957_;
v___y_4969_ = v_a_4958_;
v___y_4970_ = v_a_4959_;
v___y_4971_ = v_a_4960_;
v___y_4972_ = v_a_4961_;
goto v___jp_4963_;
}
else
{
lean_object* v_constraints_4985_; uint8_t v_possible_4986_; lean_object* v___x_4987_; lean_object* v___y_4989_; 
v_constraints_4985_ = lean_ctor_get(v_p_4952_, 2);
v_possible_4986_ = lean_ctor_get_uint8(v_p_4952_, sizeof(void*)*7);
v___x_4987_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1);
if (v_possible_4986_ == 0)
{
lean_object* v___x_5002_; 
v___x_5002_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0));
v___y_4989_ = v___x_5002_;
goto v___jp_4988_;
}
else
{
uint8_t v___x_5003_; 
v___x_5003_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_4952_);
if (v___x_5003_ == 0)
{
lean_object* v_buckets_5004_; lean_object* v___x_5005_; lean_object* v___y_5007_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; uint8_t v___x_5014_; 
v_buckets_5004_ = lean_ctor_get(v_constraints_4985_, 1);
v___x_5005_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_5011_ = lean_box(0);
v___x_5012_ = lean_array_get_size(v_buckets_5004_);
v___x_5013_ = lean_unsigned_to_nat(0u);
v___x_5014_ = lean_nat_dec_lt(v___x_5013_, v___x_5012_);
if (v___x_5014_ == 0)
{
v___y_5007_ = v___x_5011_;
goto v___jp_5006_;
}
else
{
size_t v___x_5015_; size_t v___x_5016_; lean_object* v___x_5017_; 
v___x_5015_ = lean_usize_of_nat(v___x_5012_);
v___x_5016_ = ((size_t)0ULL);
v___x_5017_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_buckets_5004_, v___x_5015_, v___x_5016_, v___x_5011_);
v___y_5007_ = v___x_5017_;
goto v___jp_5006_;
}
v___jp_5006_:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; 
v___x_5008_ = lean_box(0);
v___x_5009_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(v___y_5007_, v___x_5008_);
v___x_5010_ = l_String_intercalate(v___x_5005_, v___x_5009_);
v___y_4989_ = v___x_5010_;
goto v___jp_4988_;
}
}
else
{
lean_object* v___x_5018_; 
v___x_5018_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11));
v___y_4989_ = v___x_5018_;
goto v___jp_4988_;
}
}
v___jp_4988_:
{
lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v___x_4993_; 
v___x_4990_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4990_, 0, v___y_4989_);
v___x_4991_ = l_Lean_MessageData_ofFormat(v___x_4990_);
v___x_4992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4992_, 0, v___x_4987_);
lean_ctor_set(v___x_4992_, 1, v___x_4991_);
v___x_4993_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4982_, v___x_4992_, v_a_4958_, v_a_4959_, v_a_4960_, v_a_4961_);
if (lean_ptr_tag(v___x_4993_) == 0)
{
lean_dec_ref_known(v___x_4993_, 1);
v___y_4964_ = v_a_4953_;
v___y_4965_ = v_a_4954_;
v___y_4966_ = v_a_4955_;
v___y_4967_ = v_a_4956_;
v___y_4968_ = v_a_4957_;
v___y_4969_ = v_a_4958_;
v___y_4970_ = v_a_4959_;
v___y_4971_ = v_a_4960_;
v___y_4972_ = v_a_4961_;
goto v___jp_4963_;
}
else
{
lean_object* v_a_4994_; lean_object* v___x_4996_; uint8_t v_isShared_4997_; uint8_t v_isSharedCheck_5001_; 
lean_dec_ref(v_p_4952_);
v_a_4994_ = lean_ctor_get(v___x_4993_, 0);
v_isSharedCheck_5001_ = !lean_is_exclusive(v___x_4993_);
if (v_isSharedCheck_5001_ == 0)
{
v___x_4996_ = v___x_4993_;
v_isShared_4997_ = v_isSharedCheck_5001_;
goto v_resetjp_4995_;
}
else
{
lean_inc(v_a_4994_);
lean_dec(v___x_4993_);
v___x_4996_ = lean_box(0);
v_isShared_4997_ = v_isSharedCheck_5001_;
goto v_resetjp_4995_;
}
v_resetjp_4995_:
{
lean_object* v___x_4999_; 
if (v_isShared_4997_ == 0)
{
v___x_4999_ = v___x_4996_;
goto v_reusejp_4998_;
}
else
{
lean_object* v_reuseFailAlloc_5000_; 
v_reuseFailAlloc_5000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5000_, 0, v_a_4994_);
v___x_4999_ = v_reuseFailAlloc_5000_;
goto v_reusejp_4998_;
}
v_reusejp_4998_:
{
return v___x_4999_;
}
}
}
}
}
}
v___jp_4963_:
{
uint8_t v_possible_4973_; 
v_possible_4973_ = lean_ctor_get_uint8(v_p_4952_, sizeof(void*)*7);
if (v_possible_4973_ == 0)
{
lean_object* v___x_4974_; 
v___x_4974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4974_, 0, v_p_4952_);
return v___x_4974_;
}
else
{
lean_object* v___x_4975_; 
v___x_4975_ = l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(v_p_4952_, v___y_4964_, v___y_4965_, v___y_4966_, v___y_4967_, v___y_4968_, v___y_4969_, v___y_4970_, v___y_4971_, v___y_4972_);
if (lean_ptr_tag(v___x_4975_) == 0)
{
lean_object* v_a_4976_; lean_object* v___x_4977_; 
v_a_4976_ = lean_ctor_get(v___x_4975_, 0);
lean_inc(v_a_4976_);
lean_dec_ref_known(v___x_4975_, 1);
v___x_4977_ = l_Lean_Elab_Tactic_Omega_Problem_elimination(v_a_4976_, v___y_4964_, v___y_4965_, v___y_4966_, v___y_4967_, v___y_4968_, v___y_4969_, v___y_4970_, v___y_4971_, v___y_4972_);
return v___x_4977_;
}
else
{
return v___x_4975_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination(lean_object* v_p_5019_, lean_object* v_a_5020_, lean_object* v_a_5021_, lean_object* v_a_5022_, uint8_t v_a_5023_, lean_object* v_a_5024_, lean_object* v_a_5025_, lean_object* v_a_5026_, lean_object* v_a_5027_, lean_object* v_a_5028_){
_start:
{
lean_object* v___y_5031_; lean_object* v___y_5032_; lean_object* v___y_5033_; uint8_t v___y_5034_; lean_object* v___y_5035_; lean_object* v___y_5036_; lean_object* v___y_5037_; lean_object* v___y_5038_; lean_object* v___y_5039_; uint8_t v_possible_5043_; 
v_possible_5043_ = lean_ctor_get_uint8(v_p_5019_, sizeof(void*)*7);
if (v_possible_5043_ == 0)
{
lean_object* v___x_5044_; 
v___x_5044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5044_, 0, v_p_5019_);
return v___x_5044_;
}
else
{
lean_object* v_constraints_5045_; uint8_t v___x_5046_; 
v_constraints_5045_ = lean_ctor_get(v_p_5019_, 2);
lean_inc_ref(v_constraints_5045_);
v___x_5046_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_5019_);
if (v___x_5046_ == 0)
{
lean_object* v_toCold_5047_; lean_object* v_options_5048_; uint8_t v_hasTrace_5049_; 
v_toCold_5047_ = lean_ctor_get(v_a_5027_, 0);
v_options_5048_ = lean_ctor_get(v_toCold_5047_, 2);
v_hasTrace_5049_ = lean_ctor_get_uint8(v_options_5048_, sizeof(void*)*1);
if (v_hasTrace_5049_ == 0)
{
lean_dec_ref(v_constraints_5045_);
v___y_5031_ = v_a_5020_;
v___y_5032_ = v_a_5021_;
v___y_5033_ = v_a_5022_;
v___y_5034_ = v_a_5023_;
v___y_5035_ = v_a_5024_;
v___y_5036_ = v_a_5025_;
v___y_5037_ = v_a_5026_;
v___y_5038_ = v_a_5027_;
v___y_5039_ = v_a_5028_;
goto v___jp_5030_;
}
else
{
lean_object* v_inheritedTraceOptions_5050_; lean_object* v_cls_5051_; lean_object* v___x_5052_; uint8_t v___x_5053_; 
v_inheritedTraceOptions_5050_ = lean_ctor_get(v_toCold_5047_, 11);
v_cls_5051_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_5052_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_5053_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5050_, v_options_5048_, v___x_5052_);
if (v___x_5053_ == 0)
{
lean_dec_ref(v_constraints_5045_);
v___y_5031_ = v_a_5020_;
v___y_5032_ = v_a_5021_;
v___y_5033_ = v_a_5022_;
v___y_5034_ = v_a_5023_;
v___y_5035_ = v_a_5024_;
v___y_5036_ = v_a_5025_;
v___y_5037_ = v_a_5026_;
v___y_5038_ = v_a_5027_;
v___y_5039_ = v_a_5028_;
goto v___jp_5030_;
}
else
{
lean_object* v_buckets_5054_; lean_object* v___x_5056_; uint8_t v_isShared_5057_; uint8_t v_isSharedCheck_5086_; 
v_buckets_5054_ = lean_ctor_get(v_constraints_5045_, 1);
v_isSharedCheck_5086_ = !lean_is_exclusive(v_constraints_5045_);
if (v_isSharedCheck_5086_ == 0)
{
lean_object* v_unused_5087_; 
v_unused_5087_ = lean_ctor_get(v_constraints_5045_, 0);
lean_dec(v_unused_5087_);
v___x_5056_ = v_constraints_5045_;
v_isShared_5057_ = v_isSharedCheck_5086_;
goto v_resetjp_5055_;
}
else
{
lean_inc(v_buckets_5054_);
lean_dec(v_constraints_5045_);
v___x_5056_ = lean_box(0);
v_isShared_5057_ = v_isSharedCheck_5086_;
goto v_resetjp_5055_;
}
v_resetjp_5055_:
{
lean_object* v___x_5058_; lean_object* v___x_5059_; lean_object* v___y_5061_; lean_object* v___x_5079_; lean_object* v___x_5080_; lean_object* v___x_5081_; uint8_t v___x_5082_; 
v___x_5058_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1);
v___x_5059_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_5079_ = lean_box(0);
v___x_5080_ = lean_array_get_size(v_buckets_5054_);
v___x_5081_ = lean_unsigned_to_nat(0u);
v___x_5082_ = lean_nat_dec_lt(v___x_5081_, v___x_5080_);
if (v___x_5082_ == 0)
{
lean_dec_ref(v_buckets_5054_);
v___y_5061_ = v___x_5079_;
goto v___jp_5060_;
}
else
{
size_t v___x_5083_; size_t v___x_5084_; lean_object* v___x_5085_; 
v___x_5083_ = lean_usize_of_nat(v___x_5080_);
v___x_5084_ = ((size_t)0ULL);
v___x_5085_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_buckets_5054_, v___x_5083_, v___x_5084_, v___x_5079_);
lean_dec_ref(v_buckets_5054_);
v___y_5061_ = v___x_5085_;
goto v___jp_5060_;
}
v___jp_5060_:
{
lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___x_5064_; lean_object* v___x_5065_; lean_object* v___x_5066_; lean_object* v___x_5068_; 
v___x_5062_ = lean_box(0);
v___x_5063_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(v___y_5061_, v___x_5062_);
v___x_5064_ = l_String_intercalate(v___x_5059_, v___x_5063_);
v___x_5065_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_5065_, 0, v___x_5064_);
v___x_5066_ = l_Lean_MessageData_ofFormat(v___x_5065_);
if (v_isShared_5057_ == 0)
{
lean_ctor_set_tag(v___x_5056_, 7);
lean_ctor_set(v___x_5056_, 1, v___x_5066_);
lean_ctor_set(v___x_5056_, 0, v___x_5058_);
v___x_5068_ = v___x_5056_;
goto v_reusejp_5067_;
}
else
{
lean_object* v_reuseFailAlloc_5078_; 
v_reuseFailAlloc_5078_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5078_, 0, v___x_5058_);
lean_ctor_set(v_reuseFailAlloc_5078_, 1, v___x_5066_);
v___x_5068_ = v_reuseFailAlloc_5078_;
goto v_reusejp_5067_;
}
v_reusejp_5067_:
{
lean_object* v___x_5069_; 
v___x_5069_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_5051_, v___x_5068_, v_a_5025_, v_a_5026_, v_a_5027_, v_a_5028_);
if (lean_ptr_tag(v___x_5069_) == 0)
{
lean_dec_ref_known(v___x_5069_, 1);
v___y_5031_ = v_a_5020_;
v___y_5032_ = v_a_5021_;
v___y_5033_ = v_a_5022_;
v___y_5034_ = v_a_5023_;
v___y_5035_ = v_a_5024_;
v___y_5036_ = v_a_5025_;
v___y_5037_ = v_a_5026_;
v___y_5038_ = v_a_5027_;
v___y_5039_ = v_a_5028_;
goto v___jp_5030_;
}
else
{
lean_object* v_a_5070_; lean_object* v___x_5072_; uint8_t v_isShared_5073_; uint8_t v_isSharedCheck_5077_; 
lean_dec_ref(v_p_5019_);
v_a_5070_ = lean_ctor_get(v___x_5069_, 0);
v_isSharedCheck_5077_ = !lean_is_exclusive(v___x_5069_);
if (v_isSharedCheck_5077_ == 0)
{
v___x_5072_ = v___x_5069_;
v_isShared_5073_ = v_isSharedCheck_5077_;
goto v_resetjp_5071_;
}
else
{
lean_inc(v_a_5070_);
lean_dec(v___x_5069_);
v___x_5072_ = lean_box(0);
v_isShared_5073_ = v_isSharedCheck_5077_;
goto v_resetjp_5071_;
}
v_resetjp_5071_:
{
lean_object* v___x_5075_; 
if (v_isShared_5073_ == 0)
{
v___x_5075_ = v___x_5072_;
goto v_reusejp_5074_;
}
else
{
lean_object* v_reuseFailAlloc_5076_; 
v_reuseFailAlloc_5076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5076_, 0, v_a_5070_);
v___x_5075_ = v_reuseFailAlloc_5076_;
goto v_reusejp_5074_;
}
v_reusejp_5074_:
{
return v___x_5075_;
}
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
lean_object* v___x_5088_; 
lean_dec_ref(v_constraints_5045_);
v___x_5088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5088_, 0, v_p_5019_);
return v___x_5088_;
}
}
v___jp_5030_:
{
lean_object* v___x_5040_; 
v___x_5040_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(v_p_5019_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_);
if (lean_ptr_tag(v___x_5040_) == 0)
{
lean_object* v_a_5041_; lean_object* v___x_5042_; 
v_a_5041_ = lean_ctor_get(v___x_5040_, 0);
lean_inc(v_a_5041_);
lean_dec_ref_known(v___x_5040_, 1);
v___x_5042_ = l_Lean_Elab_Tactic_Omega_Problem_runOmega(v_a_5041_, v___y_5031_, v___y_5032_, v___y_5033_, v___y_5034_, v___y_5035_, v___y_5036_, v___y_5037_, v___y_5038_, v___y_5039_);
return v___x_5042_;
}
else
{
return v___x_5040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___boxed(lean_object* v_p_5089_, lean_object* v_a_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_, lean_object* v_a_5095_, lean_object* v_a_5096_, lean_object* v_a_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_){
_start:
{
uint8_t v_a_boxed_5100_; lean_object* v_res_5101_; 
v_a_boxed_5100_ = lean_unbox(v_a_5093_);
v_res_5101_ = l_Lean_Elab_Tactic_Omega_Problem_elimination(v_p_5089_, v_a_5090_, v_a_5091_, v_a_5092_, v_a_boxed_5100_, v_a_5094_, v_a_5095_, v_a_5096_, v_a_5097_, v_a_5098_);
lean_dec(v_a_5098_);
lean_dec_ref(v_a_5097_);
lean_dec(v_a_5096_);
lean_dec_ref(v_a_5095_);
lean_dec(v_a_5094_);
lean_dec_ref(v_a_5092_);
lean_dec(v_a_5091_);
lean_dec(v_a_5090_);
return v_res_5101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___boxed(lean_object* v_p_5102_, lean_object* v_a_5103_, lean_object* v_a_5104_, lean_object* v_a_5105_, lean_object* v_a_5106_, lean_object* v_a_5107_, lean_object* v_a_5108_, lean_object* v_a_5109_, lean_object* v_a_5110_, lean_object* v_a_5111_, lean_object* v_a_5112_){
_start:
{
uint8_t v_a_boxed_5113_; lean_object* v_res_5114_; 
v_a_boxed_5113_ = lean_unbox(v_a_5106_);
v_res_5114_ = l_Lean_Elab_Tactic_Omega_Problem_runOmega(v_p_5102_, v_a_5103_, v_a_5104_, v_a_5105_, v_a_boxed_5113_, v_a_5107_, v_a_5108_, v_a_5109_, v_a_5110_, v_a_5111_);
lean_dec(v_a_5111_);
lean_dec_ref(v_a_5110_);
lean_dec(v_a_5109_);
lean_dec_ref(v_a_5108_);
lean_dec(v_a_5107_);
lean_dec_ref(v_a_5105_);
lean_dec(v_a_5104_);
lean_dec(v_a_5103_);
return v_res_5114_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(lean_object* v_cls_5115_, lean_object* v_msg_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_, lean_object* v___y_5119_, uint8_t v___y_5120_, lean_object* v___y_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_, lean_object* v___y_5125_){
_start:
{
lean_object* v___x_5127_; 
v___x_5127_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_5115_, v_msg_5116_, v___y_5122_, v___y_5123_, v___y_5124_, v___y_5125_);
return v___x_5127_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___boxed(lean_object* v_cls_5128_, lean_object* v_msg_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_, lean_object* v___y_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_){
_start:
{
uint8_t v___y_14223__boxed_5140_; lean_object* v_res_5141_; 
v___y_14223__boxed_5140_ = lean_unbox(v___y_5133_);
v_res_5141_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(v_cls_5128_, v_msg_5129_, v___y_5130_, v___y_5131_, v___y_5132_, v___y_14223__boxed_5140_, v___y_5134_, v___y_5135_, v___y_5136_, v___y_5137_, v___y_5138_);
lean_dec(v___y_5138_);
lean_dec_ref(v___y_5137_);
lean_dec(v___y_5136_);
lean_dec_ref(v___y_5135_);
lean_dec(v___y_5134_);
lean_dec_ref(v___y_5132_);
lean_dec(v___y_5131_);
lean_dec(v___y_5130_);
return v_res_5141_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Omega_OmegaM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Tactic_Omega_MinNatAbs(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Omega_Core(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Omega_OmegaM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Omega_MinNatAbs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Tactic_Omega_instToExprLinearCombo = _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo();
lean_mark_persistent(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo);
l_Lean_Elab_Tactic_Omega_instToExprConstraint = _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint();
lean_mark_persistent(l_Lean_Elab_Tactic_Omega_instToExprConstraint);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Omega_Core(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam = _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam();
lean_mark_persistent(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Omega_OmegaM(uint8_t builtin);
lean_object* initialize_Lean_Elab_Tactic_Omega_MinNatAbs(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Omega_Core(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Omega_OmegaM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Tactic_Omega_MinNatAbs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Omega_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Omega_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Omega_Core(builtin);
}
#ifdef __cplusplus
}
#endif
