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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Elab_Tactic_Omega_lookup(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_paren(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkSorry(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_bmodProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_proveFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_solveEquality(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Selected variable "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__0_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__1_value)}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2_value;
static const lean_ctor_object l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3_value;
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Running Fourier-Motzkin elimination on:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1;
static const lean_string_object l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Running omega on:\n"};
static const lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_runOmega(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_elimination(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_81_; uint8_t v___x_82_; lean_object* v___x_83_; 
v___x_81_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_82_ = 0;
v___x_83_ = lean_obj_once(&l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_, &l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2__once, _init_l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__33_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_81_, v___x_82_, v___x_83_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2____boxed(lean_object* v_a_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_();
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
return v_res_87_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_box(0);
v___x_96_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__2));
v___x_97_ = l_Lean_Expr_const___override(v___x_96_, v___x_95_);
return v___x_97_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v_type_103_; 
v___x_101_ = lean_box(0);
v___x_102_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__5));
v_type_103_ = l_Lean_Expr_const___override(v___x_102_, v___x_101_);
return v_type_103_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11(void){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v___x_112_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_113_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__9));
v___x_114_ = l_Lean_mkConst(v___x_113_, v___x_112_);
return v___x_114_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12(void){
_start:
{
lean_object* v_type_115_; lean_object* v___x_116_; lean_object* v_nil_117_; 
v_type_115_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_116_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__11);
v_nil_117_ = l_Lean_Expr_app___override(v___x_116_, v_type_115_);
return v_nil_117_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15(void){
_start:
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_122_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_123_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__14));
v___x_124_ = l_Lean_mkConst(v___x_123_, v___x_122_);
return v___x_124_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16(void){
_start:
{
lean_object* v_type_125_; lean_object* v___x_126_; lean_object* v_cons_127_; 
v_type_125_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_126_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__15);
v_cons_127_ = l_Lean_Expr_app___override(v___x_126_, v_type_125_);
return v_cons_127_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_128_ = lean_unsigned_to_nat(0u);
v___x_129_ = lean_nat_to_int(v___x_128_);
return v___x_129_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = l_Lean_Level_ofNat(v___x_135_);
return v___x_136_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = lean_box(0);
v___x_138_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__21);
v___x_139_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
lean_ctor_set(v___x_139_, 1, v___x_137_);
return v___x_139_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23(void){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_140_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__22);
v___x_141_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__20));
v___x_142_ = l_Lean_Expr_const___override(v___x_141_, v___x_140_);
return v___x_142_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_box(0);
v___x_148_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__25));
v___x_149_ = l_Lean_Expr_const___override(v___x_148_, v___x_147_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0(lean_object* v___x_150_, lean_object* v_lc_151_){
_start:
{
lean_object* v_const_152_; lean_object* v_coeffs_153_; lean_object* v___x_154_; lean_object* v___y_156_; lean_object* v___x_162_; uint8_t v___x_163_; 
v_const_152_ = lean_ctor_get(v_lc_151_, 0);
lean_inc(v_const_152_);
v_coeffs_153_ = lean_ctor_get(v_lc_151_, 1);
lean_inc(v_coeffs_153_);
lean_dec_ref(v_lc_151_);
v___x_154_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__3);
v___x_162_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_163_ = lean_int_dec_le(v___x_162_, v_const_152_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_164_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_165_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_166_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_167_ = lean_int_neg(v_const_152_);
lean_dec(v_const_152_);
v___x_168_ = l_Int_toNat(v___x_167_);
lean_dec(v___x_167_);
v___x_169_ = l_Lean_instToExprInt_mkNat(v___x_168_);
v___x_170_ = l_Lean_mkApp3(v___x_164_, v___x_165_, v___x_166_, v___x_169_);
v___y_156_ = v___x_170_;
goto v___jp_155_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = l_Int_toNat(v_const_152_);
lean_dec(v_const_152_);
v___x_172_ = l_Lean_instToExprInt_mkNat(v___x_171_);
v___y_156_ = v___x_172_;
goto v___jp_155_;
}
v___jp_155_:
{
lean_object* v_nil_157_; lean_object* v___x_158_; lean_object* v_cons_159_; lean_object* v___x_160_; lean_object* v___x_161_; 
v_nil_157_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v___x_158_ = l_Lean_Expr_app___override(v___x_154_, v___y_156_);
v_cons_159_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_160_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux(lean_box(0), v___x_150_, v_nil_157_, v_cons_159_, v_coeffs_153_);
v___x_161_ = l_Lean_Expr_app___override(v___x_158_, v___x_160_);
return v___x_161_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0(void){
_start:
{
lean_object* v___x_173_; lean_object* v___f_174_; 
v___x_173_ = l_Lean_instToExprInt;
v___f_174_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0), 2, 1);
lean_closure_set(v___f_174_, 0, v___x_173_);
return v___f_174_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_box(0);
v___x_180_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__1));
v___x_181_ = l_Lean_Expr_const___override(v___x_180_, v___x_179_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3(void){
_start:
{
lean_object* v___x_182_; lean_object* v___f_183_; lean_object* v___x_184_; 
v___x_182_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__2);
v___f_183_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__0);
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v___f_183_);
lean_ctor_set(v___x_184_, 1, v___x_182_);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo(void){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___closed__3);
return v___x_185_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_192_ = lean_box(0);
v___x_193_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__1));
v___x_194_ = l_Lean_Expr_const___override(v___x_193_, v___x_192_);
return v___x_194_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_201_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__5));
v___x_202_ = l_Lean_mkConst(v___x_201_, v___x_200_);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7(void){
_start:
{
lean_object* v_type_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v_type_203_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_204_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_205_ = l_Lean_Expr_app___override(v___x_204_, v_type_203_);
return v___x_205_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_210_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_211_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__9));
v___x_212_ = l_Lean_mkConst(v___x_211_, v___x_210_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0(lean_object* v_s_213_){
_start:
{
lean_object* v_lowerBound_214_; lean_object* v_upperBound_215_; lean_object* v___x_216_; lean_object* v_type_217_; lean_object* v___y_219_; lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_225_; 
v_lowerBound_214_ = lean_ctor_get(v_s_213_, 0);
v_upperBound_215_ = lean_ctor_get(v_s_213_, 1);
v___x_216_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_217_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_214_))
{
lean_object* v_val_242_; lean_object* v___x_243_; lean_object* v___y_245_; lean_object* v___x_247_; uint8_t v___x_248_; 
v_val_242_ = lean_ctor_get(v_lowerBound_214_, 0);
v___x_243_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_247_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_248_ = lean_int_dec_le(v___x_247_, v_val_242_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_249_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_250_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_251_ = lean_int_neg(v_val_242_);
v___x_252_ = l_Int_toNat(v___x_251_);
lean_dec(v___x_251_);
v___x_253_ = l_Lean_instToExprInt_mkNat(v___x_252_);
v___x_254_ = l_Lean_mkApp3(v___x_249_, v_type_217_, v___x_250_, v___x_253_);
v___y_245_ = v___x_254_;
goto v___jp_244_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = l_Int_toNat(v_val_242_);
v___x_256_ = l_Lean_instToExprInt_mkNat(v___x_255_);
v___y_245_ = v___x_256_;
goto v___jp_244_;
}
v___jp_244_:
{
lean_object* v___x_246_; 
v___x_246_ = l_Lean_mkAppB(v___x_243_, v_type_217_, v___y_245_);
v___y_225_ = v___x_246_;
goto v___jp_224_;
}
}
else
{
lean_object* v___x_241_; 
v___x_241_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_225_ = v___x_241_;
goto v___jp_224_;
}
v___jp_218_:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
lean_inc_ref(v___y_219_);
v___x_222_ = l_Lean_mkAppB(v___y_219_, v_type_217_, v___y_221_);
v___x_223_ = l_Lean_Expr_app___override(v___y_220_, v___x_222_);
return v___x_223_;
}
v___jp_224_:
{
lean_object* v___x_226_; 
v___x_226_ = l_Lean_Expr_app___override(v___x_216_, v___y_225_);
if (!lean_is_scalar(v_upperBound_215_))
{
lean_object* v_val_229_; lean_object* v___x_230_; lean_object* v___x_231_; uint8_t v___x_232_; 
v_val_229_ = lean_ctor_get(v_upperBound_215_, 0);
v___x_230_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_231_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_232_ = lean_int_dec_le(v___x_231_, v_val_229_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
v___x_233_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_234_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_235_ = lean_int_neg(v_val_229_);
v___x_236_ = l_Int_toNat(v___x_235_);
lean_dec(v___x_235_);
v___x_237_ = l_Lean_instToExprInt_mkNat(v___x_236_);
v___x_238_ = l_Lean_mkApp3(v___x_233_, v_type_217_, v___x_234_, v___x_237_);
v___y_219_ = v___x_230_;
v___y_220_ = v___x_226_;
v___y_221_ = v___x_238_;
goto v___jp_218_;
}
else
{
lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_239_ = l_Int_toNat(v_val_229_);
v___x_240_ = l_Lean_instToExprInt_mkNat(v___x_239_);
v___y_219_ = v___x_230_;
v___y_220_ = v___x_226_;
v___y_221_ = v___x_240_;
goto v___jp_218_;
}
}
else
{
lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_227_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_228_ = l_Lean_Expr_app___override(v___x_226_, v___x_227_);
return v___x_228_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___boxed(lean_object* v_s_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0(v_s_257_);
lean_dec_ref(v_s_257_);
return v_res_258_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2(void){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_264_ = lean_box(0);
v___x_265_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__1));
v___x_266_ = l_Lean_Expr_const___override(v___x_265_, v___x_264_);
return v___x_266_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3(void){
_start:
{
lean_object* v___x_267_; lean_object* v___f_268_; lean_object* v___x_269_; 
v___x_267_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__2);
v___f_268_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__0));
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v___f_268_);
lean_ctor_set(v___x_269_, 1, v___x_267_);
return v___x_269_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint(void){
_start:
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___closed__3);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg(lean_object* v_x_271_){
_start:
{
lean_object* v___x_272_; 
v___x_272_ = lean_obj_tag_nat(v_x_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg___boxed(lean_object* v_x_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___redArg(v_x_273_);
lean_dec_ref(v_x_273_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl(lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_x_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = lean_obj_tag_nat(v_x_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl___boxed(lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_x_281_){
_start:
{
lean_object* v_res_282_; 
v_res_282_ = l_Lean_Elab_Tactic_Omega_Justification_ctorIdx___impl(v_a_279_, v_a_280_, v_x_281_);
lean_dec_ref(v_x_281_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(lean_object* v_t_283_, lean_object* v_k_284_){
_start:
{
switch(lean_ptr_tag(v_t_283_))
{
case 0:
{
lean_object* v_s_285_; lean_object* v_x_286_; lean_object* v_i_287_; lean_object* v___x_288_; 
v_s_285_ = lean_ctor_get(v_t_283_, 0);
lean_inc_ref(v_s_285_);
v_x_286_ = lean_ctor_get(v_t_283_, 1);
lean_inc(v_x_286_);
v_i_287_ = lean_ctor_get(v_t_283_, 2);
lean_inc(v_i_287_);
lean_dec_ref_known(v_t_283_, 3);
v___x_288_ = lean_apply_3(v_k_284_, v_s_285_, v_x_286_, v_i_287_);
return v___x_288_;
}
case 1:
{
lean_object* v_s_289_; lean_object* v_c_290_; lean_object* v_j_291_; lean_object* v___x_292_; 
v_s_289_ = lean_ctor_get(v_t_283_, 0);
lean_inc_ref(v_s_289_);
v_c_290_ = lean_ctor_get(v_t_283_, 1);
lean_inc(v_c_290_);
v_j_291_ = lean_ctor_get(v_t_283_, 2);
lean_inc_ref(v_j_291_);
lean_dec_ref_known(v_t_283_, 3);
v___x_292_ = lean_apply_3(v_k_284_, v_s_289_, v_c_290_, v_j_291_);
return v___x_292_;
}
case 2:
{
lean_object* v_s_293_; lean_object* v_t_294_; lean_object* v_c_295_; lean_object* v_j_296_; lean_object* v_k_297_; lean_object* v___x_298_; 
v_s_293_ = lean_ctor_get(v_t_283_, 0);
lean_inc_ref(v_s_293_);
v_t_294_ = lean_ctor_get(v_t_283_, 1);
lean_inc_ref(v_t_294_);
v_c_295_ = lean_ctor_get(v_t_283_, 2);
lean_inc(v_c_295_);
v_j_296_ = lean_ctor_get(v_t_283_, 3);
lean_inc_ref(v_j_296_);
v_k_297_ = lean_ctor_get(v_t_283_, 4);
lean_inc_ref(v_k_297_);
lean_dec_ref_known(v_t_283_, 5);
v___x_298_ = lean_apply_5(v_k_284_, v_s_293_, v_t_294_, v_c_295_, v_j_296_, v_k_297_);
return v___x_298_;
}
case 3:
{
lean_object* v_s_299_; lean_object* v_t_300_; lean_object* v_x_301_; lean_object* v_y_302_; lean_object* v_a_303_; lean_object* v_j_304_; lean_object* v_b_305_; lean_object* v_k_306_; lean_object* v___x_307_; 
v_s_299_ = lean_ctor_get(v_t_283_, 0);
lean_inc_ref(v_s_299_);
v_t_300_ = lean_ctor_get(v_t_283_, 1);
lean_inc_ref(v_t_300_);
v_x_301_ = lean_ctor_get(v_t_283_, 2);
lean_inc(v_x_301_);
v_y_302_ = lean_ctor_get(v_t_283_, 3);
lean_inc(v_y_302_);
v_a_303_ = lean_ctor_get(v_t_283_, 4);
lean_inc(v_a_303_);
v_j_304_ = lean_ctor_get(v_t_283_, 5);
lean_inc_ref(v_j_304_);
v_b_305_ = lean_ctor_get(v_t_283_, 6);
lean_inc(v_b_305_);
v_k_306_ = lean_ctor_get(v_t_283_, 7);
lean_inc_ref(v_k_306_);
lean_dec_ref_known(v_t_283_, 8);
v___x_307_ = lean_apply_8(v_k_284_, v_s_299_, v_t_300_, v_x_301_, v_y_302_, v_a_303_, v_j_304_, v_b_305_, v_k_306_);
return v___x_307_;
}
case 4:
{
lean_object* v_m_308_; lean_object* v_r_309_; lean_object* v_i_310_; lean_object* v_x_311_; lean_object* v_j_312_; lean_object* v___x_313_; 
v_m_308_ = lean_ctor_get(v_t_283_, 0);
lean_inc(v_m_308_);
v_r_309_ = lean_ctor_get(v_t_283_, 1);
lean_inc(v_r_309_);
v_i_310_ = lean_ctor_get(v_t_283_, 2);
lean_inc(v_i_310_);
v_x_311_ = lean_ctor_get(v_t_283_, 3);
lean_inc(v_x_311_);
v_j_312_ = lean_ctor_get(v_t_283_, 4);
lean_inc_ref(v_j_312_);
lean_dec_ref_known(v_t_283_, 5);
v___x_313_ = lean_apply_5(v_k_284_, v_m_308_, v_r_309_, v_i_310_, v_x_311_, v_j_312_);
return v___x_313_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim(lean_object* v_motive_314_, lean_object* v_ctorIdx_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_t_318_, lean_object* v_h_319_, lean_object* v_k_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_318_, v_k_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_ctorElim___boxed(lean_object* v_motive_322_, lean_object* v_ctorIdx_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_t_326_, lean_object* v_h_327_, lean_object* v_k_328_){
_start:
{
lean_object* v_res_329_; 
v_res_329_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim(v_motive_322_, v_ctorIdx_323_, v_a_324_, v_a_325_, v_t_326_, v_h_327_, v_k_328_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_ctorIdx_323_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___redArg(lean_object* v_t_330_, lean_object* v_assumption_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_330_, v_assumption_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim(lean_object* v_motive_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_t_336_, lean_object* v_h_337_, lean_object* v_assumption_338_){
_start:
{
lean_object* v___x_339_; 
v___x_339_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_336_, v_assumption_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_assumption_elim___boxed(lean_object* v_motive_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_t_343_, lean_object* v_h_344_, lean_object* v_assumption_345_){
_start:
{
lean_object* v_res_346_; 
v_res_346_ = l_Lean_Elab_Tactic_Omega_Justification_assumption_elim(v_motive_340_, v_a_341_, v_a_342_, v_t_343_, v_h_344_, v_assumption_345_);
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___redArg(lean_object* v_t_347_, lean_object* v_tidy_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_347_, v_tidy_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim(lean_object* v_motive_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_tidy_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_353_, v_tidy_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_elim___boxed(lean_object* v_motive_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_t_360_, lean_object* v_h_361_, lean_object* v_tidy_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Lean_Elab_Tactic_Omega_Justification_tidy_elim(v_motive_357_, v_a_358_, v_a_359_, v_t_360_, v_h_361_, v_tidy_362_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
return v_res_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___redArg(lean_object* v_t_364_, lean_object* v_combine_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_364_, v_combine_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim(lean_object* v_motive_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_t_370_, lean_object* v_h_371_, lean_object* v_combine_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_370_, v_combine_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combine_elim___boxed(lean_object* v_motive_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_t_377_, lean_object* v_h_378_, lean_object* v_combine_379_){
_start:
{
lean_object* v_res_380_; 
v_res_380_ = l_Lean_Elab_Tactic_Omega_Justification_combine_elim(v_motive_374_, v_a_375_, v_a_376_, v_t_377_, v_h_378_, v_combine_379_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
return v_res_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___redArg(lean_object* v_t_381_, lean_object* v_combo_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_381_, v_combo_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim(lean_object* v_motive_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_t_387_, lean_object* v_h_388_, lean_object* v_combo_389_){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_387_, v_combo_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combo_elim___boxed(lean_object* v_motive_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_t_394_, lean_object* v_h_395_, lean_object* v_combo_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Elab_Tactic_Omega_Justification_combo_elim(v_motive_391_, v_a_392_, v_a_393_, v_t_394_, v_h_395_, v_combo_396_);
lean_dec(v_a_393_);
lean_dec_ref(v_a_392_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___redArg(lean_object* v_t_398_, lean_object* v_bmod_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_398_, v_bmod_399_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim(lean_object* v_motive_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_t_404_, lean_object* v_h_405_, lean_object* v_bmod_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_Elab_Tactic_Omega_Justification_ctorElim___redArg(v_t_404_, v_bmod_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmod_elim___boxed(lean_object* v_motive_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_t_411_, lean_object* v_h_412_, lean_object* v_bmod_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = l_Lean_Elab_Tactic_Omega_Justification_bmod_elim(v_motive_408_, v_a_409_, v_a_410_, v_t_411_, v_h_412_, v_bmod_413_);
lean_dec(v_a_410_);
lean_dec_ref(v_a_409_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidy_x3f(lean_object* v_s_415_, lean_object* v_c_416_, lean_object* v_j_417_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
lean_inc(v_c_416_);
lean_inc_ref(v_s_415_);
v___x_418_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_418_, 0, v_s_415_);
lean_ctor_set(v___x_418_, 1, v_c_416_);
lean_inc_ref(v___x_418_);
v___x_419_ = l_Lean_Omega_tidy_x3f(v___x_418_);
if (!lean_is_scalar(v___x_419_))
{
lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_439_; 
v_isSharedCheck_439_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_439_ == 0)
{
lean_object* v_unused_440_; 
v_unused_440_ = lean_ctor_get(v___x_419_, 0);
lean_dec(v_unused_440_);
v___x_422_ = v___x_419_;
v_isShared_423_ = v_isSharedCheck_439_;
goto v_resetjp_421_;
}
else
{
lean_dec(v___x_419_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_439_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_424_; lean_object* v_fst_425_; lean_object* v_snd_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_438_; 
v___x_424_ = l_Lean_Omega_tidy(v___x_418_);
v_fst_425_ = lean_ctor_get(v___x_424_, 0);
v_snd_426_ = lean_ctor_get(v___x_424_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_424_);
if (v_isSharedCheck_438_ == 0)
{
v___x_428_ = v___x_424_;
v_isShared_429_ = v_isSharedCheck_438_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_snd_426_);
lean_inc(v_fst_425_);
lean_dec(v___x_424_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_438_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_430_; lean_object* v___x_432_; 
v___x_430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_430_, 0, v_s_415_);
lean_ctor_set(v___x_430_, 1, v_c_416_);
lean_ctor_set(v___x_430_, 2, v_j_417_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 1, v___x_430_);
lean_ctor_set(v___x_428_, 0, v_snd_426_);
v___x_432_ = v___x_428_;
goto v_reusejp_431_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v_snd_426_);
lean_ctor_set(v_reuseFailAlloc_437_, 1, v___x_430_);
v___x_432_ = v_reuseFailAlloc_437_;
goto v_reusejp_431_;
}
v_reusejp_431_:
{
lean_object* v___x_433_; lean_object* v___x_435_; 
v___x_433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_433_, 0, v_fst_425_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
if (v_isShared_423_ == 0)
{
lean_ctor_set(v___x_422_, 0, v___x_433_);
v___x_435_ = v___x_422_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v___x_433_);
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
}
else
{
lean_object* v___x_420_; 
lean_dec_ref_known(v___x_418_, 2);
lean_dec_ref(v_j_417_);
lean_dec(v_c_416_);
lean_dec_ref(v_s_415_);
v___x_420_ = lean_box(0);
return v___x_420_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(lean_object* v_s_441_, lean_object* v_replacement_442_, lean_object* v_a_443_, lean_object* v_b_444_){
_start:
{
lean_object* v_it_446_; lean_object* v_startPos_447_; lean_object* v_endPos_448_; lean_object* v_it_457_; 
switch(lean_obj_tag(v_a_443_))
{
case 0:
{
lean_object* v_pos_463_; lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_475_; 
v_pos_463_ = lean_ctor_get(v_a_443_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v_a_443_);
if (v_isSharedCheck_475_ == 0)
{
v___x_465_ = v_a_443_;
v_isShared_466_ = v_isSharedCheck_475_;
goto v_resetjp_464_;
}
else
{
lean_inc(v_pos_463_);
lean_dec(v_a_443_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_475_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v_startInclusive_467_; lean_object* v_endExclusive_468_; lean_object* v___x_469_; uint8_t v_decide_470_; 
v_startInclusive_467_ = lean_ctor_get(v_s_441_, 1);
v_endExclusive_468_ = lean_ctor_get(v_s_441_, 2);
v___x_469_ = lean_nat_sub(v_endExclusive_468_, v_startInclusive_467_);
v_decide_470_ = lean_nat_dec_eq(v_pos_463_, v___x_469_);
lean_dec(v___x_469_);
if (v_decide_470_ == 0)
{
lean_object* v___x_472_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set_tag(v___x_465_, 1);
v___x_472_ = v___x_465_;
goto v_reusejp_471_;
}
else
{
lean_object* v_reuseFailAlloc_473_; 
v_reuseFailAlloc_473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_473_, 0, v_pos_463_);
v___x_472_ = v_reuseFailAlloc_473_;
goto v_reusejp_471_;
}
v_reusejp_471_:
{
v_it_457_ = v___x_472_;
goto v___jp_456_;
}
}
else
{
lean_object* v___x_474_; 
lean_del_object(v___x_465_);
lean_dec(v_pos_463_);
v___x_474_ = lean_box(3);
v_it_457_ = v___x_474_;
goto v___jp_456_;
}
}
}
case 1:
{
lean_object* v_pos_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_488_; 
v_pos_476_ = lean_ctor_get(v_a_443_, 0);
v_isSharedCheck_488_ = !lean_is_exclusive(v_a_443_);
if (v_isSharedCheck_488_ == 0)
{
v___x_478_ = v_a_443_;
v_isShared_479_ = v_isSharedCheck_488_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_pos_476_);
lean_dec(v_a_443_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_488_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v_str_480_; lean_object* v_startInclusive_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
v_str_480_ = lean_ctor_get(v_s_441_, 0);
v_startInclusive_481_ = lean_ctor_get(v_s_441_, 1);
v___x_482_ = lean_nat_add(v_startInclusive_481_, v_pos_476_);
v___x_483_ = lean_string_utf8_next_fast(v_str_480_, v___x_482_);
lean_dec(v___x_482_);
v___x_484_ = lean_nat_sub(v___x_483_, v_startInclusive_481_);
lean_inc(v___x_484_);
if (v_isShared_479_ == 0)
{
lean_ctor_set_tag(v___x_478_, 0);
lean_ctor_set(v___x_478_, 0, v___x_484_);
v___x_486_ = v___x_478_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_484_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
v_it_446_ = v___x_486_;
v_startPos_447_ = v_pos_476_;
v_endPos_448_ = v___x_484_;
goto v___jp_445_;
}
}
}
case 2:
{
lean_object* v_needle_489_; lean_object* v_table_490_; lean_object* v_stackPos_491_; lean_object* v_needlePos_492_; lean_object* v___x_494_; uint8_t v_isShared_495_; uint8_t v_isSharedCheck_551_; 
v_needle_489_ = lean_ctor_get(v_a_443_, 0);
v_table_490_ = lean_ctor_get(v_a_443_, 1);
v_stackPos_491_ = lean_ctor_get(v_a_443_, 2);
v_needlePos_492_ = lean_ctor_get(v_a_443_, 3);
v_isSharedCheck_551_ = !lean_is_exclusive(v_a_443_);
if (v_isSharedCheck_551_ == 0)
{
v___x_494_ = v_a_443_;
v_isShared_495_ = v_isSharedCheck_551_;
goto v_resetjp_493_;
}
else
{
lean_inc(v_needlePos_492_);
lean_inc(v_stackPos_491_);
lean_inc(v_table_490_);
lean_inc(v_needle_489_);
lean_dec(v_a_443_);
v___x_494_ = lean_box(0);
v_isShared_495_ = v_isSharedCheck_551_;
goto v_resetjp_493_;
}
v_resetjp_493_:
{
lean_object* v_str_496_; lean_object* v_startInclusive_497_; lean_object* v_endExclusive_498_; lean_object* v_str_499_; lean_object* v_startInclusive_500_; lean_object* v_endExclusive_501_; lean_object* v_basePos_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; uint8_t v___x_506_; 
v_str_496_ = lean_ctor_get(v_needle_489_, 0);
v_startInclusive_497_ = lean_ctor_get(v_needle_489_, 1);
v_endExclusive_498_ = lean_ctor_get(v_needle_489_, 2);
v_str_499_ = lean_ctor_get(v_s_441_, 0);
v_startInclusive_500_ = lean_ctor_get(v_s_441_, 1);
v_endExclusive_501_ = lean_ctor_get(v_s_441_, 2);
v_basePos_502_ = lean_nat_sub(v_stackPos_491_, v_needlePos_492_);
v___x_503_ = lean_nat_sub(v_endExclusive_498_, v_startInclusive_497_);
v___x_504_ = lean_nat_add(v_basePos_502_, v___x_503_);
v___x_505_ = lean_nat_sub(v_endExclusive_501_, v_startInclusive_500_);
v___x_506_ = lean_nat_dec_le(v___x_504_, v___x_505_);
lean_dec(v___x_504_);
if (v___x_506_ == 0)
{
uint8_t v___x_507_; 
lean_dec(v___x_503_);
lean_del_object(v___x_494_);
lean_dec(v_needlePos_492_);
lean_dec(v_stackPos_491_);
lean_dec_ref(v_table_490_);
lean_dec_ref(v_needle_489_);
v___x_507_ = lean_nat_dec_lt(v_basePos_502_, v___x_505_);
if (v___x_507_ == 0)
{
lean_dec(v___x_505_);
lean_dec(v_basePos_502_);
lean_dec_ref(v_s_441_);
return v_b_444_;
}
else
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = l_String_Slice_pos_x21(v_s_441_, v_basePos_502_);
lean_dec(v_basePos_502_);
v___x_509_ = lean_box(3);
v_it_446_ = v___x_509_;
v_startPos_447_ = v___x_508_;
v_endPos_448_ = v___x_505_;
goto v___jp_445_;
}
}
else
{
lean_object* v___x_510_; uint8_t v_stackByte_511_; lean_object* v___x_512_; uint8_t v_patByte_513_; uint8_t v___x_514_; 
lean_dec(v___x_505_);
v___x_510_ = lean_nat_add(v_startInclusive_500_, v_stackPos_491_);
v_stackByte_511_ = lean_string_get_byte_fast(v_str_499_, v___x_510_);
v___x_512_ = lean_nat_add(v_startInclusive_497_, v_needlePos_492_);
v_patByte_513_ = lean_string_get_byte_fast(v_str_496_, v___x_512_);
v___x_514_ = lean_uint8_dec_eq(v_stackByte_511_, v_patByte_513_);
if (v___x_514_ == 0)
{
lean_object* v___x_515_; uint8_t v_decide_516_; 
lean_dec(v___x_503_);
v___x_515_ = lean_unsigned_to_nat(0u);
v_decide_516_ = lean_nat_dec_eq(v_needlePos_492_, v___x_515_);
if (v_decide_516_ == 0)
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v_newNeedlePos_519_; uint8_t v___x_520_; 
v___x_517_ = lean_unsigned_to_nat(1u);
v___x_518_ = lean_nat_sub(v_needlePos_492_, v___x_517_);
lean_dec(v_needlePos_492_);
v_newNeedlePos_519_ = lean_array_fget_borrowed(v_table_490_, v___x_518_);
lean_dec(v___x_518_);
v___x_520_ = lean_nat_dec_eq(v_newNeedlePos_519_, v___x_515_);
if (v___x_520_ == 0)
{
lean_object* v_oldBasePos_521_; lean_object* v___x_522_; lean_object* v_newBasePos_523_; lean_object* v___x_525_; 
lean_inc(v_newNeedlePos_519_);
v_oldBasePos_521_ = l_String_Slice_pos_x21(v_s_441_, v_basePos_502_);
lean_dec(v_basePos_502_);
v___x_522_ = lean_nat_sub(v_stackPos_491_, v_newNeedlePos_519_);
v_newBasePos_523_ = l_String_Slice_pos_x21(v_s_441_, v___x_522_);
lean_dec(v___x_522_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 3, v_newNeedlePos_519_);
v___x_525_ = v___x_494_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_needle_489_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_table_490_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_stackPos_491_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_newNeedlePos_519_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
v_it_446_ = v___x_525_;
v_startPos_447_ = v_oldBasePos_521_;
v_endPos_448_ = v_newBasePos_523_;
goto v___jp_445_;
}
}
else
{
lean_object* v_basePos_527_; lean_object* v_nextStackPos_528_; lean_object* v___x_530_; 
v_basePos_527_ = l_String_Slice_pos_x21(v_s_441_, v_basePos_502_);
lean_dec(v_basePos_502_);
v_nextStackPos_528_ = l_String_Slice_posGE___redArg(v_s_441_, v_stackPos_491_);
lean_inc(v_nextStackPos_528_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 3, v___x_515_);
lean_ctor_set(v___x_494_, 2, v_nextStackPos_528_);
v___x_530_ = v___x_494_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v_needle_489_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_table_490_);
lean_ctor_set(v_reuseFailAlloc_531_, 2, v_nextStackPos_528_);
lean_ctor_set(v_reuseFailAlloc_531_, 3, v___x_515_);
v___x_530_ = v_reuseFailAlloc_531_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
v_it_446_ = v___x_530_;
v_startPos_447_ = v_basePos_527_;
v_endPos_448_ = v_nextStackPos_528_;
goto v___jp_445_;
}
}
}
else
{
lean_object* v_basePos_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v_nextStackPos_535_; lean_object* v___x_537_; 
lean_dec(v_basePos_502_);
lean_dec(v_needlePos_492_);
v_basePos_532_ = l_String_Slice_pos_x21(v_s_441_, v_stackPos_491_);
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_add(v_stackPos_491_, v___x_533_);
lean_dec(v_stackPos_491_);
v_nextStackPos_535_ = l_String_Slice_posGE___redArg(v_s_441_, v___x_534_);
lean_inc(v_nextStackPos_535_);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 3, v___x_515_);
lean_ctor_set(v___x_494_, 2, v_nextStackPos_535_);
v___x_537_ = v___x_494_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v_needle_489_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_table_490_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v_nextStackPos_535_);
lean_ctor_set(v_reuseFailAlloc_538_, 3, v___x_515_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
v_it_446_ = v___x_537_;
v_startPos_447_ = v_basePos_532_;
v_endPos_448_ = v_nextStackPos_535_;
goto v___jp_445_;
}
}
}
else
{
lean_object* v___x_539_; lean_object* v_nextStackPos_540_; lean_object* v_nextNeedlePos_541_; uint8_t v_decide_542_; 
lean_dec(v_basePos_502_);
v___x_539_ = lean_unsigned_to_nat(1u);
v_nextStackPos_540_ = lean_nat_add(v_stackPos_491_, v___x_539_);
lean_dec(v_stackPos_491_);
v_nextNeedlePos_541_ = lean_nat_add(v_needlePos_492_, v___x_539_);
lean_dec(v_needlePos_492_);
v_decide_542_ = lean_nat_dec_eq(v_nextNeedlePos_541_, v___x_503_);
lean_dec(v___x_503_);
if (v_decide_542_ == 0)
{
lean_object* v___x_544_; 
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 3, v_nextNeedlePos_541_);
lean_ctor_set(v___x_494_, 2, v_nextStackPos_540_);
v___x_544_ = v___x_494_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v_needle_489_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v_table_490_);
lean_ctor_set(v_reuseFailAlloc_546_, 2, v_nextStackPos_540_);
lean_ctor_set(v_reuseFailAlloc_546_, 3, v_nextNeedlePos_541_);
v___x_544_ = v_reuseFailAlloc_546_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
v_a_443_ = v___x_544_;
goto _start;
}
}
else
{
lean_object* v___x_547_; lean_object* v___x_549_; 
lean_dec(v_nextNeedlePos_541_);
v___x_547_ = lean_unsigned_to_nat(0u);
if (v_isShared_495_ == 0)
{
lean_ctor_set(v___x_494_, 3, v___x_547_);
lean_ctor_set(v___x_494_, 2, v_nextStackPos_540_);
v___x_549_ = v___x_494_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_needle_489_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_table_490_);
lean_ctor_set(v_reuseFailAlloc_550_, 2, v_nextStackPos_540_);
lean_ctor_set(v_reuseFailAlloc_550_, 3, v___x_547_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
v_it_457_ = v___x_549_;
goto v___jp_456_;
}
}
}
}
}
}
case 3:
{
lean_dec_ref(v_s_441_);
return v_b_444_;
}
default: LEAN_UNREACHABLE();
}
v___jp_445_:
{
lean_object* v___x_449_; lean_object* v_str_450_; lean_object* v_startInclusive_451_; lean_object* v_endExclusive_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
lean_inc_ref(v_s_441_);
v___x_449_ = l_String_Slice_slice_x21(v_s_441_, v_startPos_447_, v_endPos_448_);
lean_dec(v_endPos_448_);
lean_dec(v_startPos_447_);
v_str_450_ = lean_ctor_get(v___x_449_, 0);
lean_inc_ref(v_str_450_);
v_startInclusive_451_ = lean_ctor_get(v___x_449_, 1);
lean_inc(v_startInclusive_451_);
v_endExclusive_452_ = lean_ctor_get(v___x_449_, 2);
lean_inc(v_endExclusive_452_);
lean_dec_ref(v___x_449_);
v___x_453_ = lean_string_utf8_extract_fast(v_str_450_, v_startInclusive_451_, v_endExclusive_452_);
lean_dec(v_endExclusive_452_);
lean_dec(v_startInclusive_451_);
lean_dec_ref(v_str_450_);
v___x_454_ = lean_string_append(v_b_444_, v___x_453_);
lean_dec_ref(v___x_453_);
v_a_443_ = v_it_446_;
v_b_444_ = v___x_454_;
goto _start;
}
v___jp_456_:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_string_utf8_byte_size(v_replacement_442_);
v___x_460_ = lean_string_utf8_extract_fast(v_replacement_442_, v___x_458_, v___x_459_);
v___x_461_ = lean_string_append(v_b_444_, v___x_460_);
lean_dec_ref(v___x_460_);
v_a_443_ = v_it_457_;
v_b_444_ = v___x_461_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg___boxed(lean_object* v_s_552_, lean_object* v_replacement_553_, lean_object* v_a_554_, lean_object* v_b_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_552_, v_replacement_553_, v_a_554_, v_b_555_);
lean_dec_ref(v_replacement_553_);
return v_res_556_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2));
v___x_564_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_563_);
return v___x_564_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; 
v___x_565_ = lean_unsigned_to_nat(0u);
v___x_566_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3, &l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3_once, _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__3);
v___x_567_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__2));
v___x_568_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v___x_566_);
lean_ctor_set(v___x_568_, 2, v___x_565_);
lean_ctor_set(v___x_568_, 3, v___x_565_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(lean_object* v_s_569_, lean_object* v_replacement_570_){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_571_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_572_ = lean_obj_once(&l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4, &l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4_once, _init_l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__4);
v___x_573_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_569_, v_replacement_570_, v___x_572_, v___x_571_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___boxed(lean_object* v_s_574_, lean_object* v_replacement_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v_s_574_, v_replacement_575_);
lean_dec_ref(v_replacement_575_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(lean_object* v_s_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_580_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__0));
v___x_581_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet___closed__1));
v___x_582_ = lean_unsigned_to_nat(0u);
v___x_583_ = lean_string_utf8_byte_size(v_s_579_);
v___x_584_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_584_, 0, v_s_579_);
lean_ctor_set(v___x_584_, 1, v___x_582_);
lean_ctor_set(v___x_584_, 2, v___x_583_);
v___x_585_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v___x_584_, v___x_581_);
v___x_586_ = lean_string_append(v___x_580_, v___x_585_);
lean_dec_ref(v___x_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0(lean_object* v_s_587_, lean_object* v_pattern_588_, lean_object* v_replacement_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg(v_s_587_, v_replacement_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___boxed(lean_object* v_s_591_, lean_object* v_pattern_592_, lean_object* v_replacement_593_){
_start:
{
lean_object* v_res_594_; 
v_res_594_ = l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0(v_s_591_, v_pattern_592_, v_replacement_593_);
lean_dec_ref(v_replacement_593_);
lean_dec_ref(v_pattern_592_);
return v_res_594_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0(lean_object* v_s_595_, lean_object* v_replacement_596_, lean_object* v_inst_597_, lean_object* v_R_598_, lean_object* v_a_599_, lean_object* v_b_600_, lean_object* v_c_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___redArg(v_s_595_, v_replacement_596_, v_a_599_, v_b_600_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0___boxed(lean_object* v_s_603_, lean_object* v_replacement_604_, lean_object* v_inst_605_, lean_object* v_R_606_, lean_object* v_a_607_, lean_object* v_b_608_, lean_object* v_c_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0_spec__0(v_s_603_, v_replacement_604_, v_inst_605_, v_R_606_, v_a_607_, v_b_608_, v_c_609_);
lean_dec_ref(v_replacement_604_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(lean_object* v_x_612_, lean_object* v_x_613_){
_start:
{
if (!lean_is_scalar(v_x_613_))
{
lean_object* v_head_614_; lean_object* v_tail_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
v_head_614_ = lean_ctor_get(v_x_613_, 0);
v_tail_615_ = lean_ctor_get(v_x_613_, 1);
v___x_616_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_617_ = lean_string_append(v_x_612_, v___x_616_);
v___x_618_ = l_Int_repr(v_head_614_);
v___x_619_ = lean_string_append(v___x_617_, v___x_618_);
lean_dec_ref(v___x_618_);
v_x_612_ = v___x_619_;
v_x_613_ = v_tail_615_;
goto _start;
}
else
{
return v_x_612_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___boxed(lean_object* v_x_621_, lean_object* v_x_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(v_x_621_, v_x_622_);
lean_dec(v_x_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(lean_object* v_x_627_){
_start:
{
if (!lean_is_scalar(v_x_627_))
{
lean_object* v_tail_629_; 
v_tail_629_ = lean_ctor_get(v_x_627_, 1);
if (!lean_is_scalar(v_tail_629_))
{
lean_object* v_head_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; uint32_t v___x_641_; lean_object* v___x_642_; 
v_head_636_ = lean_ctor_get(v_x_627_, 0);
v___x_637_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v___x_638_ = l_Int_repr(v_head_636_);
v___x_639_ = lean_string_append(v___x_637_, v___x_638_);
lean_dec_ref(v___x_638_);
v___x_640_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0(v___x_639_, v_tail_629_);
v___x_641_ = 93;
v___x_642_ = lean_string_push(v___x_640_, v___x_641_);
return v___x_642_;
}
else
{
lean_object* v_head_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_head_630_ = lean_ctor_get(v_x_627_, 0);
v___x_631_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v___x_632_ = l_Int_repr(v_head_630_);
v___x_633_ = lean_string_append(v___x_631_, v___x_632_);
lean_dec_ref(v___x_632_);
v___x_634_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_635_ = lean_string_append(v___x_633_, v___x_634_);
return v___x_635_;
}
}
else
{
lean_object* v___x_628_; 
v___x_628_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__0));
return v___x_628_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___boxed(lean_object* v_x_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_643_);
lean_dec(v_x_643_);
return v_res_644_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(lean_object* v_x_645_, lean_object* v_x_646_){
_start:
{
if (!lean_is_scalar(v_x_645_))
{
if (!lean_is_scalar(v_x_646_))
{
lean_object* v_head_650_; lean_object* v_tail_651_; lean_object* v_head_652_; lean_object* v_tail_653_; uint8_t v___x_654_; 
v_head_650_ = lean_ctor_get(v_x_645_, 0);
v_tail_651_ = lean_ctor_get(v_x_645_, 1);
v_head_652_ = lean_ctor_get(v_x_646_, 0);
v_tail_653_ = lean_ctor_get(v_x_646_, 1);
v___x_654_ = lean_int_dec_eq(v_head_650_, v_head_652_);
if (v___x_654_ == 0)
{
return v___x_654_;
}
else
{
v_x_645_ = v_tail_651_;
v_x_646_ = v_tail_653_;
goto _start;
}
}
else
{
uint8_t v___x_649_; 
v___x_649_ = 0;
return v___x_649_;
}
}
else
{
if (!lean_is_scalar(v_x_646_))
{
uint8_t v___x_648_; 
v___x_648_ = 0;
return v___x_648_;
}
else
{
uint8_t v___x_647_; 
v___x_647_ = 1;
return v___x_647_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1___boxed(lean_object* v_x_656_, lean_object* v_x_657_){
_start:
{
uint8_t v_res_658_; lean_object* v_r_659_; 
v_res_658_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_x_656_, v_x_657_);
lean_dec(v_x_657_);
lean_dec(v_x_656_);
v_r_659_ = lean_box(v_res_658_);
return v_r_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_toString(lean_object* v_s_677_, lean_object* v_x_678_, lean_object* v_x_679_){
_start:
{
switch(lean_ptr_tag(v_x_679_))
{
case 0:
{
lean_object* v_i_680_; lean_object* v_lowerBound_681_; lean_object* v_upperBound_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___y_687_; lean_object* v___y_694_; lean_object* v___y_695_; 
v_i_680_ = lean_ctor_get(v_x_679_, 2);
lean_inc(v_i_680_);
lean_dec_ref_known(v_x_679_, 3);
v_lowerBound_681_ = lean_ctor_get(v_s_677_, 0);
lean_inc(v_lowerBound_681_);
v_upperBound_682_ = lean_ctor_get(v_s_677_, 1);
lean_inc(v_upperBound_682_);
lean_dec_ref(v_s_677_);
v___x_683_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_678_);
lean_dec(v_x_678_);
v___x_684_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_685_ = lean_string_append(v___x_683_, v___x_684_);
if (!lean_is_scalar(v_lowerBound_681_))
{
if (!lean_is_scalar(v_upperBound_682_))
{
lean_object* v_val_736_; lean_object* v_val_737_; uint8_t v___x_738_; 
v_val_736_ = lean_ctor_get(v_lowerBound_681_, 0);
lean_inc(v_val_736_);
lean_dec_ref_known(v_lowerBound_681_, 1);
v_val_737_ = lean_ctor_get(v_upperBound_682_, 0);
lean_inc(v_val_737_);
lean_dec_ref_known(v_upperBound_682_, 1);
v___x_738_ = lean_int_dec_lt(v_val_737_, v_val_736_);
if (v___x_738_ == 0)
{
uint8_t v___x_739_; 
v___x_739_ = lean_int_dec_eq(v_val_736_, v_val_737_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; lean_object* v___y_742_; lean_object* v_intZero_757_; uint8_t v_isNeg_758_; 
v___x_740_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_757_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_758_ = lean_int_dec_lt(v_val_736_, v_intZero_757_);
if (v_isNeg_758_ == 0)
{
lean_object* v_a_759_; lean_object* v___x_760_; 
v_a_759_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v___x_760_ = l_Nat_reprFast(v_a_759_);
lean_dec(v_a_759_);
v___y_742_ = v___x_760_;
goto v___jp_741_;
}
else
{
lean_object* v_abs_761_; lean_object* v_one_762_; lean_object* v_a_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v_abs_761_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v_one_762_ = lean_unsigned_to_nat(1u);
v_a_763_ = lean_nat_sub(v_abs_761_, v_one_762_);
lean_dec(v_abs_761_);
v___x_764_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_765_ = lean_nat_add(v_a_763_, v_one_762_);
lean_dec(v_a_763_);
v___x_766_ = l_Nat_reprFast(v___x_765_);
lean_dec(v___x_765_);
v___x_767_ = lean_string_append(v___x_764_, v___x_766_);
lean_dec_ref(v___x_766_);
v___y_742_ = v___x_767_;
goto v___jp_741_;
}
v___jp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v_intZero_746_; uint8_t v_isNeg_747_; 
v___x_743_ = lean_string_append(v___x_740_, v___y_742_);
lean_dec_ref(v___y_742_);
v___x_744_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_745_ = lean_string_append(v___x_743_, v___x_744_);
v_intZero_746_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_747_ = lean_int_dec_lt(v_val_737_, v_intZero_746_);
if (v_isNeg_747_ == 0)
{
lean_object* v_a_748_; lean_object* v___x_749_; 
v_a_748_ = lean_nat_abs(v_val_737_);
lean_dec(v_val_737_);
v___x_749_ = l_Nat_reprFast(v_a_748_);
lean_dec(v_a_748_);
v___y_694_ = v___x_745_;
v___y_695_ = v___x_749_;
goto v___jp_693_;
}
else
{
lean_object* v_abs_750_; lean_object* v_one_751_; lean_object* v_a_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v_abs_750_ = lean_nat_abs(v_val_737_);
lean_dec(v_val_737_);
v_one_751_ = lean_unsigned_to_nat(1u);
v_a_752_ = lean_nat_sub(v_abs_750_, v_one_751_);
lean_dec(v_abs_750_);
v___x_753_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_754_ = lean_nat_add(v_a_752_, v_one_751_);
lean_dec(v_a_752_);
v___x_755_ = l_Nat_reprFast(v___x_754_);
lean_dec(v___x_754_);
v___x_756_ = lean_string_append(v___x_753_, v___x_755_);
lean_dec_ref(v___x_755_);
v___y_694_ = v___x_745_;
v___y_695_ = v___x_756_;
goto v___jp_693_;
}
}
}
else
{
lean_object* v___x_768_; lean_object* v___y_770_; lean_object* v_intZero_774_; uint8_t v_isNeg_775_; 
lean_dec(v_val_737_);
v___x_768_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_774_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_775_ = lean_int_dec_lt(v_val_736_, v_intZero_774_);
if (v_isNeg_775_ == 0)
{
lean_object* v_a_776_; lean_object* v___x_777_; 
v_a_776_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v___x_777_ = l_Nat_reprFast(v_a_776_);
lean_dec(v_a_776_);
v___y_770_ = v___x_777_;
goto v___jp_769_;
}
else
{
lean_object* v_abs_778_; lean_object* v_one_779_; lean_object* v_a_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v_abs_778_ = lean_nat_abs(v_val_736_);
lean_dec(v_val_736_);
v_one_779_ = lean_unsigned_to_nat(1u);
v_a_780_ = lean_nat_sub(v_abs_778_, v_one_779_);
lean_dec(v_abs_778_);
v___x_781_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_782_ = lean_nat_add(v_a_780_, v_one_779_);
lean_dec(v_a_780_);
v___x_783_ = l_Nat_reprFast(v___x_782_);
lean_dec(v___x_782_);
v___x_784_ = lean_string_append(v___x_781_, v___x_783_);
lean_dec_ref(v___x_783_);
v___y_770_ = v___x_784_;
goto v___jp_769_;
}
v___jp_769_:
{
lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
v___x_771_ = lean_string_append(v___x_768_, v___y_770_);
lean_dec_ref(v___y_770_);
v___x_772_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_773_ = lean_string_append(v___x_771_, v___x_772_);
v___y_687_ = v___x_773_;
goto v___jp_686_;
}
}
}
else
{
lean_object* v___x_785_; 
lean_dec(v_val_737_);
lean_dec(v_val_736_);
v___x_785_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_687_ = v___x_785_;
goto v___jp_686_;
}
}
else
{
lean_object* v_val_718_; lean_object* v___x_719_; lean_object* v___y_721_; lean_object* v_intZero_725_; uint8_t v_isNeg_726_; 
v_val_718_ = lean_ctor_get(v_lowerBound_681_, 0);
lean_inc(v_val_718_);
lean_dec_ref_known(v_lowerBound_681_, 1);
v___x_719_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_725_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_726_ = lean_int_dec_lt(v_val_718_, v_intZero_725_);
if (v_isNeg_726_ == 0)
{
lean_object* v_a_727_; lean_object* v___x_728_; 
v_a_727_ = lean_nat_abs(v_val_718_);
lean_dec(v_val_718_);
v___x_728_ = l_Nat_reprFast(v_a_727_);
lean_dec(v_a_727_);
v___y_721_ = v___x_728_;
goto v___jp_720_;
}
else
{
lean_object* v_abs_729_; lean_object* v_one_730_; lean_object* v_a_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v_abs_729_ = lean_nat_abs(v_val_718_);
lean_dec(v_val_718_);
v_one_730_ = lean_unsigned_to_nat(1u);
v_a_731_ = lean_nat_sub(v_abs_729_, v_one_730_);
lean_dec(v_abs_729_);
v___x_732_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_733_ = lean_nat_add(v_a_731_, v_one_730_);
lean_dec(v_a_731_);
v___x_734_ = l_Nat_reprFast(v___x_733_);
lean_dec(v___x_733_);
v___x_735_ = lean_string_append(v___x_732_, v___x_734_);
lean_dec_ref(v___x_734_);
v___y_721_ = v___x_735_;
goto v___jp_720_;
}
v___jp_720_:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_string_append(v___x_719_, v___y_721_);
lean_dec_ref(v___y_721_);
v___x_723_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_724_ = lean_string_append(v___x_722_, v___x_723_);
v___y_687_ = v___x_724_;
goto v___jp_686_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_682_))
{
lean_object* v_val_700_; lean_object* v___x_701_; lean_object* v___y_703_; lean_object* v_intZero_707_; uint8_t v_isNeg_708_; 
v_val_700_ = lean_ctor_get(v_upperBound_682_, 0);
lean_inc(v_val_700_);
lean_dec_ref_known(v_upperBound_682_, 1);
v___x_701_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_707_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_708_ = lean_int_dec_lt(v_val_700_, v_intZero_707_);
if (v_isNeg_708_ == 0)
{
lean_object* v_a_709_; lean_object* v___x_710_; 
v_a_709_ = lean_nat_abs(v_val_700_);
lean_dec(v_val_700_);
v___x_710_ = l_Nat_reprFast(v_a_709_);
lean_dec(v_a_709_);
v___y_703_ = v___x_710_;
goto v___jp_702_;
}
else
{
lean_object* v_abs_711_; lean_object* v_one_712_; lean_object* v_a_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v_abs_711_ = lean_nat_abs(v_val_700_);
lean_dec(v_val_700_);
v_one_712_ = lean_unsigned_to_nat(1u);
v_a_713_ = lean_nat_sub(v_abs_711_, v_one_712_);
lean_dec(v_abs_711_);
v___x_714_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_715_ = lean_nat_add(v_a_713_, v_one_712_);
lean_dec(v_a_713_);
v___x_716_ = l_Nat_reprFast(v___x_715_);
lean_dec(v___x_715_);
v___x_717_ = lean_string_append(v___x_714_, v___x_716_);
lean_dec_ref(v___x_716_);
v___y_703_ = v___x_717_;
goto v___jp_702_;
}
v___jp_702_:
{
lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_704_ = lean_string_append(v___x_701_, v___y_703_);
lean_dec_ref(v___y_703_);
v___x_705_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_706_ = lean_string_append(v___x_704_, v___x_705_);
v___y_687_ = v___x_706_;
goto v___jp_686_;
}
}
else
{
lean_object* v___x_699_; 
v___x_699_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_687_ = v___x_699_;
goto v___jp_686_;
}
}
v___jp_686_:
{
lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_688_ = lean_string_append(v___x_685_, v___y_687_);
lean_dec_ref(v___y_687_);
v___x_689_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__1));
v___x_690_ = lean_string_append(v___x_688_, v___x_689_);
v___x_691_ = l_Nat_reprFast(v_i_680_);
lean_dec(v_i_680_);
v___x_692_ = lean_string_append(v___x_690_, v___x_691_);
lean_dec_ref(v___x_691_);
return v___x_692_;
}
v___jp_693_:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_string_append(v___y_694_, v___y_695_);
lean_dec_ref(v___y_695_);
v___x_697_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_698_ = lean_string_append(v___x_696_, v___x_697_);
v___y_687_ = v___x_698_;
goto v___jp_686_;
}
}
case 1:
{
lean_object* v_s_786_; lean_object* v_c_787_; lean_object* v_j_788_; lean_object* v___y_790_; lean_object* v___y_791_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_806_; lean_object* v___y_807_; lean_object* v___y_808_; lean_object* v___y_813_; lean_object* v___y_814_; lean_object* v___y_815_; lean_object* v___y_820_; lean_object* v___y_821_; lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; uint8_t v___x_907_; 
v_s_786_ = lean_ctor_get(v_x_679_, 0);
lean_inc_ref(v_s_786_);
v_c_787_ = lean_ctor_get(v_x_679_, 1);
lean_inc(v_c_787_);
v_j_788_ = lean_ctor_get(v_x_679_, 2);
lean_inc_ref(v_j_788_);
lean_dec_ref_known(v_x_679_, 3);
v___x_907_ = l_Lean_Omega_instBEqConstraint_beq(v_s_677_, v_s_786_);
if (v___x_907_ == 0)
{
goto v___jp_845_;
}
else
{
uint8_t v___x_908_; 
v___x_908_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_x_678_, v_c_787_);
if (v___x_908_ == 0)
{
goto v___jp_845_;
}
else
{
lean_dec(v_x_678_);
lean_dec_ref(v_s_677_);
v_s_677_ = v_s_786_;
v_x_678_ = v_c_787_;
v_x_679_ = v_j_788_;
goto _start;
}
}
v___jp_789_:
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_792_ = lean_string_append(v___y_790_, v___y_791_);
lean_dec_ref(v___y_791_);
v___x_793_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__9));
v___x_794_ = lean_string_append(v___x_792_, v___x_793_);
v___x_795_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_786_, v_c_787_, v_j_788_);
v___x_796_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_795_);
v___x_797_ = lean_string_append(v___x_794_, v___x_796_);
lean_dec_ref(v___x_796_);
return v___x_797_;
}
v___jp_798_:
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
lean_inc_ref(v___y_800_);
v___x_802_ = lean_string_append(v___y_800_, v___y_801_);
lean_dec_ref(v___y_801_);
v___x_803_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_804_ = lean_string_append(v___x_802_, v___x_803_);
v___y_790_ = v___y_799_;
v___y_791_ = v___x_804_;
goto v___jp_789_;
}
v___jp_805_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
lean_inc_ref(v___y_806_);
v___x_809_ = lean_string_append(v___y_806_, v___y_808_);
lean_dec_ref(v___y_808_);
v___x_810_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_811_ = lean_string_append(v___x_809_, v___x_810_);
v___y_790_ = v___y_807_;
v___y_791_ = v___x_811_;
goto v___jp_789_;
}
v___jp_812_:
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_816_ = lean_string_append(v___y_813_, v___y_815_);
lean_dec_ref(v___y_815_);
v___x_817_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_818_ = lean_string_append(v___x_816_, v___x_817_);
v___y_790_ = v___y_814_;
v___y_791_ = v___x_818_;
goto v___jp_789_;
}
v___jp_819_:
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v_intZero_827_; uint8_t v_isNeg_828_; 
lean_inc_ref(v___y_822_);
v___x_824_ = lean_string_append(v___y_822_, v___y_823_);
lean_dec_ref(v___y_823_);
v___x_825_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_826_ = lean_string_append(v___x_824_, v___x_825_);
v_intZero_827_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_828_ = lean_int_dec_lt(v___y_820_, v_intZero_827_);
if (v_isNeg_828_ == 0)
{
lean_object* v_a_829_; lean_object* v___x_830_; 
v_a_829_ = lean_nat_abs(v___y_820_);
lean_dec(v___y_820_);
v___x_830_ = l_Nat_reprFast(v_a_829_);
lean_dec(v_a_829_);
v___y_813_ = v___x_826_;
v___y_814_ = v___y_821_;
v___y_815_ = v___x_830_;
goto v___jp_812_;
}
else
{
lean_object* v_abs_831_; lean_object* v_one_832_; lean_object* v_a_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v_abs_831_ = lean_nat_abs(v___y_820_);
lean_dec(v___y_820_);
v_one_832_ = lean_unsigned_to_nat(1u);
v_a_833_ = lean_nat_sub(v_abs_831_, v_one_832_);
lean_dec(v_abs_831_);
v___x_834_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_835_ = lean_nat_add(v_a_833_, v_one_832_);
lean_dec(v_a_833_);
v___x_836_ = l_Nat_reprFast(v___x_835_);
lean_dec(v___x_835_);
v___x_837_ = lean_string_append(v___x_834_, v___x_836_);
lean_dec_ref(v___x_836_);
v___y_813_ = v___x_826_;
v___y_814_ = v___y_821_;
v___y_815_ = v___x_837_;
goto v___jp_812_;
}
}
v___jp_838_:
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
lean_inc_ref(v___y_839_);
v___x_842_ = lean_string_append(v___y_839_, v___y_841_);
lean_dec_ref(v___y_841_);
v___x_843_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_844_ = lean_string_append(v___x_842_, v___x_843_);
v___y_790_ = v___y_840_;
v___y_791_ = v___x_844_;
goto v___jp_789_;
}
v___jp_845_:
{
lean_object* v_lowerBound_846_; lean_object* v_upperBound_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v_lowerBound_846_ = lean_ctor_get(v_s_677_, 0);
lean_inc(v_lowerBound_846_);
v_upperBound_847_ = lean_ctor_get(v_s_677_, 1);
lean_inc(v_upperBound_847_);
lean_dec_ref(v_s_677_);
v___x_848_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_678_);
lean_dec(v_x_678_);
v___x_849_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_850_ = lean_string_append(v___x_848_, v___x_849_);
if (!lean_is_scalar(v_lowerBound_846_))
{
if (!lean_is_scalar(v_upperBound_847_))
{
lean_object* v_val_878_; lean_object* v_val_879_; uint8_t v___x_880_; 
v_val_878_ = lean_ctor_get(v_lowerBound_846_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v_lowerBound_846_, 1);
v_val_879_ = lean_ctor_get(v_upperBound_847_, 0);
lean_inc(v_val_879_);
lean_dec_ref_known(v_upperBound_847_, 1);
v___x_880_ = lean_int_dec_lt(v_val_879_, v_val_878_);
if (v___x_880_ == 0)
{
uint8_t v___x_881_; 
v___x_881_ = lean_int_dec_eq(v_val_878_, v_val_879_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; lean_object* v_intZero_883_; uint8_t v_isNeg_884_; 
v___x_882_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_883_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_884_ = lean_int_dec_lt(v_val_878_, v_intZero_883_);
if (v_isNeg_884_ == 0)
{
lean_object* v_a_885_; lean_object* v___x_886_; 
v_a_885_ = lean_nat_abs(v_val_878_);
lean_dec(v_val_878_);
v___x_886_ = l_Nat_reprFast(v_a_885_);
lean_dec(v_a_885_);
v___y_820_ = v_val_879_;
v___y_821_ = v___x_850_;
v___y_822_ = v___x_882_;
v___y_823_ = v___x_886_;
goto v___jp_819_;
}
else
{
lean_object* v_abs_887_; lean_object* v_one_888_; lean_object* v_a_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; 
v_abs_887_ = lean_nat_abs(v_val_878_);
lean_dec(v_val_878_);
v_one_888_ = lean_unsigned_to_nat(1u);
v_a_889_ = lean_nat_sub(v_abs_887_, v_one_888_);
lean_dec(v_abs_887_);
v___x_890_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_891_ = lean_nat_add(v_a_889_, v_one_888_);
lean_dec(v_a_889_);
v___x_892_ = l_Nat_reprFast(v___x_891_);
lean_dec(v___x_891_);
v___x_893_ = lean_string_append(v___x_890_, v___x_892_);
lean_dec_ref(v___x_892_);
v___y_820_ = v_val_879_;
v___y_821_ = v___x_850_;
v___y_822_ = v___x_882_;
v___y_823_ = v___x_893_;
goto v___jp_819_;
}
}
else
{
lean_object* v___x_894_; lean_object* v_intZero_895_; uint8_t v_isNeg_896_; 
lean_dec(v_val_879_);
v___x_894_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_895_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_896_ = lean_int_dec_lt(v_val_878_, v_intZero_895_);
if (v_isNeg_896_ == 0)
{
lean_object* v_a_897_; lean_object* v___x_898_; 
v_a_897_ = lean_nat_abs(v_val_878_);
lean_dec(v_val_878_);
v___x_898_ = l_Nat_reprFast(v_a_897_);
lean_dec(v_a_897_);
v___y_839_ = v___x_894_;
v___y_840_ = v___x_850_;
v___y_841_ = v___x_898_;
goto v___jp_838_;
}
else
{
lean_object* v_abs_899_; lean_object* v_one_900_; lean_object* v_a_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v_abs_899_ = lean_nat_abs(v_val_878_);
lean_dec(v_val_878_);
v_one_900_ = lean_unsigned_to_nat(1u);
v_a_901_ = lean_nat_sub(v_abs_899_, v_one_900_);
lean_dec(v_abs_899_);
v___x_902_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_903_ = lean_nat_add(v_a_901_, v_one_900_);
lean_dec(v_a_901_);
v___x_904_ = l_Nat_reprFast(v___x_903_);
lean_dec(v___x_903_);
v___x_905_ = lean_string_append(v___x_902_, v___x_904_);
lean_dec_ref(v___x_904_);
v___y_839_ = v___x_894_;
v___y_840_ = v___x_850_;
v___y_841_ = v___x_905_;
goto v___jp_838_;
}
}
}
else
{
lean_object* v___x_906_; 
lean_dec(v_val_879_);
lean_dec(v_val_878_);
v___x_906_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_790_ = v___x_850_;
v___y_791_ = v___x_906_;
goto v___jp_789_;
}
}
else
{
lean_object* v_val_865_; lean_object* v___x_866_; lean_object* v_intZero_867_; uint8_t v_isNeg_868_; 
v_val_865_ = lean_ctor_get(v_lowerBound_846_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v_lowerBound_846_, 1);
v___x_866_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_867_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_868_ = lean_int_dec_lt(v_val_865_, v_intZero_867_);
if (v_isNeg_868_ == 0)
{
lean_object* v_a_869_; lean_object* v___x_870_; 
v_a_869_ = lean_nat_abs(v_val_865_);
lean_dec(v_val_865_);
v___x_870_ = l_Nat_reprFast(v_a_869_);
lean_dec(v_a_869_);
v___y_806_ = v___x_866_;
v___y_807_ = v___x_850_;
v___y_808_ = v___x_870_;
goto v___jp_805_;
}
else
{
lean_object* v_abs_871_; lean_object* v_one_872_; lean_object* v_a_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
v_abs_871_ = lean_nat_abs(v_val_865_);
lean_dec(v_val_865_);
v_one_872_ = lean_unsigned_to_nat(1u);
v_a_873_ = lean_nat_sub(v_abs_871_, v_one_872_);
lean_dec(v_abs_871_);
v___x_874_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_875_ = lean_nat_add(v_a_873_, v_one_872_);
lean_dec(v_a_873_);
v___x_876_ = l_Nat_reprFast(v___x_875_);
lean_dec(v___x_875_);
v___x_877_ = lean_string_append(v___x_874_, v___x_876_);
lean_dec_ref(v___x_876_);
v___y_806_ = v___x_866_;
v___y_807_ = v___x_850_;
v___y_808_ = v___x_877_;
goto v___jp_805_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_847_))
{
lean_object* v_val_852_; lean_object* v___x_853_; lean_object* v_intZero_854_; uint8_t v_isNeg_855_; 
v_val_852_ = lean_ctor_get(v_upperBound_847_, 0);
lean_inc(v_val_852_);
lean_dec_ref_known(v_upperBound_847_, 1);
v___x_853_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_854_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_855_ = lean_int_dec_lt(v_val_852_, v_intZero_854_);
if (v_isNeg_855_ == 0)
{
lean_object* v_a_856_; lean_object* v___x_857_; 
v_a_856_ = lean_nat_abs(v_val_852_);
lean_dec(v_val_852_);
v___x_857_ = l_Nat_reprFast(v_a_856_);
lean_dec(v_a_856_);
v___y_799_ = v___x_850_;
v___y_800_ = v___x_853_;
v___y_801_ = v___x_857_;
goto v___jp_798_;
}
else
{
lean_object* v_abs_858_; lean_object* v_one_859_; lean_object* v_a_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; 
v_abs_858_ = lean_nat_abs(v_val_852_);
lean_dec(v_val_852_);
v_one_859_ = lean_unsigned_to_nat(1u);
v_a_860_ = lean_nat_sub(v_abs_858_, v_one_859_);
lean_dec(v_abs_858_);
v___x_861_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_862_ = lean_nat_add(v_a_860_, v_one_859_);
lean_dec(v_a_860_);
v___x_863_ = l_Nat_reprFast(v___x_862_);
lean_dec(v___x_862_);
v___x_864_ = lean_string_append(v___x_861_, v___x_863_);
lean_dec_ref(v___x_863_);
v___y_799_ = v___x_850_;
v___y_800_ = v___x_853_;
v___y_801_ = v___x_864_;
goto v___jp_798_;
}
}
else
{
lean_object* v___x_851_; 
v___x_851_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_790_ = v___x_850_;
v___y_791_ = v___x_851_;
goto v___jp_789_;
}
}
}
}
case 2:
{
lean_object* v_s_910_; lean_object* v_t_911_; lean_object* v_j_912_; lean_object* v_k_913_; lean_object* v_lowerBound_914_; lean_object* v_upperBound_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___y_920_; lean_object* v___y_933_; lean_object* v___y_934_; 
v_s_910_ = lean_ctor_get(v_x_679_, 0);
lean_inc_ref(v_s_910_);
v_t_911_ = lean_ctor_get(v_x_679_, 1);
lean_inc_ref(v_t_911_);
v_j_912_ = lean_ctor_get(v_x_679_, 3);
lean_inc_ref(v_j_912_);
v_k_913_ = lean_ctor_get(v_x_679_, 4);
lean_inc_ref(v_k_913_);
lean_dec_ref_known(v_x_679_, 5);
v_lowerBound_914_ = lean_ctor_get(v_s_677_, 0);
lean_inc(v_lowerBound_914_);
v_upperBound_915_ = lean_ctor_get(v_s_677_, 1);
lean_inc(v_upperBound_915_);
lean_dec_ref(v_s_677_);
v___x_916_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_678_);
v___x_917_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_918_ = lean_string_append(v___x_916_, v___x_917_);
if (!lean_is_scalar(v_lowerBound_914_))
{
if (!lean_is_scalar(v_upperBound_915_))
{
lean_object* v_val_975_; lean_object* v_val_976_; uint8_t v___x_977_; 
v_val_975_ = lean_ctor_get(v_lowerBound_914_, 0);
lean_inc(v_val_975_);
lean_dec_ref_known(v_lowerBound_914_, 1);
v_val_976_ = lean_ctor_get(v_upperBound_915_, 0);
lean_inc(v_val_976_);
lean_dec_ref_known(v_upperBound_915_, 1);
v___x_977_ = lean_int_dec_lt(v_val_976_, v_val_975_);
if (v___x_977_ == 0)
{
uint8_t v___x_978_; 
v___x_978_ = lean_int_dec_eq(v_val_975_, v_val_976_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; lean_object* v___y_981_; lean_object* v_intZero_996_; uint8_t v_isNeg_997_; 
v___x_979_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_996_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_997_ = lean_int_dec_lt(v_val_975_, v_intZero_996_);
if (v_isNeg_997_ == 0)
{
lean_object* v_a_998_; lean_object* v___x_999_; 
v_a_998_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v___x_999_ = l_Nat_reprFast(v_a_998_);
lean_dec(v_a_998_);
v___y_981_ = v___x_999_;
goto v___jp_980_;
}
else
{
lean_object* v_abs_1000_; lean_object* v_one_1001_; lean_object* v_a_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; 
v_abs_1000_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v_one_1001_ = lean_unsigned_to_nat(1u);
v_a_1002_ = lean_nat_sub(v_abs_1000_, v_one_1001_);
lean_dec(v_abs_1000_);
v___x_1003_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1004_ = lean_nat_add(v_a_1002_, v_one_1001_);
lean_dec(v_a_1002_);
v___x_1005_ = l_Nat_reprFast(v___x_1004_);
lean_dec(v___x_1004_);
v___x_1006_ = lean_string_append(v___x_1003_, v___x_1005_);
lean_dec_ref(v___x_1005_);
v___y_981_ = v___x_1006_;
goto v___jp_980_;
}
v___jp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v_intZero_985_; uint8_t v_isNeg_986_; 
v___x_982_ = lean_string_append(v___x_979_, v___y_981_);
lean_dec_ref(v___y_981_);
v___x_983_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_984_ = lean_string_append(v___x_982_, v___x_983_);
v_intZero_985_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_986_ = lean_int_dec_lt(v_val_976_, v_intZero_985_);
if (v_isNeg_986_ == 0)
{
lean_object* v_a_987_; lean_object* v___x_988_; 
v_a_987_ = lean_nat_abs(v_val_976_);
lean_dec(v_val_976_);
v___x_988_ = l_Nat_reprFast(v_a_987_);
lean_dec(v_a_987_);
v___y_933_ = v___x_984_;
v___y_934_ = v___x_988_;
goto v___jp_932_;
}
else
{
lean_object* v_abs_989_; lean_object* v_one_990_; lean_object* v_a_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; 
v_abs_989_ = lean_nat_abs(v_val_976_);
lean_dec(v_val_976_);
v_one_990_ = lean_unsigned_to_nat(1u);
v_a_991_ = lean_nat_sub(v_abs_989_, v_one_990_);
lean_dec(v_abs_989_);
v___x_992_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_993_ = lean_nat_add(v_a_991_, v_one_990_);
lean_dec(v_a_991_);
v___x_994_ = l_Nat_reprFast(v___x_993_);
lean_dec(v___x_993_);
v___x_995_ = lean_string_append(v___x_992_, v___x_994_);
lean_dec_ref(v___x_994_);
v___y_933_ = v___x_984_;
v___y_934_ = v___x_995_;
goto v___jp_932_;
}
}
}
else
{
lean_object* v___x_1007_; lean_object* v___y_1009_; lean_object* v_intZero_1013_; uint8_t v_isNeg_1014_; 
lean_dec(v_val_976_);
v___x_1007_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1013_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1014_ = lean_int_dec_lt(v_val_975_, v_intZero_1013_);
if (v_isNeg_1014_ == 0)
{
lean_object* v_a_1015_; lean_object* v___x_1016_; 
v_a_1015_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v___x_1016_ = l_Nat_reprFast(v_a_1015_);
lean_dec(v_a_1015_);
v___y_1009_ = v___x_1016_;
goto v___jp_1008_;
}
else
{
lean_object* v_abs_1017_; lean_object* v_one_1018_; lean_object* v_a_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v_abs_1017_ = lean_nat_abs(v_val_975_);
lean_dec(v_val_975_);
v_one_1018_ = lean_unsigned_to_nat(1u);
v_a_1019_ = lean_nat_sub(v_abs_1017_, v_one_1018_);
lean_dec(v_abs_1017_);
v___x_1020_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1021_ = lean_nat_add(v_a_1019_, v_one_1018_);
lean_dec(v_a_1019_);
v___x_1022_ = l_Nat_reprFast(v___x_1021_);
lean_dec(v___x_1021_);
v___x_1023_ = lean_string_append(v___x_1020_, v___x_1022_);
lean_dec_ref(v___x_1022_);
v___y_1009_ = v___x_1023_;
goto v___jp_1008_;
}
v___jp_1008_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; 
v___x_1010_ = lean_string_append(v___x_1007_, v___y_1009_);
lean_dec_ref(v___y_1009_);
v___x_1011_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1012_ = lean_string_append(v___x_1010_, v___x_1011_);
v___y_920_ = v___x_1012_;
goto v___jp_919_;
}
}
}
else
{
lean_object* v___x_1024_; 
lean_dec(v_val_976_);
lean_dec(v_val_975_);
v___x_1024_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_920_ = v___x_1024_;
goto v___jp_919_;
}
}
else
{
lean_object* v_val_957_; lean_object* v___x_958_; lean_object* v___y_960_; lean_object* v_intZero_964_; uint8_t v_isNeg_965_; 
v_val_957_ = lean_ctor_get(v_lowerBound_914_, 0);
lean_inc(v_val_957_);
lean_dec_ref_known(v_lowerBound_914_, 1);
v___x_958_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_964_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_965_ = lean_int_dec_lt(v_val_957_, v_intZero_964_);
if (v_isNeg_965_ == 0)
{
lean_object* v_a_966_; lean_object* v___x_967_; 
v_a_966_ = lean_nat_abs(v_val_957_);
lean_dec(v_val_957_);
v___x_967_ = l_Nat_reprFast(v_a_966_);
lean_dec(v_a_966_);
v___y_960_ = v___x_967_;
goto v___jp_959_;
}
else
{
lean_object* v_abs_968_; lean_object* v_one_969_; lean_object* v_a_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v_abs_968_ = lean_nat_abs(v_val_957_);
lean_dec(v_val_957_);
v_one_969_ = lean_unsigned_to_nat(1u);
v_a_970_ = lean_nat_sub(v_abs_968_, v_one_969_);
lean_dec(v_abs_968_);
v___x_971_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_972_ = lean_nat_add(v_a_970_, v_one_969_);
lean_dec(v_a_970_);
v___x_973_ = l_Nat_reprFast(v___x_972_);
lean_dec(v___x_972_);
v___x_974_ = lean_string_append(v___x_971_, v___x_973_);
lean_dec_ref(v___x_973_);
v___y_960_ = v___x_974_;
goto v___jp_959_;
}
v___jp_959_:
{
lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_961_ = lean_string_append(v___x_958_, v___y_960_);
lean_dec_ref(v___y_960_);
v___x_962_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_963_ = lean_string_append(v___x_961_, v___x_962_);
v___y_920_ = v___x_963_;
goto v___jp_919_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_915_))
{
lean_object* v_val_939_; lean_object* v___x_940_; lean_object* v___y_942_; lean_object* v_intZero_946_; uint8_t v_isNeg_947_; 
v_val_939_ = lean_ctor_get(v_upperBound_915_, 0);
lean_inc(v_val_939_);
lean_dec_ref_known(v_upperBound_915_, 1);
v___x_940_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_946_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_947_ = lean_int_dec_lt(v_val_939_, v_intZero_946_);
if (v_isNeg_947_ == 0)
{
lean_object* v_a_948_; lean_object* v___x_949_; 
v_a_948_ = lean_nat_abs(v_val_939_);
lean_dec(v_val_939_);
v___x_949_ = l_Nat_reprFast(v_a_948_);
lean_dec(v_a_948_);
v___y_942_ = v___x_949_;
goto v___jp_941_;
}
else
{
lean_object* v_abs_950_; lean_object* v_one_951_; lean_object* v_a_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v_abs_950_ = lean_nat_abs(v_val_939_);
lean_dec(v_val_939_);
v_one_951_ = lean_unsigned_to_nat(1u);
v_a_952_ = lean_nat_sub(v_abs_950_, v_one_951_);
lean_dec(v_abs_950_);
v___x_953_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_954_ = lean_nat_add(v_a_952_, v_one_951_);
lean_dec(v_a_952_);
v___x_955_ = l_Nat_reprFast(v___x_954_);
lean_dec(v___x_954_);
v___x_956_ = lean_string_append(v___x_953_, v___x_955_);
lean_dec_ref(v___x_955_);
v___y_942_ = v___x_956_;
goto v___jp_941_;
}
v___jp_941_:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = lean_string_append(v___x_940_, v___y_942_);
lean_dec_ref(v___y_942_);
v___x_944_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_945_ = lean_string_append(v___x_943_, v___x_944_);
v___y_920_ = v___x_945_;
goto v___jp_919_;
}
}
else
{
lean_object* v___x_938_; 
v___x_938_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_920_ = v___x_938_;
goto v___jp_919_;
}
}
v___jp_919_:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_921_ = lean_string_append(v___x_918_, v___y_920_);
lean_dec_ref(v___y_920_);
v___x_922_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__10));
v___x_923_ = lean_string_append(v___x_921_, v___x_922_);
lean_inc(v_x_678_);
v___x_924_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_910_, v_x_678_, v_j_912_);
v___x_925_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_924_);
v___x_926_ = lean_string_append(v___x_923_, v___x_925_);
lean_dec_ref(v___x_925_);
v___x_927_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_928_ = lean_string_append(v___x_926_, v___x_927_);
v___x_929_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_t_911_, v_x_678_, v_k_913_);
v___x_930_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_929_);
v___x_931_ = lean_string_append(v___x_928_, v___x_930_);
lean_dec_ref(v___x_930_);
return v___x_931_;
}
v___jp_932_:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_935_ = lean_string_append(v___y_933_, v___y_934_);
lean_dec_ref(v___y_934_);
v___x_936_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_937_ = lean_string_append(v___x_935_, v___x_936_);
v___y_920_ = v___x_937_;
goto v___jp_919_;
}
}
case 3:
{
lean_object* v_s_1025_; lean_object* v_t_1026_; lean_object* v_x_1027_; lean_object* v_y_1028_; lean_object* v_a_1029_; lean_object* v_j_1030_; lean_object* v_b_1031_; lean_object* v_k_1032_; lean_object* v_lowerBound_1033_; lean_object* v_upperBound_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___y_1039_; lean_object* v___y_1060_; lean_object* v___y_1061_; 
v_s_1025_ = lean_ctor_get(v_x_679_, 0);
lean_inc_ref(v_s_1025_);
v_t_1026_ = lean_ctor_get(v_x_679_, 1);
lean_inc_ref(v_t_1026_);
v_x_1027_ = lean_ctor_get(v_x_679_, 2);
lean_inc(v_x_1027_);
v_y_1028_ = lean_ctor_get(v_x_679_, 3);
lean_inc(v_y_1028_);
v_a_1029_ = lean_ctor_get(v_x_679_, 4);
lean_inc(v_a_1029_);
v_j_1030_ = lean_ctor_get(v_x_679_, 5);
lean_inc_ref(v_j_1030_);
v_b_1031_ = lean_ctor_get(v_x_679_, 6);
lean_inc(v_b_1031_);
v_k_1032_ = lean_ctor_get(v_x_679_, 7);
lean_inc_ref(v_k_1032_);
lean_dec_ref_known(v_x_679_, 8);
v_lowerBound_1033_ = lean_ctor_get(v_s_677_, 0);
lean_inc(v_lowerBound_1033_);
v_upperBound_1034_ = lean_ctor_get(v_s_677_, 1);
lean_inc(v_upperBound_1034_);
lean_dec_ref(v_s_677_);
v___x_1035_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_678_);
lean_dec(v_x_678_);
v___x_1036_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_1037_ = lean_string_append(v___x_1035_, v___x_1036_);
if (!lean_is_scalar(v_lowerBound_1033_))
{
if (!lean_is_scalar(v_upperBound_1034_))
{
lean_object* v_val_1102_; lean_object* v_val_1103_; uint8_t v___x_1104_; 
v_val_1102_ = lean_ctor_get(v_lowerBound_1033_, 0);
lean_inc(v_val_1102_);
lean_dec_ref_known(v_lowerBound_1033_, 1);
v_val_1103_ = lean_ctor_get(v_upperBound_1034_, 0);
lean_inc(v_val_1103_);
lean_dec_ref_known(v_upperBound_1034_, 1);
v___x_1104_ = lean_int_dec_lt(v_val_1103_, v_val_1102_);
if (v___x_1104_ == 0)
{
uint8_t v___x_1105_; 
v___x_1105_ = lean_int_dec_eq(v_val_1102_, v_val_1103_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___y_1108_; lean_object* v_intZero_1123_; uint8_t v_isNeg_1124_; 
v___x_1106_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1123_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1124_ = lean_int_dec_lt(v_val_1102_, v_intZero_1123_);
if (v_isNeg_1124_ == 0)
{
lean_object* v_a_1125_; lean_object* v___x_1126_; 
v_a_1125_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v___x_1126_ = l_Nat_reprFast(v_a_1125_);
lean_dec(v_a_1125_);
v___y_1108_ = v___x_1126_;
goto v___jp_1107_;
}
else
{
lean_object* v_abs_1127_; lean_object* v_one_1128_; lean_object* v_a_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_abs_1127_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v_one_1128_ = lean_unsigned_to_nat(1u);
v_a_1129_ = lean_nat_sub(v_abs_1127_, v_one_1128_);
lean_dec(v_abs_1127_);
v___x_1130_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1131_ = lean_nat_add(v_a_1129_, v_one_1128_);
lean_dec(v_a_1129_);
v___x_1132_ = l_Nat_reprFast(v___x_1131_);
lean_dec(v___x_1131_);
v___x_1133_ = lean_string_append(v___x_1130_, v___x_1132_);
lean_dec_ref(v___x_1132_);
v___y_1108_ = v___x_1133_;
goto v___jp_1107_;
}
v___jp_1107_:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_intZero_1112_; uint8_t v_isNeg_1113_; 
v___x_1109_ = lean_string_append(v___x_1106_, v___y_1108_);
lean_dec_ref(v___y_1108_);
v___x_1110_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_1111_ = lean_string_append(v___x_1109_, v___x_1110_);
v_intZero_1112_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1113_ = lean_int_dec_lt(v_val_1103_, v_intZero_1112_);
if (v_isNeg_1113_ == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1115_; 
v_a_1114_ = lean_nat_abs(v_val_1103_);
lean_dec(v_val_1103_);
v___x_1115_ = l_Nat_reprFast(v_a_1114_);
lean_dec(v_a_1114_);
v___y_1060_ = v___x_1111_;
v___y_1061_ = v___x_1115_;
goto v___jp_1059_;
}
else
{
lean_object* v_abs_1116_; lean_object* v_one_1117_; lean_object* v_a_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v_abs_1116_ = lean_nat_abs(v_val_1103_);
lean_dec(v_val_1103_);
v_one_1117_ = lean_unsigned_to_nat(1u);
v_a_1118_ = lean_nat_sub(v_abs_1116_, v_one_1117_);
lean_dec(v_abs_1116_);
v___x_1119_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1120_ = lean_nat_add(v_a_1118_, v_one_1117_);
lean_dec(v_a_1118_);
v___x_1121_ = l_Nat_reprFast(v___x_1120_);
lean_dec(v___x_1120_);
v___x_1122_ = lean_string_append(v___x_1119_, v___x_1121_);
lean_dec_ref(v___x_1121_);
v___y_1060_ = v___x_1111_;
v___y_1061_ = v___x_1122_;
goto v___jp_1059_;
}
}
}
else
{
lean_object* v___x_1134_; lean_object* v___y_1136_; lean_object* v_intZero_1140_; uint8_t v_isNeg_1141_; 
lean_dec(v_val_1103_);
v___x_1134_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1140_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1141_ = lean_int_dec_lt(v_val_1102_, v_intZero_1140_);
if (v_isNeg_1141_ == 0)
{
lean_object* v_a_1142_; lean_object* v___x_1143_; 
v_a_1142_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v___x_1143_ = l_Nat_reprFast(v_a_1142_);
lean_dec(v_a_1142_);
v___y_1136_ = v___x_1143_;
goto v___jp_1135_;
}
else
{
lean_object* v_abs_1144_; lean_object* v_one_1145_; lean_object* v_a_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v_abs_1144_ = lean_nat_abs(v_val_1102_);
lean_dec(v_val_1102_);
v_one_1145_ = lean_unsigned_to_nat(1u);
v_a_1146_ = lean_nat_sub(v_abs_1144_, v_one_1145_);
lean_dec(v_abs_1144_);
v___x_1147_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1148_ = lean_nat_add(v_a_1146_, v_one_1145_);
lean_dec(v_a_1146_);
v___x_1149_ = l_Nat_reprFast(v___x_1148_);
lean_dec(v___x_1148_);
v___x_1150_ = lean_string_append(v___x_1147_, v___x_1149_);
lean_dec_ref(v___x_1149_);
v___y_1136_ = v___x_1150_;
goto v___jp_1135_;
}
v___jp_1135_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1137_ = lean_string_append(v___x_1134_, v___y_1136_);
lean_dec_ref(v___y_1136_);
v___x_1138_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1139_ = lean_string_append(v___x_1137_, v___x_1138_);
v___y_1039_ = v___x_1139_;
goto v___jp_1038_;
}
}
}
else
{
lean_object* v___x_1151_; 
lean_dec(v_val_1103_);
lean_dec(v_val_1102_);
v___x_1151_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_1039_ = v___x_1151_;
goto v___jp_1038_;
}
}
else
{
lean_object* v_val_1084_; lean_object* v___x_1085_; lean_object* v___y_1087_; lean_object* v_intZero_1091_; uint8_t v_isNeg_1092_; 
v_val_1084_ = lean_ctor_get(v_lowerBound_1033_, 0);
lean_inc(v_val_1084_);
lean_dec_ref_known(v_lowerBound_1033_, 1);
v___x_1085_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1091_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1092_ = lean_int_dec_lt(v_val_1084_, v_intZero_1091_);
if (v_isNeg_1092_ == 0)
{
lean_object* v_a_1093_; lean_object* v___x_1094_; 
v_a_1093_ = lean_nat_abs(v_val_1084_);
lean_dec(v_val_1084_);
v___x_1094_ = l_Nat_reprFast(v_a_1093_);
lean_dec(v_a_1093_);
v___y_1087_ = v___x_1094_;
goto v___jp_1086_;
}
else
{
lean_object* v_abs_1095_; lean_object* v_one_1096_; lean_object* v_a_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v_abs_1095_ = lean_nat_abs(v_val_1084_);
lean_dec(v_val_1084_);
v_one_1096_ = lean_unsigned_to_nat(1u);
v_a_1097_ = lean_nat_sub(v_abs_1095_, v_one_1096_);
lean_dec(v_abs_1095_);
v___x_1098_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1099_ = lean_nat_add(v_a_1097_, v_one_1096_);
lean_dec(v_a_1097_);
v___x_1100_ = l_Nat_reprFast(v___x_1099_);
lean_dec(v___x_1099_);
v___x_1101_ = lean_string_append(v___x_1098_, v___x_1100_);
lean_dec_ref(v___x_1100_);
v___y_1087_ = v___x_1101_;
goto v___jp_1086_;
}
v___jp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = lean_string_append(v___x_1085_, v___y_1087_);
lean_dec_ref(v___y_1087_);
v___x_1089_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_1090_ = lean_string_append(v___x_1088_, v___x_1089_);
v___y_1039_ = v___x_1090_;
goto v___jp_1038_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_1034_))
{
lean_object* v_val_1066_; lean_object* v___x_1067_; lean_object* v___y_1069_; lean_object* v_intZero_1073_; uint8_t v_isNeg_1074_; 
v_val_1066_ = lean_ctor_get(v_upperBound_1034_, 0);
lean_inc(v_val_1066_);
lean_dec_ref_known(v_upperBound_1034_, 1);
v___x_1067_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_1073_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1074_ = lean_int_dec_lt(v_val_1066_, v_intZero_1073_);
if (v_isNeg_1074_ == 0)
{
lean_object* v_a_1075_; lean_object* v___x_1076_; 
v_a_1075_ = lean_nat_abs(v_val_1066_);
lean_dec(v_val_1066_);
v___x_1076_ = l_Nat_reprFast(v_a_1075_);
lean_dec(v_a_1075_);
v___y_1069_ = v___x_1076_;
goto v___jp_1068_;
}
else
{
lean_object* v_abs_1077_; lean_object* v_one_1078_; lean_object* v_a_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v_abs_1077_ = lean_nat_abs(v_val_1066_);
lean_dec(v_val_1066_);
v_one_1078_ = lean_unsigned_to_nat(1u);
v_a_1079_ = lean_nat_sub(v_abs_1077_, v_one_1078_);
lean_dec(v_abs_1077_);
v___x_1080_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1081_ = lean_nat_add(v_a_1079_, v_one_1078_);
lean_dec(v_a_1079_);
v___x_1082_ = l_Nat_reprFast(v___x_1081_);
lean_dec(v___x_1081_);
v___x_1083_ = lean_string_append(v___x_1080_, v___x_1082_);
lean_dec_ref(v___x_1082_);
v___y_1069_ = v___x_1083_;
goto v___jp_1068_;
}
v___jp_1068_:
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1070_ = lean_string_append(v___x_1067_, v___y_1069_);
lean_dec_ref(v___y_1069_);
v___x_1071_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1072_ = lean_string_append(v___x_1070_, v___x_1071_);
v___y_1039_ = v___x_1072_;
goto v___jp_1038_;
}
}
else
{
lean_object* v___x_1065_; 
v___x_1065_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_1039_ = v___x_1065_;
goto v___jp_1038_;
}
}
v___jp_1038_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; 
v___x_1040_ = lean_string_append(v___x_1037_, v___y_1039_);
lean_dec_ref(v___y_1039_);
v___x_1041_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__11));
v___x_1042_ = lean_string_append(v___x_1040_, v___x_1041_);
v___x_1043_ = l_Int_repr(v_a_1029_);
lean_dec(v_a_1029_);
v___x_1044_ = lean_string_append(v___x_1042_, v___x_1043_);
lean_dec_ref(v___x_1043_);
v___x_1045_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__12));
v___x_1046_ = lean_string_append(v___x_1044_, v___x_1045_);
v___x_1047_ = l_Int_repr(v_b_1031_);
lean_dec(v_b_1031_);
v___x_1048_ = lean_string_append(v___x_1046_, v___x_1047_);
lean_dec_ref(v___x_1047_);
v___x_1049_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__13));
v___x_1050_ = lean_string_append(v___x_1048_, v___x_1049_);
v___x_1051_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_s_1025_, v_x_1027_, v_j_1030_);
v___x_1052_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1051_);
v___x_1053_ = lean_string_append(v___x_1050_, v___x_1052_);
lean_dec_ref(v___x_1052_);
v___x_1054_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_1055_ = lean_string_append(v___x_1053_, v___x_1054_);
v___x_1056_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_t_1026_, v_y_1028_, v_k_1032_);
v___x_1057_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1056_);
v___x_1058_ = lean_string_append(v___x_1055_, v___x_1057_);
lean_dec_ref(v___x_1057_);
return v___x_1058_;
}
v___jp_1059_:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; 
v___x_1062_ = lean_string_append(v___y_1060_, v___y_1061_);
lean_dec_ref(v___y_1061_);
v___x_1063_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1064_ = lean_string_append(v___x_1062_, v___x_1063_);
v___y_1039_ = v___x_1064_;
goto v___jp_1038_;
}
}
case 4:
{
lean_object* v_m_1152_; lean_object* v_r_1153_; lean_object* v_i_1154_; lean_object* v_x_1155_; lean_object* v_j_1156_; lean_object* v_lowerBound_1157_; lean_object* v_upperBound_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___y_1163_; lean_object* v___y_1180_; lean_object* v___y_1181_; 
v_m_1152_ = lean_ctor_get(v_x_679_, 0);
lean_inc(v_m_1152_);
v_r_1153_ = lean_ctor_get(v_x_679_, 1);
lean_inc(v_r_1153_);
v_i_1154_ = lean_ctor_get(v_x_679_, 2);
lean_inc(v_i_1154_);
v_x_1155_ = lean_ctor_get(v_x_679_, 3);
lean_inc(v_x_1155_);
v_j_1156_ = lean_ctor_get(v_x_679_, 4);
lean_inc_ref(v_j_1156_);
lean_dec_ref_known(v_x_679_, 5);
v_lowerBound_1157_ = lean_ctor_get(v_s_677_, 0);
lean_inc(v_lowerBound_1157_);
v_upperBound_1158_ = lean_ctor_get(v_s_677_, 1);
lean_inc(v_upperBound_1158_);
lean_dec_ref(v_s_677_);
v___x_1159_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_x_678_);
lean_dec(v_x_678_);
v___x_1160_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_1161_ = lean_string_append(v___x_1159_, v___x_1160_);
if (!lean_is_scalar(v_lowerBound_1157_))
{
if (!lean_is_scalar(v_upperBound_1158_))
{
lean_object* v_val_1222_; lean_object* v_val_1223_; uint8_t v___x_1224_; 
v_val_1222_ = lean_ctor_get(v_lowerBound_1157_, 0);
lean_inc(v_val_1222_);
lean_dec_ref_known(v_lowerBound_1157_, 1);
v_val_1223_ = lean_ctor_get(v_upperBound_1158_, 0);
lean_inc(v_val_1223_);
lean_dec_ref_known(v_upperBound_1158_, 1);
v___x_1224_ = lean_int_dec_lt(v_val_1223_, v_val_1222_);
if (v___x_1224_ == 0)
{
uint8_t v___x_1225_; 
v___x_1225_ = lean_int_dec_eq(v_val_1222_, v_val_1223_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v___y_1228_; lean_object* v_intZero_1243_; uint8_t v_isNeg_1244_; 
v___x_1226_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1243_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1244_ = lean_int_dec_lt(v_val_1222_, v_intZero_1243_);
if (v_isNeg_1244_ == 0)
{
lean_object* v_a_1245_; lean_object* v___x_1246_; 
v_a_1245_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v___x_1246_ = l_Nat_reprFast(v_a_1245_);
lean_dec(v_a_1245_);
v___y_1228_ = v___x_1246_;
goto v___jp_1227_;
}
else
{
lean_object* v_abs_1247_; lean_object* v_one_1248_; lean_object* v_a_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v_abs_1247_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v_one_1248_ = lean_unsigned_to_nat(1u);
v_a_1249_ = lean_nat_sub(v_abs_1247_, v_one_1248_);
lean_dec(v_abs_1247_);
v___x_1250_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1251_ = lean_nat_add(v_a_1249_, v_one_1248_);
lean_dec(v_a_1249_);
v___x_1252_ = l_Nat_reprFast(v___x_1251_);
lean_dec(v___x_1251_);
v___x_1253_ = lean_string_append(v___x_1250_, v___x_1252_);
lean_dec_ref(v___x_1252_);
v___y_1228_ = v___x_1253_;
goto v___jp_1227_;
}
v___jp_1227_:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v_intZero_1232_; uint8_t v_isNeg_1233_; 
v___x_1229_ = lean_string_append(v___x_1226_, v___y_1228_);
lean_dec_ref(v___y_1228_);
v___x_1230_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_1231_ = lean_string_append(v___x_1229_, v___x_1230_);
v_intZero_1232_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1233_ = lean_int_dec_lt(v_val_1223_, v_intZero_1232_);
if (v_isNeg_1233_ == 0)
{
lean_object* v_a_1234_; lean_object* v___x_1235_; 
v_a_1234_ = lean_nat_abs(v_val_1223_);
lean_dec(v_val_1223_);
v___x_1235_ = l_Nat_reprFast(v_a_1234_);
lean_dec(v_a_1234_);
v___y_1180_ = v___x_1231_;
v___y_1181_ = v___x_1235_;
goto v___jp_1179_;
}
else
{
lean_object* v_abs_1236_; lean_object* v_one_1237_; lean_object* v_a_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v_abs_1236_ = lean_nat_abs(v_val_1223_);
lean_dec(v_val_1223_);
v_one_1237_ = lean_unsigned_to_nat(1u);
v_a_1238_ = lean_nat_sub(v_abs_1236_, v_one_1237_);
lean_dec(v_abs_1236_);
v___x_1239_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1240_ = lean_nat_add(v_a_1238_, v_one_1237_);
lean_dec(v_a_1238_);
v___x_1241_ = l_Nat_reprFast(v___x_1240_);
lean_dec(v___x_1240_);
v___x_1242_ = lean_string_append(v___x_1239_, v___x_1241_);
lean_dec_ref(v___x_1241_);
v___y_1180_ = v___x_1231_;
v___y_1181_ = v___x_1242_;
goto v___jp_1179_;
}
}
}
else
{
lean_object* v___x_1254_; lean_object* v___y_1256_; lean_object* v_intZero_1260_; uint8_t v_isNeg_1261_; 
lean_dec(v_val_1223_);
v___x_1254_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_1260_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1261_ = lean_int_dec_lt(v_val_1222_, v_intZero_1260_);
if (v_isNeg_1261_ == 0)
{
lean_object* v_a_1262_; lean_object* v___x_1263_; 
v_a_1262_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v___x_1263_ = l_Nat_reprFast(v_a_1262_);
lean_dec(v_a_1262_);
v___y_1256_ = v___x_1263_;
goto v___jp_1255_;
}
else
{
lean_object* v_abs_1264_; lean_object* v_one_1265_; lean_object* v_a_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v_abs_1264_ = lean_nat_abs(v_val_1222_);
lean_dec(v_val_1222_);
v_one_1265_ = lean_unsigned_to_nat(1u);
v_a_1266_ = lean_nat_sub(v_abs_1264_, v_one_1265_);
lean_dec(v_abs_1264_);
v___x_1267_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1268_ = lean_nat_add(v_a_1266_, v_one_1265_);
lean_dec(v_a_1266_);
v___x_1269_ = l_Nat_reprFast(v___x_1268_);
lean_dec(v___x_1268_);
v___x_1270_ = lean_string_append(v___x_1267_, v___x_1269_);
lean_dec_ref(v___x_1269_);
v___y_1256_ = v___x_1270_;
goto v___jp_1255_;
}
v___jp_1255_:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; 
v___x_1257_ = lean_string_append(v___x_1254_, v___y_1256_);
lean_dec_ref(v___y_1256_);
v___x_1258_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_1259_ = lean_string_append(v___x_1257_, v___x_1258_);
v___y_1163_ = v___x_1259_;
goto v___jp_1162_;
}
}
}
else
{
lean_object* v___x_1271_; 
lean_dec(v_val_1223_);
lean_dec(v_val_1222_);
v___x_1271_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___y_1163_ = v___x_1271_;
goto v___jp_1162_;
}
}
else
{
lean_object* v_val_1204_; lean_object* v___x_1205_; lean_object* v___y_1207_; lean_object* v_intZero_1211_; uint8_t v_isNeg_1212_; 
v_val_1204_ = lean_ctor_get(v_lowerBound_1157_, 0);
lean_inc(v_val_1204_);
lean_dec_ref_known(v_lowerBound_1157_, 1);
v___x_1205_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_1211_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1212_ = lean_int_dec_lt(v_val_1204_, v_intZero_1211_);
if (v_isNeg_1212_ == 0)
{
lean_object* v_a_1213_; lean_object* v___x_1214_; 
v_a_1213_ = lean_nat_abs(v_val_1204_);
lean_dec(v_val_1204_);
v___x_1214_ = l_Nat_reprFast(v_a_1213_);
lean_dec(v_a_1213_);
v___y_1207_ = v___x_1214_;
goto v___jp_1206_;
}
else
{
lean_object* v_abs_1215_; lean_object* v_one_1216_; lean_object* v_a_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; 
v_abs_1215_ = lean_nat_abs(v_val_1204_);
lean_dec(v_val_1204_);
v_one_1216_ = lean_unsigned_to_nat(1u);
v_a_1217_ = lean_nat_sub(v_abs_1215_, v_one_1216_);
lean_dec(v_abs_1215_);
v___x_1218_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1219_ = lean_nat_add(v_a_1217_, v_one_1216_);
lean_dec(v_a_1217_);
v___x_1220_ = l_Nat_reprFast(v___x_1219_);
lean_dec(v___x_1219_);
v___x_1221_ = lean_string_append(v___x_1218_, v___x_1220_);
lean_dec_ref(v___x_1220_);
v___y_1207_ = v___x_1221_;
goto v___jp_1206_;
}
v___jp_1206_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1208_ = lean_string_append(v___x_1205_, v___y_1207_);
lean_dec_ref(v___y_1207_);
v___x_1209_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_1210_ = lean_string_append(v___x_1208_, v___x_1209_);
v___y_1163_ = v___x_1210_;
goto v___jp_1162_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_1158_))
{
lean_object* v_val_1186_; lean_object* v___x_1187_; lean_object* v___y_1189_; lean_object* v_intZero_1193_; uint8_t v_isNeg_1194_; 
v_val_1186_ = lean_ctor_get(v_upperBound_1158_, 0);
lean_inc(v_val_1186_);
lean_dec_ref_known(v_upperBound_1158_, 1);
v___x_1187_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_1193_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_1194_ = lean_int_dec_lt(v_val_1186_, v_intZero_1193_);
if (v_isNeg_1194_ == 0)
{
lean_object* v_a_1195_; lean_object* v___x_1196_; 
v_a_1195_ = lean_nat_abs(v_val_1186_);
lean_dec(v_val_1186_);
v___x_1196_ = l_Nat_reprFast(v_a_1195_);
lean_dec(v_a_1195_);
v___y_1189_ = v___x_1196_;
goto v___jp_1188_;
}
else
{
lean_object* v_abs_1197_; lean_object* v_one_1198_; lean_object* v_a_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; 
v_abs_1197_ = lean_nat_abs(v_val_1186_);
lean_dec(v_val_1186_);
v_one_1198_ = lean_unsigned_to_nat(1u);
v_a_1199_ = lean_nat_sub(v_abs_1197_, v_one_1198_);
lean_dec(v_abs_1197_);
v___x_1200_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_1201_ = lean_nat_add(v_a_1199_, v_one_1198_);
lean_dec(v_a_1199_);
v___x_1202_ = l_Nat_reprFast(v___x_1201_);
lean_dec(v___x_1201_);
v___x_1203_ = lean_string_append(v___x_1200_, v___x_1202_);
lean_dec_ref(v___x_1202_);
v___y_1189_ = v___x_1203_;
goto v___jp_1188_;
}
v___jp_1188_:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; 
v___x_1190_ = lean_string_append(v___x_1187_, v___y_1189_);
lean_dec_ref(v___y_1189_);
v___x_1191_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1192_ = lean_string_append(v___x_1190_, v___x_1191_);
v___y_1163_ = v___x_1192_;
goto v___jp_1162_;
}
}
else
{
lean_object* v___x_1185_; 
v___x_1185_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___y_1163_ = v___x_1185_;
goto v___jp_1162_;
}
}
v___jp_1162_:
{
lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; 
v___x_1164_ = lean_string_append(v___x_1161_, v___y_1163_);
lean_dec_ref(v___y_1163_);
v___x_1165_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__14));
v___x_1166_ = lean_string_append(v___x_1164_, v___x_1165_);
v___x_1167_ = l_Nat_reprFast(v_m_1152_);
lean_dec(v_m_1152_);
v___x_1168_ = lean_string_append(v___x_1166_, v___x_1167_);
lean_dec_ref(v___x_1167_);
v___x_1169_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__15));
v___x_1170_ = lean_string_append(v___x_1168_, v___x_1169_);
v___x_1171_ = l_Nat_reprFast(v_i_1154_);
lean_dec(v_i_1154_);
v___x_1172_ = lean_string_append(v___x_1170_, v___x_1171_);
lean_dec_ref(v___x_1171_);
v___x_1173_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__16));
v___x_1174_ = lean_string_append(v___x_1172_, v___x_1173_);
v___x_1175_ = l_Lean_Omega_Constraint_exact(v_r_1153_);
v___x_1176_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v___x_1175_, v_x_1155_, v_j_1156_);
v___x_1177_ = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet(v___x_1176_);
v___x_1178_ = lean_string_append(v___x_1174_, v___x_1177_);
lean_dec_ref(v___x_1177_);
return v___x_1178_;
}
v___jp_1179_:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; 
v___x_1182_ = lean_string_append(v___y_1180_, v___y_1181_);
lean_dec_ref(v___y_1181_);
v___x_1183_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_1184_ = lean_string_append(v___x_1182_, v___x_1183_);
v___y_1163_ = v___x_1184_;
goto v___jp_1162_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_instToString(lean_object* v_s_1272_, lean_object* v_x_1273_){
_start:
{
lean_object* v___x_1274_; 
v___x_1274_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Justification_toString), 3, 2);
lean_closure_set(v___x_1274_, 0, v_s_1272_);
lean_closure_set(v___x_1274_, 1, v_x_1273_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(lean_object* v_nilFn_1275_, lean_object* v_consFn_1276_, lean_object* v_x_1277_){
_start:
{
if (!lean_is_scalar(v_x_1277_))
{
lean_object* v_head_1278_; lean_object* v_tail_1279_; lean_object* v___y_1281_; lean_object* v___x_1284_; uint8_t v___x_1285_; 
v_head_1278_ = lean_ctor_get(v_x_1277_, 0);
v_tail_1279_ = lean_ctor_get(v_x_1277_, 1);
v___x_1284_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1285_ = lean_int_dec_le(v___x_1284_, v_head_1278_);
if (v___x_1285_ == 0)
{
lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; 
v___x_1286_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1287_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1288_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1289_ = lean_int_neg(v_head_1278_);
v___x_1290_ = l_Int_toNat(v___x_1289_);
lean_dec(v___x_1289_);
v___x_1291_ = l_Lean_instToExprInt_mkNat(v___x_1290_);
v___x_1292_ = l_Lean_mkApp3(v___x_1286_, v___x_1287_, v___x_1288_, v___x_1291_);
v___y_1281_ = v___x_1292_;
goto v___jp_1280_;
}
else
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = l_Int_toNat(v_head_1278_);
v___x_1294_ = l_Lean_instToExprInt_mkNat(v___x_1293_);
v___y_1281_ = v___x_1294_;
goto v___jp_1280_;
}
v___jp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1283_; 
lean_inc_ref(v_consFn_1276_);
v___x_1282_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nilFn_1275_, v_consFn_1276_, v_tail_1279_);
v___x_1283_ = l_Lean_mkAppB(v_consFn_1276_, v___y_1281_, v___x_1282_);
return v___x_1283_;
}
}
else
{
lean_dec_ref(v_consFn_1276_);
lean_inc_ref(v_nilFn_1275_);
return v_nilFn_1275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0___boxed(lean_object* v_nilFn_1295_, lean_object* v_consFn_1296_, lean_object* v_x_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nilFn_1295_, v_consFn_1296_, v_x_1297_);
lean_dec(v_x_1297_);
lean_dec_ref(v_nilFn_1295_);
return v_res_1298_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v___x_1304_ = lean_box(0);
v___x_1305_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__1));
v___x_1306_ = l_Lean_Expr_const___override(v___x_1305_, v___x_1304_);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof(lean_object* v_s_1307_, lean_object* v_x_1308_, lean_object* v_v_1309_, lean_object* v_prf_1310_){
_start:
{
lean_object* v___x_1311_; lean_object* v___y_1313_; lean_object* v_lowerBound_1318_; lean_object* v_upperBound_1319_; lean_object* v___x_1320_; lean_object* v_type_1321_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1329_; 
v___x_1311_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_tidyProof___closed__2);
v_lowerBound_1318_ = lean_ctor_get(v_s_1307_, 0);
v_upperBound_1319_ = lean_ctor_get(v_s_1307_, 1);
v___x_1320_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1321_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1318_))
{
lean_object* v_val_1346_; lean_object* v___x_1347_; lean_object* v___y_1349_; lean_object* v___x_1351_; uint8_t v___x_1352_; 
v_val_1346_ = lean_ctor_get(v_lowerBound_1318_, 0);
v___x_1347_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1351_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1352_ = lean_int_dec_le(v___x_1351_, v_val_1346_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1353_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1354_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1355_ = lean_int_neg(v_val_1346_);
v___x_1356_ = l_Int_toNat(v___x_1355_);
lean_dec(v___x_1355_);
v___x_1357_ = l_Lean_instToExprInt_mkNat(v___x_1356_);
v___x_1358_ = l_Lean_mkApp3(v___x_1353_, v_type_1321_, v___x_1354_, v___x_1357_);
v___y_1349_ = v___x_1358_;
goto v___jp_1348_;
}
else
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = l_Int_toNat(v_val_1346_);
v___x_1360_ = l_Lean_instToExprInt_mkNat(v___x_1359_);
v___y_1349_ = v___x_1360_;
goto v___jp_1348_;
}
v___jp_1348_:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Lean_mkAppB(v___x_1347_, v_type_1321_, v___y_1349_);
v___y_1329_ = v___x_1350_;
goto v___jp_1328_;
}
}
else
{
lean_object* v___x_1345_; 
v___x_1345_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1329_ = v___x_1345_;
goto v___jp_1328_;
}
v___jp_1312_:
{
lean_object* v_nil_1314_; lean_object* v_cons_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v_nil_1314_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1315_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1316_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1314_, v_cons_1315_, v_x_1308_);
v___x_1317_ = l_Lean_mkApp4(v___x_1311_, v___y_1313_, v___x_1316_, v_v_1309_, v_prf_1310_);
return v___x_1317_;
}
v___jp_1322_:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
lean_inc_ref(v___y_1323_);
v___x_1326_ = l_Lean_mkAppB(v___y_1323_, v_type_1321_, v___y_1325_);
v___x_1327_ = l_Lean_Expr_app___override(v___y_1324_, v___x_1326_);
v___y_1313_ = v___x_1327_;
goto v___jp_1312_;
}
v___jp_1328_:
{
lean_object* v___x_1330_; 
v___x_1330_ = l_Lean_Expr_app___override(v___x_1320_, v___y_1329_);
if (!lean_is_scalar(v_upperBound_1319_))
{
lean_object* v_val_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; uint8_t v___x_1336_; 
v_val_1333_ = lean_ctor_get(v_upperBound_1319_, 0);
v___x_1334_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1335_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1336_ = lean_int_dec_le(v___x_1335_, v_val_1333_);
if (v___x_1336_ == 0)
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1337_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1338_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1339_ = lean_int_neg(v_val_1333_);
v___x_1340_ = l_Int_toNat(v___x_1339_);
lean_dec(v___x_1339_);
v___x_1341_ = l_Lean_instToExprInt_mkNat(v___x_1340_);
v___x_1342_ = l_Lean_mkApp3(v___x_1337_, v_type_1321_, v___x_1338_, v___x_1341_);
v___y_1323_ = v___x_1334_;
v___y_1324_ = v___x_1330_;
v___y_1325_ = v___x_1342_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1343_ = l_Int_toNat(v_val_1333_);
v___x_1344_ = l_Lean_instToExprInt_mkNat(v___x_1343_);
v___y_1323_ = v___x_1334_;
v___y_1324_ = v___x_1330_;
v___y_1325_ = v___x_1344_;
goto v___jp_1322_;
}
}
else
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1332_ = l_Lean_Expr_app___override(v___x_1330_, v___x_1331_);
v___y_1313_ = v___x_1332_;
goto v___jp_1312_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_tidyProof___boxed(lean_object* v_s_1361_, lean_object* v_x_1362_, lean_object* v_v_1363_, lean_object* v_prf_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Lean_Elab_Tactic_Omega_Justification_tidyProof(v_s_1361_, v_x_1362_, v_v_1363_, v_prf_1364_);
lean_dec(v_x_1362_);
lean_dec_ref(v_s_1361_);
return v_res_1365_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2(void){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1372_ = lean_box(0);
v___x_1373_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__1));
v___x_1374_ = l_Lean_Expr_const___override(v___x_1373_, v___x_1372_);
return v___x_1374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof(lean_object* v_s_1375_, lean_object* v_t_1376_, lean_object* v_x_1377_, lean_object* v_v_1378_, lean_object* v_ps_1379_, lean_object* v_pt_1380_){
_start:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; lean_object* v___y_1395_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1432_; lean_object* v_lowerBound_1450_; lean_object* v_upperBound_1451_; lean_object* v___x_1452_; lean_object* v_type_1453_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1461_; 
v___x_1381_ = lean_box(0);
v___x_1382_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_combineProof___closed__2);
v_lowerBound_1450_ = lean_ctor_get(v_s_1375_, 0);
v_upperBound_1451_ = lean_ctor_get(v_s_1375_, 1);
v___x_1452_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1453_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1450_))
{
lean_object* v_val_1478_; lean_object* v___x_1479_; lean_object* v___y_1481_; lean_object* v___x_1483_; uint8_t v___x_1484_; 
v_val_1478_ = lean_ctor_get(v_lowerBound_1450_, 0);
v___x_1479_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1483_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1484_ = lean_int_dec_le(v___x_1483_, v_val_1478_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1485_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1486_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1487_ = lean_int_neg(v_val_1478_);
v___x_1488_ = l_Int_toNat(v___x_1487_);
lean_dec(v___x_1487_);
v___x_1489_ = l_Lean_instToExprInt_mkNat(v___x_1488_);
v___x_1490_ = l_Lean_mkApp3(v___x_1485_, v_type_1453_, v___x_1486_, v___x_1489_);
v___y_1481_ = v___x_1490_;
goto v___jp_1480_;
}
else
{
lean_object* v___x_1491_; lean_object* v___x_1492_; 
v___x_1491_ = l_Int_toNat(v_val_1478_);
v___x_1492_ = l_Lean_instToExprInt_mkNat(v___x_1491_);
v___y_1481_ = v___x_1492_;
goto v___jp_1480_;
}
v___jp_1480_:
{
lean_object* v___x_1482_; 
v___x_1482_ = l_Lean_mkAppB(v___x_1479_, v_type_1453_, v___y_1481_);
v___y_1461_ = v___x_1482_;
goto v___jp_1460_;
}
}
else
{
lean_object* v___x_1477_; 
v___x_1477_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1461_ = v___x_1477_;
goto v___jp_1460_;
}
v___jp_1383_:
{
lean_object* v_nil_1386_; lean_object* v_cons_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; 
v_nil_1386_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1387_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1388_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1386_, v_cons_1387_, v_x_1377_);
v___x_1389_ = l_Lean_mkApp6(v___x_1382_, v___y_1384_, v___y_1385_, v___x_1388_, v_v_1378_, v_ps_1379_, v_pt_1380_);
return v___x_1389_;
}
v___jp_1390_:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
lean_inc_ref(v___y_1393_);
v___x_1396_ = l_Lean_mkAppB(v___y_1393_, v___y_1394_, v___y_1395_);
v___x_1397_ = l_Lean_Expr_app___override(v___y_1392_, v___x_1396_);
v___y_1384_ = v___y_1391_;
v___y_1385_ = v___x_1397_;
goto v___jp_1383_;
}
v___jp_1398_:
{
lean_object* v_upperBound_1404_; lean_object* v___x_1405_; 
v_upperBound_1404_ = lean_ctor_get(v_t_1376_, 1);
lean_inc_ref(v___y_1399_);
v___x_1405_ = l_Lean_Expr_app___override(v___y_1399_, v___y_1403_);
if (!lean_is_scalar(v_upperBound_1404_))
{
lean_object* v_val_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; uint8_t v___x_1412_; 
v_val_1409_ = lean_ctor_get(v_upperBound_1404_, 0);
v___x_1410_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1411_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1412_ = lean_int_dec_le(v___x_1411_, v_val_1409_);
if (v___x_1412_ == 0)
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; 
v___x_1413_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1414_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24));
lean_inc_ref(v___y_1400_);
v___x_1415_ = l_Lean_Name_mkStr2(v___y_1400_, v___x_1414_);
v___x_1416_ = l_Lean_Expr_const___override(v___x_1415_, v___x_1381_);
v___x_1417_ = lean_int_neg(v_val_1409_);
v___x_1418_ = l_Int_toNat(v___x_1417_);
lean_dec(v___x_1417_);
v___x_1419_ = l_Lean_instToExprInt_mkNat(v___x_1418_);
lean_inc_ref(v___y_1402_);
v___x_1420_ = l_Lean_mkApp3(v___x_1413_, v___y_1402_, v___x_1416_, v___x_1419_);
v___y_1391_ = v___y_1401_;
v___y_1392_ = v___x_1405_;
v___y_1393_ = v___x_1410_;
v___y_1394_ = v___y_1402_;
v___y_1395_ = v___x_1420_;
goto v___jp_1390_;
}
else
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = l_Int_toNat(v_val_1409_);
v___x_1422_ = l_Lean_instToExprInt_mkNat(v___x_1421_);
v___y_1391_ = v___y_1401_;
v___y_1392_ = v___x_1405_;
v___y_1393_ = v___x_1410_;
v___y_1394_ = v___y_1402_;
v___y_1395_ = v___x_1422_;
goto v___jp_1390_;
}
}
else
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1406_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_1407_ = l_Lean_Expr_app___override(v___x_1406_, v___y_1402_);
v___x_1408_ = l_Lean_Expr_app___override(v___x_1405_, v___x_1407_);
v___y_1384_ = v___y_1401_;
v___y_1385_ = v___x_1408_;
goto v___jp_1383_;
}
}
v___jp_1423_:
{
lean_object* v___x_1430_; 
lean_inc_ref(v___y_1428_);
lean_inc_ref(v___y_1425_);
v___x_1430_ = l_Lean_mkAppB(v___y_1425_, v___y_1428_, v___y_1429_);
v___y_1399_ = v___y_1424_;
v___y_1400_ = v___y_1427_;
v___y_1401_ = v___y_1426_;
v___y_1402_ = v___y_1428_;
v___y_1403_ = v___x_1430_;
goto v___jp_1398_;
}
v___jp_1431_:
{
lean_object* v_lowerBound_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v_type_1436_; 
v_lowerBound_1433_ = lean_ctor_get(v_t_1376_, 0);
v___x_1434_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v___x_1435_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4));
v_type_1436_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1433_))
{
lean_object* v_val_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; uint8_t v___x_1441_; 
v_val_1438_ = lean_ctor_get(v_lowerBound_1433_, 0);
v___x_1439_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1440_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1441_ = lean_int_dec_le(v___x_1440_, v_val_1438_);
if (v___x_1441_ == 0)
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1442_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1443_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1444_ = lean_int_neg(v_val_1438_);
v___x_1445_ = l_Int_toNat(v___x_1444_);
lean_dec(v___x_1444_);
v___x_1446_ = l_Lean_instToExprInt_mkNat(v___x_1445_);
v___x_1447_ = l_Lean_mkApp3(v___x_1442_, v_type_1436_, v___x_1443_, v___x_1446_);
v___y_1424_ = v___x_1434_;
v___y_1425_ = v___x_1439_;
v___y_1426_ = v___y_1432_;
v___y_1427_ = v___x_1435_;
v___y_1428_ = v_type_1436_;
v___y_1429_ = v___x_1447_;
goto v___jp_1423_;
}
else
{
lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1448_ = l_Int_toNat(v_val_1438_);
v___x_1449_ = l_Lean_instToExprInt_mkNat(v___x_1448_);
v___y_1424_ = v___x_1434_;
v___y_1425_ = v___x_1439_;
v___y_1426_ = v___y_1432_;
v___y_1427_ = v___x_1435_;
v___y_1428_ = v_type_1436_;
v___y_1429_ = v___x_1449_;
goto v___jp_1423_;
}
}
else
{
lean_object* v___x_1437_; 
v___x_1437_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1399_ = v___x_1434_;
v___y_1400_ = v___x_1435_;
v___y_1401_ = v___y_1432_;
v___y_1402_ = v_type_1436_;
v___y_1403_ = v___x_1437_;
goto v___jp_1398_;
}
}
v___jp_1454_:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_inc_ref(v___y_1456_);
v___x_1458_ = l_Lean_mkAppB(v___y_1456_, v_type_1453_, v___y_1457_);
v___x_1459_ = l_Lean_Expr_app___override(v___y_1455_, v___x_1458_);
v___y_1432_ = v___x_1459_;
goto v___jp_1431_;
}
v___jp_1460_:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_Expr_app___override(v___x_1452_, v___y_1461_);
if (!lean_is_scalar(v_upperBound_1451_))
{
lean_object* v_val_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; 
v_val_1465_ = lean_ctor_get(v_upperBound_1451_, 0);
v___x_1466_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1467_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1468_ = lean_int_dec_le(v___x_1467_, v_val_1465_);
if (v___x_1468_ == 0)
{
lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1469_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1470_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1471_ = lean_int_neg(v_val_1465_);
v___x_1472_ = l_Int_toNat(v___x_1471_);
lean_dec(v___x_1471_);
v___x_1473_ = l_Lean_instToExprInt_mkNat(v___x_1472_);
v___x_1474_ = l_Lean_mkApp3(v___x_1469_, v_type_1453_, v___x_1470_, v___x_1473_);
v___y_1455_ = v___x_1462_;
v___y_1456_ = v___x_1466_;
v___y_1457_ = v___x_1474_;
goto v___jp_1454_;
}
else
{
lean_object* v___x_1475_; lean_object* v___x_1476_; 
v___x_1475_ = l_Int_toNat(v_val_1465_);
v___x_1476_ = l_Lean_instToExprInt_mkNat(v___x_1475_);
v___y_1455_ = v___x_1462_;
v___y_1456_ = v___x_1466_;
v___y_1457_ = v___x_1476_;
goto v___jp_1454_;
}
}
else
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1464_ = l_Lean_Expr_app___override(v___x_1462_, v___x_1463_);
v___y_1432_ = v___x_1464_;
goto v___jp_1431_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_combineProof___boxed(lean_object* v_s_1493_, lean_object* v_t_1494_, lean_object* v_x_1495_, lean_object* v_v_1496_, lean_object* v_ps_1497_, lean_object* v_pt_1498_){
_start:
{
lean_object* v_res_1499_; 
v_res_1499_ = l_Lean_Elab_Tactic_Omega_Justification_combineProof(v_s_1493_, v_t_1494_, v_x_1495_, v_v_1496_, v_ps_1497_, v_pt_1498_);
lean_dec(v_x_1495_);
lean_dec_ref(v_t_1494_);
lean_dec_ref(v_s_1493_);
return v_res_1499_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2(void){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1505_ = lean_box(0);
v___x_1506_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__1));
v___x_1507_ = l_Lean_Expr_const___override(v___x_1506_, v___x_1505_);
return v___x_1507_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof(lean_object* v_s_1508_, lean_object* v_t_1509_, lean_object* v_a_1510_, lean_object* v_x_1511_, lean_object* v_b_1512_, lean_object* v_y_1513_, lean_object* v_v_1514_, lean_object* v_px_1515_, lean_object* v_py_1516_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1573_; lean_object* v___y_1574_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1597_; lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v___y_1603_; lean_object* v_lowerBound_1621_; lean_object* v_upperBound_1622_; lean_object* v___x_1623_; lean_object* v_type_1624_; lean_object* v___y_1626_; lean_object* v___y_1627_; lean_object* v___y_1628_; lean_object* v___y_1632_; 
v___x_1517_ = lean_box(0);
v___x_1518_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2, &l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Justification_comboProof___closed__2);
v_lowerBound_1621_ = lean_ctor_get(v_s_1508_, 0);
v_upperBound_1622_ = lean_ctor_get(v_s_1508_, 1);
v___x_1623_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v_type_1624_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1621_))
{
lean_object* v_val_1649_; lean_object* v___x_1650_; lean_object* v___y_1652_; lean_object* v___x_1654_; uint8_t v___x_1655_; 
v_val_1649_ = lean_ctor_get(v_lowerBound_1621_, 0);
v___x_1650_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1654_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1655_ = lean_int_dec_le(v___x_1654_, v_val_1649_);
if (v___x_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
v___x_1656_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1657_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1658_ = lean_int_neg(v_val_1649_);
v___x_1659_ = l_Int_toNat(v___x_1658_);
lean_dec(v___x_1658_);
v___x_1660_ = l_Lean_instToExprInt_mkNat(v___x_1659_);
v___x_1661_ = l_Lean_mkApp3(v___x_1656_, v_type_1624_, v___x_1657_, v___x_1660_);
v___y_1652_ = v___x_1661_;
goto v___jp_1651_;
}
else
{
lean_object* v___x_1662_; lean_object* v___x_1663_; 
v___x_1662_ = l_Int_toNat(v_val_1649_);
v___x_1663_ = l_Lean_instToExprInt_mkNat(v___x_1662_);
v___y_1652_ = v___x_1663_;
goto v___jp_1651_;
}
v___jp_1651_:
{
lean_object* v___x_1653_; 
v___x_1653_ = l_Lean_mkAppB(v___x_1650_, v_type_1624_, v___y_1652_);
v___y_1632_ = v___x_1653_;
goto v___jp_1631_;
}
}
else
{
lean_object* v___x_1648_; 
v___x_1648_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1632_ = v___x_1648_;
goto v___jp_1631_;
}
v___jp_1519_:
{
lean_object* v___x_1527_; lean_object* v___x_1528_; 
v___x_1527_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v___y_1525_, v___y_1524_, v_y_1513_);
v___x_1528_ = l_Lean_mkApp9(v___x_1518_, v___y_1523_, v___y_1520_, v___y_1522_, v___y_1521_, v___y_1526_, v___x_1527_, v_v_1514_, v_px_1515_, v_py_1516_);
return v___x_1528_;
}
v___jp_1529_:
{
lean_object* v_type_1533_; lean_object* v_nil_1534_; lean_object* v_cons_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v___x_1538_; 
v_type_1533_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v_nil_1534_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1535_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_1536_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1534_, v_cons_1535_, v_x_1511_);
v___x_1537_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1538_ = lean_int_dec_le(v___x_1537_, v_b_1512_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; 
v___x_1539_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1540_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1541_ = lean_int_neg(v_b_1512_);
v___x_1542_ = l_Int_toNat(v___x_1541_);
lean_dec(v___x_1541_);
v___x_1543_ = l_Lean_instToExprInt_mkNat(v___x_1542_);
v___x_1544_ = l_Lean_mkApp3(v___x_1539_, v_type_1533_, v___x_1540_, v___x_1543_);
v___y_1520_ = v___y_1530_;
v___y_1521_ = v___x_1536_;
v___y_1522_ = v___y_1532_;
v___y_1523_ = v___y_1531_;
v___y_1524_ = v_cons_1535_;
v___y_1525_ = v_nil_1534_;
v___y_1526_ = v___x_1544_;
goto v___jp_1519_;
}
else
{
lean_object* v___x_1545_; lean_object* v___x_1546_; 
v___x_1545_ = l_Int_toNat(v_b_1512_);
v___x_1546_ = l_Lean_instToExprInt_mkNat(v___x_1545_);
v___y_1520_ = v___y_1530_;
v___y_1521_ = v___x_1536_;
v___y_1522_ = v___y_1532_;
v___y_1523_ = v___y_1531_;
v___y_1524_ = v_cons_1535_;
v___y_1525_ = v_nil_1534_;
v___y_1526_ = v___x_1546_;
goto v___jp_1519_;
}
}
v___jp_1547_:
{
lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1551_ = lean_int_dec_le(v___x_1550_, v_a_1510_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; 
v___x_1552_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1553_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1554_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1555_ = lean_int_neg(v_a_1510_);
v___x_1556_ = l_Int_toNat(v___x_1555_);
lean_dec(v___x_1555_);
v___x_1557_ = l_Lean_instToExprInt_mkNat(v___x_1556_);
v___x_1558_ = l_Lean_mkApp3(v___x_1552_, v___x_1553_, v___x_1554_, v___x_1557_);
v___y_1530_ = v___y_1549_;
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___x_1558_;
goto v___jp_1529_;
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1559_ = l_Int_toNat(v_a_1510_);
v___x_1560_ = l_Lean_instToExprInt_mkNat(v___x_1559_);
v___y_1530_ = v___y_1549_;
v___y_1531_ = v___y_1548_;
v___y_1532_ = v___x_1560_;
goto v___jp_1529_;
}
}
v___jp_1561_:
{
lean_object* v___x_1567_; lean_object* v___x_1568_; 
lean_inc_ref(v___y_1562_);
v___x_1567_ = l_Lean_mkAppB(v___y_1562_, v___y_1563_, v___y_1566_);
v___x_1568_ = l_Lean_Expr_app___override(v___y_1565_, v___x_1567_);
v___y_1548_ = v___y_1564_;
v___y_1549_ = v___x_1568_;
goto v___jp_1547_;
}
v___jp_1569_:
{
lean_object* v_upperBound_1575_; lean_object* v___x_1576_; 
v_upperBound_1575_ = lean_ctor_get(v_t_1509_, 1);
lean_inc_ref(v___y_1573_);
v___x_1576_ = l_Lean_Expr_app___override(v___y_1573_, v___y_1574_);
if (!lean_is_scalar(v_upperBound_1575_))
{
lean_object* v_val_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v_val_1580_ = lean_ctor_get(v_upperBound_1575_, 0);
v___x_1581_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1582_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1583_ = lean_int_dec_le(v___x_1582_, v_val_1580_);
if (v___x_1583_ == 0)
{
lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1584_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1585_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__24));
lean_inc_ref(v___y_1570_);
v___x_1586_ = l_Lean_Name_mkStr2(v___y_1570_, v___x_1585_);
v___x_1587_ = l_Lean_Expr_const___override(v___x_1586_, v___x_1517_);
v___x_1588_ = lean_int_neg(v_val_1580_);
v___x_1589_ = l_Int_toNat(v___x_1588_);
lean_dec(v___x_1588_);
v___x_1590_ = l_Lean_instToExprInt_mkNat(v___x_1589_);
lean_inc_ref(v___y_1571_);
v___x_1591_ = l_Lean_mkApp3(v___x_1584_, v___y_1571_, v___x_1587_, v___x_1590_);
v___y_1562_ = v___x_1581_;
v___y_1563_ = v___y_1571_;
v___y_1564_ = v___y_1572_;
v___y_1565_ = v___x_1576_;
v___y_1566_ = v___x_1591_;
goto v___jp_1561_;
}
else
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = l_Int_toNat(v_val_1580_);
v___x_1593_ = l_Lean_instToExprInt_mkNat(v___x_1592_);
v___y_1562_ = v___x_1581_;
v___y_1563_ = v___y_1571_;
v___y_1564_ = v___y_1572_;
v___y_1565_ = v___x_1576_;
v___y_1566_ = v___x_1593_;
goto v___jp_1561_;
}
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1577_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__6);
v___x_1578_ = l_Lean_Expr_app___override(v___x_1577_, v___y_1571_);
v___x_1579_ = l_Lean_Expr_app___override(v___x_1576_, v___x_1578_);
v___y_1548_ = v___y_1572_;
v___y_1549_ = v___x_1579_;
goto v___jp_1547_;
}
}
v___jp_1594_:
{
lean_object* v___x_1601_; 
lean_inc_ref(v___y_1597_);
lean_inc_ref(v___y_1596_);
v___x_1601_ = l_Lean_mkAppB(v___y_1596_, v___y_1597_, v___y_1600_);
v___y_1570_ = v___y_1595_;
v___y_1571_ = v___y_1597_;
v___y_1572_ = v___y_1599_;
v___y_1573_ = v___y_1598_;
v___y_1574_ = v___x_1601_;
goto v___jp_1569_;
}
v___jp_1602_:
{
lean_object* v_lowerBound_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v_type_1607_; 
v_lowerBound_1604_ = lean_ctor_get(v_t_1509_, 0);
v___x_1605_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
v___x_1606_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__4));
v_type_1607_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
if (!lean_is_scalar(v_lowerBound_1604_))
{
lean_object* v_val_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; uint8_t v___x_1612_; 
v_val_1609_ = lean_ctor_get(v_lowerBound_1604_, 0);
v___x_1610_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1611_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1612_ = lean_int_dec_le(v___x_1611_, v_val_1609_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1613_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1614_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1615_ = lean_int_neg(v_val_1609_);
v___x_1616_ = l_Int_toNat(v___x_1615_);
lean_dec(v___x_1615_);
v___x_1617_ = l_Lean_instToExprInt_mkNat(v___x_1616_);
v___x_1618_ = l_Lean_mkApp3(v___x_1613_, v_type_1607_, v___x_1614_, v___x_1617_);
v___y_1595_ = v___x_1606_;
v___y_1596_ = v___x_1610_;
v___y_1597_ = v_type_1607_;
v___y_1598_ = v___x_1605_;
v___y_1599_ = v___y_1603_;
v___y_1600_ = v___x_1618_;
goto v___jp_1594_;
}
else
{
lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1619_ = l_Int_toNat(v_val_1609_);
v___x_1620_ = l_Lean_instToExprInt_mkNat(v___x_1619_);
v___y_1595_ = v___x_1606_;
v___y_1596_ = v___x_1610_;
v___y_1597_ = v_type_1607_;
v___y_1598_ = v___x_1605_;
v___y_1599_ = v___y_1603_;
v___y_1600_ = v___x_1620_;
goto v___jp_1594_;
}
}
else
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_1570_ = v___x_1606_;
v___y_1571_ = v_type_1607_;
v___y_1572_ = v___y_1603_;
v___y_1573_ = v___x_1605_;
v___y_1574_ = v___x_1608_;
goto v___jp_1569_;
}
}
v___jp_1625_:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; 
lean_inc_ref(v___y_1626_);
v___x_1629_ = l_Lean_mkAppB(v___y_1626_, v_type_1624_, v___y_1628_);
v___x_1630_ = l_Lean_Expr_app___override(v___y_1627_, v___x_1629_);
v___y_1603_ = v___x_1630_;
goto v___jp_1602_;
}
v___jp_1631_:
{
lean_object* v___x_1633_; 
v___x_1633_ = l_Lean_Expr_app___override(v___x_1623_, v___y_1632_);
if (!lean_is_scalar(v_upperBound_1622_))
{
lean_object* v_val_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; uint8_t v___x_1639_; 
v_val_1636_ = lean_ctor_get(v_upperBound_1622_, 0);
v___x_1637_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_1638_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1639_ = lean_int_dec_le(v___x_1638_, v_val_1636_);
if (v___x_1639_ == 0)
{
lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1640_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1641_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1642_ = lean_int_neg(v_val_1636_);
v___x_1643_ = l_Int_toNat(v___x_1642_);
lean_dec(v___x_1642_);
v___x_1644_ = l_Lean_instToExprInt_mkNat(v___x_1643_);
v___x_1645_ = l_Lean_mkApp3(v___x_1640_, v_type_1624_, v___x_1641_, v___x_1644_);
v___y_1626_ = v___x_1637_;
v___y_1627_ = v___x_1633_;
v___y_1628_ = v___x_1645_;
goto v___jp_1625_;
}
else
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
v___x_1646_ = l_Int_toNat(v_val_1636_);
v___x_1647_ = l_Lean_instToExprInt_mkNat(v___x_1646_);
v___y_1626_ = v___x_1637_;
v___y_1627_ = v___x_1633_;
v___y_1628_ = v___x_1647_;
goto v___jp_1625_;
}
}
else
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_1635_ = l_Lean_Expr_app___override(v___x_1633_, v___x_1634_);
v___y_1603_ = v___x_1635_;
goto v___jp_1602_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_comboProof___boxed(lean_object* v_s_1664_, lean_object* v_t_1665_, lean_object* v_a_1666_, lean_object* v_x_1667_, lean_object* v_b_1668_, lean_object* v_y_1669_, lean_object* v_v_1670_, lean_object* v_px_1671_, lean_object* v_py_1672_){
_start:
{
lean_object* v_res_1673_; 
v_res_1673_ = l_Lean_Elab_Tactic_Omega_Justification_comboProof(v_s_1664_, v_t_1665_, v_a_1666_, v_x_1667_, v_b_1668_, v_y_1669_, v_v_1670_, v_px_1671_, v_py_1672_);
lean_dec(v_y_1669_);
lean_dec(v_b_1668_);
lean_dec(v_x_1667_);
lean_dec(v_a_1666_);
lean_dec_ref(v_t_1665_);
lean_dec_ref(v_s_1664_);
return v_res_1673_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3(void){
_start:
{
lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; 
v___x_1679_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__10));
v___x_1680_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__2));
v___x_1681_ = l_Lean_Expr_const___override(v___x_1680_, v___x_1679_);
return v___x_1681_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6(void){
_start:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1685_ = lean_box(0);
v___x_1686_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__5));
v___x_1687_ = l_Lean_Expr_const___override(v___x_1686_, v___x_1685_);
return v___x_1687_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9(void){
_start:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = lean_box(0);
v___x_1692_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__8));
v___x_1693_ = l_Lean_Expr_const___override(v___x_1692_, v___x_1691_);
return v___x_1693_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13(void){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1701_ = lean_box(0);
v___x_1702_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__12));
v___x_1703_ = l_Lean_Expr_const___override(v___x_1702_, v___x_1701_);
return v___x_1703_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16(void){
_start:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = lean_box(0);
v___x_1711_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__15));
v___x_1712_ = l_Lean_Expr_const___override(v___x_1711_, v___x_1710_);
return v___x_1712_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19(void){
_start:
{
lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; 
v___x_1718_ = lean_box(0);
v___x_1719_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__18));
v___x_1720_ = l_Lean_Expr_const___override(v___x_1719_, v___x_1718_);
return v___x_1720_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22(void){
_start:
{
lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; 
v___x_1726_ = lean_box(0);
v___x_1727_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__21));
v___x_1728_ = l_Lean_Expr_const___override(v___x_1727_, v___x_1726_);
return v___x_1728_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_bmodProof(lean_object* v_m_1729_, lean_object* v_r_1730_, lean_object* v_i_1731_, lean_object* v_x_1732_, lean_object* v_v_1733_, lean_object* v_w_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_){
_start:
{
lean_object* v_m_1740_; lean_object* v___y_1742_; lean_object* v___x_1764_; uint8_t v___x_1765_; 
v_m_1740_ = l_Lean_mkNatLit(v_m_1729_);
v___x_1764_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_1765_ = lean_int_dec_le(v___x_1764_, v_r_1730_);
if (v___x_1765_ == 0)
{
lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
v___x_1766_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_1767_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_1768_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_1769_ = lean_int_neg(v_r_1730_);
v___x_1770_ = l_Int_toNat(v___x_1769_);
lean_dec(v___x_1769_);
v___x_1771_ = l_Lean_instToExprInt_mkNat(v___x_1770_);
v___x_1772_ = l_Lean_mkApp3(v___x_1766_, v___x_1767_, v___x_1768_, v___x_1771_);
v___y_1742_ = v___x_1772_;
goto v___jp_1741_;
}
else
{
lean_object* v___x_1773_; lean_object* v___x_1774_; 
v___x_1773_ = l_Int_toNat(v_r_1730_);
v___x_1774_ = l_Lean_instToExprInt_mkNat(v___x_1773_);
v___y_1742_ = v___x_1774_;
goto v___jp_1741_;
}
v___jp_1741_:
{
lean_object* v_i_1743_; lean_object* v_nil_1744_; lean_object* v_cons_1745_; lean_object* v_x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___y_1753_; uint8_t v___y_1754_; 
v_i_1743_ = l_Lean_mkNatLit(v_i_1731_);
v_nil_1744_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_1745_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v_x_1746_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_1744_, v_cons_1745_, v_x_1732_);
v___x_1747_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__3);
v___x_1748_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__6);
v___x_1749_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__9);
v___x_1750_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__13);
lean_inc_ref(v_x_1746_);
v___x_1751_ = l_Lean_Expr_app___override(v___x_1750_, v_x_1746_);
lean_inc_ref(v_i_1743_);
v___x_1752_ = l_Lean_mkApp4(v___x_1747_, v___x_1748_, v___x_1749_, v___x_1751_, v_i_1743_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v___x_1752_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_);
v___y_1753_ = _res.v0;
v___y_1754_ = _res.v1;
}
if (v___y_1754_ == 0)
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___y_1759_; uint8_t v___y_1760_; 
v___x_1755_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__16);
lean_inc_ref(v_i_1743_);
lean_inc_ref_n(v_v_1733_, 2);
v___x_1756_ = l_Lean_mkAppB(v___x_1755_, v_v_1733_, v_i_1743_);
v___x_1757_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19);
lean_inc_ref(v_x_1746_);
lean_inc_ref(v_m_1740_);
v___x_1758_ = l_Lean_mkApp3(v___x_1757_, v_m_1740_, v_x_1746_, v_v_1733_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(v___x_1756_, v___x_1758_, v_a_1735_, v_a_1736_, v_a_1737_, v_a_1738_);
v___y_1759_ = _res.v0;
v___y_1760_ = _res.v1;
}
if (v___y_1760_ == 0)
{
lean_object* v___x_1761_; lean_object* v___x_1762_; uint8_t v_tag_1763_; 
v___x_1761_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__22);
v___x_1762_ = l_Lean_mkApp8(v___x_1761_, v_m_1740_, v___y_1742_, v_i_1743_, v_x_1746_, v_v_1733_, v___y_1753_, v___y_1759_, v_w_1734_);
v_tag_1763_ = 0;
struct lean_results_1 _res = {v___x_1762_, v_tag_1763_};
return _res;
}
else
{
lean_dec(v___y_1753_);
lean_dec_ref(v_x_1746_);
lean_dec_ref(v_i_1743_);
lean_dec_ref(v___y_1742_);
lean_dec_ref(v_m_1740_);
lean_dec_ref(v_w_1734_);
lean_dec_ref(v_v_1733_);
struct lean_results_1 _res = {v___y_1759_, v___y_1760_};
return _res;
}
}
else
{
lean_dec_ref(v_x_1746_);
lean_dec_ref(v_i_1743_);
lean_dec_ref(v___y_1742_);
lean_dec_ref(v_m_1740_);
lean_dec_ref(v_w_1734_);
lean_dec_ref(v_v_1733_);
struct lean_results_1 _res = {v___y_1753_, v___y_1754_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_bmodProof___boxed(lean_object* v_m_1775_, lean_object* v_r_1776_, lean_object* v_i_1777_, lean_object* v_x_1778_, lean_object* v_v_1779_, lean_object* v_w_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_){
_start:
{
lean_object* v_res_1786_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_bmodProof(v_m_1775_, v_r_1776_, v_i_1777_, v_x_1778_, v_v_1779_, v_w_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_1784_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v_a_1784_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec_ref(v_a_1781_);
lean_dec(v_x_1778_);
lean_dec(v_r_1776_);
return v_res_1786_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0(void){
_start:
{
lean_object* v___x_1787_; 
v___x_1787_ = l_instMonadEIO___redArg();
return v___x_1787_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1(void){
_start:
{
lean_object* v___x_1788_; lean_object* v___x_1789_; 
v___x_1788_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0, &l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__0);
v___x_1789_ = l_StateRefT_x27_instMonad___redArg(v___x_1788_);
return v___x_1789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(lean_object* v_c_1794_, lean_object* v_v_1795_, lean_object* v_assumptions_1796_, lean_object* v_x_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, uint8_t v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v___x_1808_; lean_object* v_toApplicative_1809_; lean_object* v_toFunctor_1810_; lean_object* v_toSeq_1811_; lean_object* v_toSeqLeft_1812_; lean_object* v_toSeqRight_1813_; lean_object* v___f_1814_; lean_object* v___f_1815_; lean_object* v___f_1816_; lean_object* v___f_1817_; lean_object* v___x_1818_; lean_object* v___f_1819_; lean_object* v___f_1820_; lean_object* v___f_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v_toApplicative_1825_; lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1903_; 
v___x_1808_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__1);
v_toApplicative_1809_ = lean_ctor_get(v___x_1808_, 0);
v_toFunctor_1810_ = lean_ctor_get(v_toApplicative_1809_, 0);
v_toSeq_1811_ = lean_ctor_get(v_toApplicative_1809_, 2);
v_toSeqLeft_1812_ = lean_ctor_get(v_toApplicative_1809_, 3);
v_toSeqRight_1813_ = lean_ctor_get(v_toApplicative_1809_, 4);
v___f_1814_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__2));
v___f_1815_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__3));
lean_inc_ref_n(v_toFunctor_1810_, 2);
v___f_1816_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1816_, 0, v_toFunctor_1810_);
v___f_1817_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1817_, 0, v_toFunctor_1810_);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___f_1816_);
lean_ctor_set(v___x_1818_, 1, v___f_1817_);
lean_inc(v_toSeqRight_1813_);
v___f_1819_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1819_, 0, v_toSeqRight_1813_);
lean_inc(v_toSeqLeft_1812_);
v___f_1820_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1820_, 0, v_toSeqLeft_1812_);
lean_inc(v_toSeq_1811_);
v___f_1821_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1821_, 0, v_toSeq_1811_);
v___x_1822_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1818_);
lean_ctor_set(v___x_1822_, 1, v___f_1814_);
lean_ctor_set(v___x_1822_, 2, v___f_1821_);
lean_ctor_set(v___x_1822_, 3, v___f_1820_);
lean_ctor_set(v___x_1822_, 4, v___f_1819_);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v___f_1815_);
v___x_1824_ = l_StateRefT_x27_instMonad___redArg(v___x_1823_);
v_toApplicative_1825_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_1903_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v___x_1824_, 1);
lean_dec(v_unused_1904_);
v___x_1827_ = v___x_1824_;
v_isShared_1828_ = v_isSharedCheck_1903_;
goto v_resetjp_1826_;
}
else
{
lean_inc(v_toApplicative_1825_);
lean_dec(v___x_1824_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1903_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v_toFunctor_1829_; lean_object* v_toSeq_1830_; lean_object* v_toSeqLeft_1831_; lean_object* v_toSeqRight_1832_; lean_object* v___x_1834_; uint8_t v_isShared_1835_; uint8_t v_isSharedCheck_1901_; 
v_toFunctor_1829_ = lean_ctor_get(v_toApplicative_1825_, 0);
v_toSeq_1830_ = lean_ctor_get(v_toApplicative_1825_, 2);
v_toSeqLeft_1831_ = lean_ctor_get(v_toApplicative_1825_, 3);
v_toSeqRight_1832_ = lean_ctor_get(v_toApplicative_1825_, 4);
v_isSharedCheck_1901_ = !lean_is_exclusive(v_toApplicative_1825_);
if (v_isSharedCheck_1901_ == 0)
{
lean_object* v_unused_1902_; 
v_unused_1902_ = lean_ctor_get(v_toApplicative_1825_, 1);
lean_dec(v_unused_1902_);
v___x_1834_ = v_toApplicative_1825_;
v_isShared_1835_ = v_isSharedCheck_1901_;
goto v_resetjp_1833_;
}
else
{
lean_inc(v_toSeqRight_1832_);
lean_inc(v_toSeqLeft_1831_);
lean_inc(v_toSeq_1830_);
lean_inc(v_toFunctor_1829_);
lean_dec(v_toApplicative_1825_);
v___x_1834_ = lean_box(0);
v_isShared_1835_ = v_isSharedCheck_1901_;
goto v_resetjp_1833_;
}
v_resetjp_1833_:
{
lean_object* v___f_1836_; lean_object* v___f_1837_; lean_object* v___f_1838_; lean_object* v___f_1839_; lean_object* v___x_1840_; lean_object* v___f_1841_; lean_object* v___f_1842_; lean_object* v___f_1843_; lean_object* v___x_1845_; 
v___f_1836_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__4));
v___f_1837_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___closed__5));
lean_inc_ref(v_toFunctor_1829_);
v___f_1838_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1838_, 0, v_toFunctor_1829_);
v___f_1839_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1839_, 0, v_toFunctor_1829_);
v___x_1840_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___f_1838_);
lean_ctor_set(v___x_1840_, 1, v___f_1839_);
v___f_1841_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1841_, 0, v_toSeqRight_1832_);
v___f_1842_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1842_, 0, v_toSeqLeft_1831_);
v___f_1843_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1843_, 0, v_toSeq_1830_);
if (v_isShared_1835_ == 0)
{
lean_ctor_set(v___x_1834_, 4, v___f_1841_);
lean_ctor_set(v___x_1834_, 3, v___f_1842_);
lean_ctor_set(v___x_1834_, 2, v___f_1843_);
lean_ctor_set(v___x_1834_, 1, v___f_1836_);
lean_ctor_set(v___x_1834_, 0, v___x_1840_);
v___x_1845_ = v___x_1834_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v___x_1840_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v___f_1836_);
lean_ctor_set(v_reuseFailAlloc_1900_, 2, v___f_1843_);
lean_ctor_set(v_reuseFailAlloc_1900_, 3, v___f_1842_);
lean_ctor_set(v_reuseFailAlloc_1900_, 4, v___f_1841_);
v___x_1845_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
lean_object* v___x_1847_; 
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 1, v___f_1837_);
lean_ctor_set(v___x_1827_, 0, v___x_1845_);
v___x_1847_ = v___x_1827_;
goto v_reusejp_1846_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v___x_1845_);
lean_ctor_set(v_reuseFailAlloc_1899_, 1, v___f_1837_);
v___x_1847_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1846_;
}
v_reusejp_1846_:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1848_ = l_StateRefT_x27_instMonad___redArg(v___x_1847_);
v___x_1849_ = l_ReaderT_instMonad___redArg(v___x_1848_);
v___x_1850_ = l_ReaderT_instMonad___redArg(v___x_1849_);
v___x_1851_ = l_StateRefT_x27_instMonad___redArg(v___x_1850_);
v___x_1852_ = l_StateRefT_x27_instMonad___redArg(v___x_1851_);
switch(lean_ptr_tag(v_x_1797_))
{
case 0:
{
lean_object* v_i_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_2679__overap_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
lean_dec_ref(v_v_1795_);
v_i_1853_ = lean_ctor_get(v_x_1797_, 2);
lean_inc(v_i_1853_);
lean_dec_ref_known(v_x_1797_, 3);
v___x_1854_ = l_Lean_instInhabitedExpr;
v___x_1855_ = l_instInhabitedOfMonad___redArg(v___x_1852_, v___x_1854_);
v___x_2679__overap_1856_ = lean_array_get(v___x_1855_, v_assumptions_1796_, v_i_1853_);
lean_dec(v_i_1853_);
lean_dec(v___x_1855_);
v___x_1857_ = lean_box(v_a_1801_);
lean_inc(v_a_1806_);
lean_inc_ref(v_a_1805_);
lean_inc(v_a_1804_);
lean_inc_ref(v_a_1803_);
lean_inc(v_a_1802_);
lean_inc_ref(v_a_1800_);
lean_inc(v_a_1799_);
lean_inc(v_a_1798_);
v___x_1858_ = lean_apply_10(v___x_2679__overap_1856_, v_a_1798_, v_a_1799_, v_a_1800_, v___x_1857_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1858_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1858_);
lean_dec_ref(v___x_1858_);
return _res;
}
case 1:
{
lean_object* v_s_1859_; lean_object* v_c_1860_; lean_object* v_j_1861_; lean_object* v___y_1862_; uint8_t v___y_1863_; 
lean_dec_ref(v___x_1852_);
v_s_1859_ = lean_ctor_get(v_x_1797_, 0);
lean_inc_ref(v_s_1859_);
v_c_1860_ = lean_ctor_get(v_x_1797_, 1);
lean_inc(v_c_1860_);
v_j_1861_ = lean_ctor_get(v_x_1797_, 2);
lean_inc_ref(v_j_1861_);
lean_dec_ref_known(v_x_1797_, 3);
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1860_, v_v_1795_, v_assumptions_1796_, v_j_1861_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1862_ = _res.v0;
v___y_1863_ = _res.v1;
}
if (v___y_1863_ == 0)
{
lean_object* v___x_1864_; uint8_t v_tag_1865_; 
v___x_1864_ = l_Lean_Elab_Tactic_Omega_Justification_tidyProof(v_s_1859_, v_c_1860_, v_v_1795_, v___y_1862_);
lean_dec(v_c_1860_);
lean_dec_ref(v_s_1859_);
v_tag_1865_ = 0;
struct lean_results_1 _res = {v___x_1864_, v_tag_1865_};
return _res;
}
else
{
lean_dec(v_c_1860_);
lean_dec_ref(v_s_1859_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1862_, v___y_1863_};
return _res;
}
}
case 2:
{
lean_object* v_s_1866_; lean_object* v_t_1867_; lean_object* v_j_1868_; lean_object* v_k_1869_; lean_object* v___y_1870_; uint8_t v___y_1871_; 
lean_dec_ref(v___x_1852_);
v_s_1866_ = lean_ctor_get(v_x_1797_, 0);
lean_inc_ref(v_s_1866_);
v_t_1867_ = lean_ctor_get(v_x_1797_, 1);
lean_inc_ref(v_t_1867_);
v_j_1868_ = lean_ctor_get(v_x_1797_, 3);
lean_inc_ref(v_j_1868_);
v_k_1869_ = lean_ctor_get(v_x_1797_, 4);
lean_inc_ref(v_k_1869_);
lean_dec_ref_known(v_x_1797_, 5);
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1794_, v_v_1795_, v_assumptions_1796_, v_j_1868_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1870_ = _res.v0;
v___y_1871_ = _res.v1;
}
if (v___y_1871_ == 0)
{
lean_object* v___y_1872_; uint8_t v___y_1873_; 
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1794_, v_v_1795_, v_assumptions_1796_, v_k_1869_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1872_ = _res.v0;
v___y_1873_ = _res.v1;
}
if (v___y_1873_ == 0)
{
lean_object* v___x_1874_; uint8_t v_tag_1875_; 
v___x_1874_ = l_Lean_Elab_Tactic_Omega_Justification_combineProof(v_s_1866_, v_t_1867_, v_c_1794_, v_v_1795_, v___y_1870_, v___y_1872_);
lean_dec_ref(v_t_1867_);
lean_dec_ref(v_s_1866_);
v_tag_1875_ = 0;
struct lean_results_1 _res = {v___x_1874_, v_tag_1875_};
return _res;
}
else
{
lean_dec(v___y_1870_);
lean_dec_ref(v_t_1867_);
lean_dec_ref(v_s_1866_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1872_, v___y_1873_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1869_);
lean_dec_ref(v_t_1867_);
lean_dec_ref(v_s_1866_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1870_, v___y_1871_};
return _res;
}
}
case 3:
{
lean_object* v_s_1876_; lean_object* v_t_1877_; lean_object* v_x_1878_; lean_object* v_y_1879_; lean_object* v_a_1880_; lean_object* v_j_1881_; lean_object* v_b_1882_; lean_object* v_k_1883_; lean_object* v___y_1884_; uint8_t v___y_1885_; 
lean_dec_ref(v___x_1852_);
v_s_1876_ = lean_ctor_get(v_x_1797_, 0);
lean_inc_ref(v_s_1876_);
v_t_1877_ = lean_ctor_get(v_x_1797_, 1);
lean_inc_ref(v_t_1877_);
v_x_1878_ = lean_ctor_get(v_x_1797_, 2);
lean_inc(v_x_1878_);
v_y_1879_ = lean_ctor_get(v_x_1797_, 3);
lean_inc(v_y_1879_);
v_a_1880_ = lean_ctor_get(v_x_1797_, 4);
lean_inc(v_a_1880_);
v_j_1881_ = lean_ctor_get(v_x_1797_, 5);
lean_inc_ref(v_j_1881_);
v_b_1882_ = lean_ctor_get(v_x_1797_, 6);
lean_inc(v_b_1882_);
v_k_1883_ = lean_ctor_get(v_x_1797_, 7);
lean_inc_ref(v_k_1883_);
lean_dec_ref_known(v_x_1797_, 8);
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_1878_, v_v_1795_, v_assumptions_1796_, v_j_1881_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1884_ = _res.v0;
v___y_1885_ = _res.v1;
}
if (v___y_1885_ == 0)
{
lean_object* v___y_1886_; uint8_t v___y_1887_; 
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_y_1879_, v_v_1795_, v_assumptions_1796_, v_k_1883_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1886_ = _res.v0;
v___y_1887_ = _res.v1;
}
if (v___y_1887_ == 0)
{
lean_object* v___x_1888_; uint8_t v_tag_1889_; 
v___x_1888_ = l_Lean_Elab_Tactic_Omega_Justification_comboProof(v_s_1876_, v_t_1877_, v_a_1880_, v_x_1878_, v_b_1882_, v_y_1879_, v_v_1795_, v___y_1884_, v___y_1886_);
lean_dec(v_y_1879_);
lean_dec(v_b_1882_);
lean_dec(v_x_1878_);
lean_dec(v_a_1880_);
lean_dec_ref(v_t_1877_);
lean_dec_ref(v_s_1876_);
v_tag_1889_ = 0;
struct lean_results_1 _res = {v___x_1888_, v_tag_1889_};
return _res;
}
else
{
lean_dec(v___y_1884_);
lean_dec(v_b_1882_);
lean_dec(v_a_1880_);
lean_dec(v_y_1879_);
lean_dec(v_x_1878_);
lean_dec_ref(v_t_1877_);
lean_dec_ref(v_s_1876_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1886_, v___y_1887_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1883_);
lean_dec(v_b_1882_);
lean_dec(v_a_1880_);
lean_dec(v_y_1879_);
lean_dec(v_x_1878_);
lean_dec_ref(v_t_1877_);
lean_dec_ref(v_s_1876_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1884_, v___y_1885_};
return _res;
}
}
case 4:
{
lean_object* v_m_1890_; lean_object* v_r_1891_; lean_object* v_i_1892_; lean_object* v_x_1893_; lean_object* v_j_1894_; lean_object* v___y_1895_; uint8_t v___y_1896_; 
lean_dec_ref(v___x_1852_);
v_m_1890_ = lean_ctor_get(v_x_1797_, 0);
lean_inc(v_m_1890_);
v_r_1891_ = lean_ctor_get(v_x_1797_, 1);
lean_inc(v_r_1891_);
v_i_1892_ = lean_ctor_get(v_x_1797_, 2);
lean_inc(v_i_1892_);
v_x_1893_ = lean_ctor_get(v_x_1797_, 3);
lean_inc(v_x_1893_);
v_j_1894_ = lean_ctor_get(v_x_1797_, 4);
lean_inc_ref(v_j_1894_);
lean_dec_ref_known(v_x_1797_, 5);
lean_inc_ref(v_v_1795_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_1893_, v_v_1795_, v_assumptions_1796_, v_j_1894_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1895_ = _res.v0;
v___y_1896_ = _res.v1;
}
if (v___y_1896_ == 0)
{
lean_object* v___y_1897_; uint8_t v___y_1898_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_bmodProof(v_m_1890_, v_r_1891_, v_i_1892_, v_x_1893_, v_v_1795_, v___y_1895_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
lean_dec(v_x_1893_);
lean_dec(v_r_1891_);
struct lean_results_1 _res = {v___y_1897_, v___y_1898_};
return _res;
}
else
{
lean_dec(v_x_1893_);
lean_dec(v_i_1892_);
lean_dec(v_r_1891_);
lean_dec(v_m_1890_);
lean_dec_ref(v_v_1795_);
struct lean_results_1 _res = {v___y_1895_, v___y_1896_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___redArg___boxed(lean_object* v_c_1905_, lean_object* v_v_1906_, lean_object* v_assumptions_1907_, lean_object* v_x_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_){
_start:
{
uint8_t v_a_boxed_1919_; lean_object* v_res_1920_; 
v_a_boxed_1919_ = lean_unbox(v_a_1912_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1905_, v_v_1906_, v_assumptions_1907_, v_x_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_boxed_1919_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v_a_1917_);
lean_dec_ref(v_a_1916_);
lean_dec(v_a_1915_);
lean_dec_ref(v_a_1914_);
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1911_);
lean_dec(v_a_1910_);
lean_dec(v_a_1909_);
lean_dec_ref(v_assumptions_1907_);
lean_dec(v_c_1905_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Justification_proof(lean_object* v_s_1921_, lean_object* v_c_1922_, lean_object* v_v_1923_, lean_object* v_assumptions_1924_, lean_object* v_x_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, uint8_t v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_){
_start:
{
return l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_c_1922_, v_v_1923_, v_assumptions_1924_, v_x_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_, v_a_1931_, v_a_1932_, v_a_1933_, v_a_1934_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Justification_proof___boxed(lean_object* v_s_1938_, lean_object* v_c_1939_, lean_object* v_v_1940_, lean_object* v_assumptions_1941_, lean_object* v_x_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_){
_start:
{
uint8_t v_a_boxed_1953_; lean_object* v_res_1954_; 
v_a_boxed_1953_ = lean_unbox(v_a_1946_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof(v_s_1938_, v_c_1939_, v_v_1940_, v_assumptions_1941_, v_x_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_boxed_1953_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_, v_a_1951_);
v_res_1954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1954_, 0, _res.v0);
}
lean_dec(v_a_1951_);
lean_dec_ref(v_a_1950_);
lean_dec(v_a_1949_);
lean_dec_ref(v_a_1948_);
lean_dec(v_a_1947_);
lean_dec_ref(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec(v_a_1943_);
lean_dec_ref(v_assumptions_1941_);
lean_dec(v_c_1939_);
lean_dec_ref(v_s_1938_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_instToString___lam__0(lean_object* v_f_1955_){
_start:
{
lean_object* v_coeffs_1956_; lean_object* v_constraint_1957_; lean_object* v_justification_1958_; lean_object* v___x_1959_; 
v_coeffs_1956_ = lean_ctor_get(v_f_1955_, 0);
lean_inc(v_coeffs_1956_);
v_constraint_1957_ = lean_ctor_get(v_f_1955_, 1);
lean_inc_ref(v_constraint_1957_);
v_justification_1958_ = lean_ctor_get(v_f_1955_, 2);
lean_inc_ref(v_justification_1958_);
lean_dec_ref(v_f_1955_);
v___x_1959_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_constraint_1957_, v_coeffs_1956_, v_justification_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_tidy(lean_object* v_f_1962_){
_start:
{
lean_object* v_coeffs_1963_; lean_object* v_constraint_1964_; lean_object* v_justification_1965_; lean_object* v___x_1966_; 
v_coeffs_1963_ = lean_ctor_get(v_f_1962_, 0);
v_constraint_1964_ = lean_ctor_get(v_f_1962_, 1);
v_justification_1965_ = lean_ctor_get(v_f_1962_, 2);
lean_inc_ref(v_justification_1965_);
lean_inc(v_coeffs_1963_);
lean_inc_ref(v_constraint_1964_);
v___x_1966_ = l_Lean_Elab_Tactic_Omega_Justification_tidy_x3f(v_constraint_1964_, v_coeffs_1963_, v_justification_1965_);
if (!lean_is_scalar(v___x_1966_))
{
lean_object* v___x_1968_; uint8_t v_isShared_1969_; uint8_t v_isSharedCheck_1978_; 
v_isSharedCheck_1978_ = !lean_is_exclusive(v_f_1962_);
if (v_isSharedCheck_1978_ == 0)
{
lean_object* v_unused_1979_; lean_object* v_unused_1980_; lean_object* v_unused_1981_; 
v_unused_1979_ = lean_ctor_get(v_f_1962_, 2);
lean_dec(v_unused_1979_);
v_unused_1980_ = lean_ctor_get(v_f_1962_, 1);
lean_dec(v_unused_1980_);
v_unused_1981_ = lean_ctor_get(v_f_1962_, 0);
lean_dec(v_unused_1981_);
v___x_1968_ = v_f_1962_;
v_isShared_1969_ = v_isSharedCheck_1978_;
goto v_resetjp_1967_;
}
else
{
lean_dec(v_f_1962_);
v___x_1968_ = lean_box(0);
v_isShared_1969_ = v_isSharedCheck_1978_;
goto v_resetjp_1967_;
}
v_resetjp_1967_:
{
lean_object* v_val_1970_; lean_object* v_snd_1971_; lean_object* v_fst_1972_; lean_object* v_fst_1973_; lean_object* v_snd_1974_; lean_object* v___x_1976_; 
v_val_1970_ = lean_ctor_get(v___x_1966_, 0);
lean_inc(v_val_1970_);
lean_dec_ref_known(v___x_1966_, 1);
v_snd_1971_ = lean_ctor_get(v_val_1970_, 1);
lean_inc(v_snd_1971_);
v_fst_1972_ = lean_ctor_get(v_val_1970_, 0);
lean_inc(v_fst_1972_);
lean_dec(v_val_1970_);
v_fst_1973_ = lean_ctor_get(v_snd_1971_, 0);
lean_inc(v_fst_1973_);
v_snd_1974_ = lean_ctor_get(v_snd_1971_, 1);
lean_inc(v_snd_1974_);
lean_dec(v_snd_1971_);
if (v_isShared_1969_ == 0)
{
lean_ctor_set(v___x_1968_, 2, v_snd_1974_);
lean_ctor_set(v___x_1968_, 1, v_fst_1972_);
lean_ctor_set(v___x_1968_, 0, v_fst_1973_);
v___x_1976_ = v___x_1968_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v_fst_1973_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_fst_1972_);
lean_ctor_set(v_reuseFailAlloc_1977_, 2, v_snd_1974_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
return v___x_1976_;
}
}
}
else
{
return v_f_1962_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Fact_combo(lean_object* v_a_1982_, lean_object* v_f_1983_, lean_object* v_b_1984_, lean_object* v_g_1985_){
_start:
{
lean_object* v_coeffs_1986_; lean_object* v_constraint_1987_; lean_object* v_justification_1988_; lean_object* v_coeffs_1989_; lean_object* v_constraint_1990_; lean_object* v_justification_1991_; lean_object* v___x_1993_; uint8_t v_isShared_1994_; uint8_t v_isSharedCheck_2001_; 
v_coeffs_1986_ = lean_ctor_get(v_f_1983_, 0);
lean_inc(v_coeffs_1986_);
v_constraint_1987_ = lean_ctor_get(v_f_1983_, 1);
lean_inc_ref(v_constraint_1987_);
v_justification_1988_ = lean_ctor_get(v_f_1983_, 2);
lean_inc_ref(v_justification_1988_);
lean_dec_ref(v_f_1983_);
v_coeffs_1989_ = lean_ctor_get(v_g_1985_, 0);
v_constraint_1990_ = lean_ctor_get(v_g_1985_, 1);
v_justification_1991_ = lean_ctor_get(v_g_1985_, 2);
v_isSharedCheck_2001_ = !lean_is_exclusive(v_g_1985_);
if (v_isSharedCheck_2001_ == 0)
{
v___x_1993_ = v_g_1985_;
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
else
{
lean_inc(v_justification_1991_);
lean_inc(v_constraint_1990_);
lean_inc(v_coeffs_1989_);
lean_dec(v_g_1985_);
v___x_1993_ = lean_box(0);
v_isShared_1994_ = v_isSharedCheck_2001_;
goto v_resetjp_1992_;
}
v_resetjp_1992_:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1999_; 
lean_inc(v_coeffs_1989_);
lean_inc(v_coeffs_1986_);
v___x_1995_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_1982_, v_b_1984_, v_coeffs_1986_, v_coeffs_1989_);
lean_inc_ref(v_constraint_1990_);
lean_inc(v_b_1984_);
lean_inc_ref(v_constraint_1987_);
lean_inc(v_a_1982_);
v___x_1996_ = l_Lean_Omega_Constraint_combo(v_a_1982_, v_constraint_1987_, v_b_1984_, v_constraint_1990_);
v___x_1997_ = lean_alloc_ctor(3, 8, 0);
lean_ctor_set(v___x_1997_, 0, v_constraint_1987_);
lean_ctor_set(v___x_1997_, 1, v_constraint_1990_);
lean_ctor_set(v___x_1997_, 2, v_coeffs_1986_);
lean_ctor_set(v___x_1997_, 3, v_coeffs_1989_);
lean_ctor_set(v___x_1997_, 4, v_a_1982_);
lean_ctor_set(v___x_1997_, 5, v_justification_1988_);
lean_ctor_set(v___x_1997_, 6, v_b_1984_);
lean_ctor_set(v___x_1997_, 7, v_justification_1991_);
if (v_isShared_1994_ == 0)
{
lean_ctor_set(v___x_1993_, 2, v___x_1997_);
lean_ctor_set(v___x_1993_, 1, v___x_1996_);
lean_ctor_set(v___x_1993_, 0, v___x_1995_);
v___x_1999_ = v___x_1993_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1995_);
lean_ctor_set(v_reuseFailAlloc_2000_, 1, v___x_1996_);
lean_ctor_set(v_reuseFailAlloc_2000_, 2, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__10));
v___x_2028_ = l_Lean_mkAtom(v___x_2027_);
return v___x_2028_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12(void){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__11);
v___x_2030_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2031_ = lean_array_push(v___x_2030_, v___x_2029_);
return v___x_2031_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13(void){
_start:
{
lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2032_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__12);
v___x_2033_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__9));
v___x_2034_ = lean_box(2);
v___x_2035_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2034_);
lean_ctor_set(v___x_2035_, 1, v___x_2033_);
lean_ctor_set(v___x_2035_, 2, v___x_2032_);
return v___x_2035_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14(void){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; 
v___x_2036_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__13);
v___x_2037_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2038_ = lean_array_push(v___x_2037_, v___x_2036_);
return v___x_2038_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15(void){
_start:
{
lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v___x_2039_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__14);
v___x_2040_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__7));
v___x_2041_ = lean_box(2);
v___x_2042_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2041_);
lean_ctor_set(v___x_2042_, 1, v___x_2040_);
lean_ctor_set(v___x_2042_, 2, v___x_2039_);
return v___x_2042_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16(void){
_start:
{
lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; 
v___x_2043_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__15);
v___x_2044_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2045_ = lean_array_push(v___x_2044_, v___x_2043_);
return v___x_2045_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17(void){
_start:
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2046_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__16);
v___x_2047_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__5));
v___x_2048_ = lean_box(2);
v___x_2049_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2048_);
lean_ctor_set(v___x_2049_, 1, v___x_2047_);
lean_ctor_set(v___x_2049_, 2, v___x_2046_);
return v___x_2049_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18(void){
_start:
{
lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2050_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__17);
v___x_2051_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__3));
v___x_2052_ = lean_array_push(v___x_2051_, v___x_2050_);
return v___x_2052_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19(void){
_start:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
v___x_2053_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__18);
v___x_2054_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__2));
v___x_2055_ = lean_box(2);
v___x_2056_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2055_);
lean_ctor_set(v___x_2056_, 1, v___x_2054_);
lean_ctor_set(v___x_2056_, 2, v___x_2053_);
return v___x_2056_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam(void){
_start:
{
lean_object* v___x_2057_; 
v___x_2057_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse_x3f__spec___autoParam___closed__19);
return v___x_2057_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_isEmpty(lean_object* v_p_2058_){
_start:
{
lean_object* v_constraints_2059_; lean_object* v_size_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v_constraints_2059_ = lean_ctor_get(v_p_2058_, 2);
v_size_2060_ = lean_ctor_get(v_constraints_2059_, 0);
v___x_2061_ = lean_unsigned_to_nat(0u);
v___x_2062_ = lean_nat_dec_eq(v_size_2060_, v___x_2061_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_isEmpty___boxed(lean_object* v_p_2063_){
_start:
{
uint8_t v_res_2064_; lean_object* v_r_2065_; 
v_res_2064_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_2063_);
lean_dec_ref(v_p_2063_);
v_r_2065_ = lean_box(v_res_2064_);
return v_r_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__0(lean_object* v_a_2066_, lean_object* v_b_2067_, lean_object* v_d_2068_){
_start:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2069_, 0, v_a_2066_);
lean_ctor_set(v___x_2069_, 1, v_b_2067_);
v___x_2070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
lean_ctor_set(v___x_2070_, 1, v_d_2068_);
return v___x_2070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__1(lean_object* v___x_2071_, lean_object* v_x_2072_){
_start:
{
lean_object* v_snd_2073_; lean_object* v_constraint_2074_; lean_object* v_fst_2075_; lean_object* v_lowerBound_2076_; lean_object* v_upperBound_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___y_2082_; lean_object* v___y_2083_; 
v_snd_2073_ = lean_ctor_get(v_x_2072_, 1);
v_constraint_2074_ = lean_ctor_get(v_snd_2073_, 1);
lean_inc_ref(v_constraint_2074_);
v_fst_2075_ = lean_ctor_get(v_x_2072_, 0);
lean_inc(v_fst_2075_);
lean_dec_ref(v_x_2072_);
v_lowerBound_2076_ = lean_ctor_get(v_constraint_2074_, 0);
lean_inc(v_lowerBound_2076_);
v_upperBound_2077_ = lean_ctor_get(v_constraint_2074_, 1);
lean_inc(v_upperBound_2077_);
lean_dec_ref(v_constraint_2074_);
v___x_2078_ = l_List_toString___redArg(v___x_2071_, v_fst_2075_);
v___x_2079_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_2080_ = lean_string_append(v___x_2078_, v___x_2079_);
if (!lean_is_scalar(v_lowerBound_2076_))
{
if (!lean_is_scalar(v_upperBound_2077_))
{
lean_object* v_val_2128_; lean_object* v_val_2129_; uint8_t v___x_2130_; 
v_val_2128_ = lean_ctor_get(v_lowerBound_2076_, 0);
lean_inc(v_val_2128_);
lean_dec_ref_known(v_lowerBound_2076_, 1);
v_val_2129_ = lean_ctor_get(v_upperBound_2077_, 0);
lean_inc(v_val_2129_);
lean_dec_ref_known(v_upperBound_2077_, 1);
v___x_2130_ = lean_int_dec_lt(v_val_2129_, v_val_2128_);
if (v___x_2130_ == 0)
{
uint8_t v___x_2131_; 
v___x_2131_ = lean_int_dec_eq(v_val_2128_, v_val_2129_);
if (v___x_2131_ == 0)
{
lean_object* v___x_2132_; lean_object* v___y_2134_; lean_object* v_intZero_2149_; uint8_t v_isNeg_2150_; 
v___x_2132_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_2149_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2150_ = lean_int_dec_lt(v_val_2128_, v_intZero_2149_);
if (v_isNeg_2150_ == 0)
{
lean_object* v_a_2151_; lean_object* v___x_2152_; 
v_a_2151_ = lean_nat_abs(v_val_2128_);
lean_dec(v_val_2128_);
v___x_2152_ = l_Nat_reprFast(v_a_2151_);
lean_dec(v_a_2151_);
v___y_2134_ = v___x_2152_;
goto v___jp_2133_;
}
else
{
lean_object* v_abs_2153_; lean_object* v_one_2154_; lean_object* v_a_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
v_abs_2153_ = lean_nat_abs(v_val_2128_);
lean_dec(v_val_2128_);
v_one_2154_ = lean_unsigned_to_nat(1u);
v_a_2155_ = lean_nat_sub(v_abs_2153_, v_one_2154_);
lean_dec(v_abs_2153_);
v___x_2156_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2157_ = lean_nat_add(v_a_2155_, v_one_2154_);
lean_dec(v_a_2155_);
v___x_2158_ = l_Nat_reprFast(v___x_2157_);
lean_dec(v___x_2157_);
v___x_2159_ = lean_string_append(v___x_2156_, v___x_2158_);
lean_dec_ref(v___x_2158_);
v___y_2134_ = v___x_2159_;
goto v___jp_2133_;
}
v___jp_2133_:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v_intZero_2138_; uint8_t v_isNeg_2139_; 
v___x_2135_ = lean_string_append(v___x_2132_, v___y_2134_);
lean_dec_ref(v___y_2134_);
v___x_2136_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_2137_ = lean_string_append(v___x_2135_, v___x_2136_);
v_intZero_2138_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2139_ = lean_int_dec_lt(v_val_2129_, v_intZero_2138_);
if (v_isNeg_2139_ == 0)
{
lean_object* v_a_2140_; lean_object* v___x_2141_; 
v_a_2140_ = lean_nat_abs(v_val_2129_);
lean_dec(v_val_2129_);
v___x_2141_ = l_Nat_reprFast(v_a_2140_);
lean_dec(v_a_2140_);
v___y_2082_ = v___x_2137_;
v___y_2083_ = v___x_2141_;
goto v___jp_2081_;
}
else
{
lean_object* v_abs_2142_; lean_object* v_one_2143_; lean_object* v_a_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; 
v_abs_2142_ = lean_nat_abs(v_val_2129_);
lean_dec(v_val_2129_);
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
v___y_2082_ = v___x_2137_;
v___y_2083_ = v___x_2148_;
goto v___jp_2081_;
}
}
}
else
{
lean_object* v___x_2160_; lean_object* v___y_2162_; lean_object* v_intZero_2167_; uint8_t v_isNeg_2168_; 
lean_dec(v_val_2129_);
v___x_2160_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_2167_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2168_ = lean_int_dec_lt(v_val_2128_, v_intZero_2167_);
if (v_isNeg_2168_ == 0)
{
lean_object* v_a_2169_; lean_object* v___x_2170_; 
v_a_2169_ = lean_nat_abs(v_val_2128_);
lean_dec(v_val_2128_);
v___x_2170_ = l_Nat_reprFast(v_a_2169_);
lean_dec(v_a_2169_);
v___y_2162_ = v___x_2170_;
goto v___jp_2161_;
}
else
{
lean_object* v_abs_2171_; lean_object* v_one_2172_; lean_object* v_a_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; 
v_abs_2171_ = lean_nat_abs(v_val_2128_);
lean_dec(v_val_2128_);
v_one_2172_ = lean_unsigned_to_nat(1u);
v_a_2173_ = lean_nat_sub(v_abs_2171_, v_one_2172_);
lean_dec(v_abs_2171_);
v___x_2174_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2175_ = lean_nat_add(v_a_2173_, v_one_2172_);
lean_dec(v_a_2173_);
v___x_2176_ = l_Nat_reprFast(v___x_2175_);
lean_dec(v___x_2175_);
v___x_2177_ = lean_string_append(v___x_2174_, v___x_2176_);
lean_dec_ref(v___x_2176_);
v___y_2162_ = v___x_2177_;
goto v___jp_2161_;
}
v___jp_2161_:
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2163_ = lean_string_append(v___x_2160_, v___y_2162_);
lean_dec_ref(v___y_2162_);
v___x_2164_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_2165_ = lean_string_append(v___x_2163_, v___x_2164_);
v___x_2166_ = lean_string_append(v___x_2080_, v___x_2165_);
lean_dec_ref(v___x_2165_);
return v___x_2166_;
}
}
}
else
{
lean_object* v___x_2178_; lean_object* v___x_2179_; 
lean_dec(v_val_2129_);
lean_dec(v_val_2128_);
v___x_2178_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_2179_ = lean_string_append(v___x_2080_, v___x_2178_);
return v___x_2179_;
}
}
else
{
lean_object* v_val_2109_; lean_object* v___x_2110_; lean_object* v___y_2112_; lean_object* v_intZero_2117_; uint8_t v_isNeg_2118_; 
v_val_2109_ = lean_ctor_get(v_lowerBound_2076_, 0);
lean_inc(v_val_2109_);
lean_dec_ref_known(v_lowerBound_2076_, 1);
v___x_2110_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_2117_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2118_ = lean_int_dec_lt(v_val_2109_, v_intZero_2117_);
if (v_isNeg_2118_ == 0)
{
lean_object* v_a_2119_; lean_object* v___x_2120_; 
v_a_2119_ = lean_nat_abs(v_val_2109_);
lean_dec(v_val_2109_);
v___x_2120_ = l_Nat_reprFast(v_a_2119_);
lean_dec(v_a_2119_);
v___y_2112_ = v___x_2120_;
goto v___jp_2111_;
}
else
{
lean_object* v_abs_2121_; lean_object* v_one_2122_; lean_object* v_a_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
v_abs_2121_ = lean_nat_abs(v_val_2109_);
lean_dec(v_val_2109_);
v_one_2122_ = lean_unsigned_to_nat(1u);
v_a_2123_ = lean_nat_sub(v_abs_2121_, v_one_2122_);
lean_dec(v_abs_2121_);
v___x_2124_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2125_ = lean_nat_add(v_a_2123_, v_one_2122_);
lean_dec(v_a_2123_);
v___x_2126_ = l_Nat_reprFast(v___x_2125_);
lean_dec(v___x_2125_);
v___x_2127_ = lean_string_append(v___x_2124_, v___x_2126_);
lean_dec_ref(v___x_2126_);
v___y_2112_ = v___x_2127_;
goto v___jp_2111_;
}
v___jp_2111_:
{
lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; 
v___x_2113_ = lean_string_append(v___x_2110_, v___y_2112_);
lean_dec_ref(v___y_2112_);
v___x_2114_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_2115_ = lean_string_append(v___x_2113_, v___x_2114_);
v___x_2116_ = lean_string_append(v___x_2080_, v___x_2115_);
lean_dec_ref(v___x_2115_);
return v___x_2116_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_2077_))
{
lean_object* v_val_2090_; lean_object* v___x_2091_; lean_object* v___y_2093_; lean_object* v_intZero_2098_; uint8_t v_isNeg_2099_; 
v_val_2090_ = lean_ctor_get(v_upperBound_2077_, 0);
lean_inc(v_val_2090_);
lean_dec_ref_known(v_upperBound_2077_, 1);
v___x_2091_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_2098_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2099_ = lean_int_dec_lt(v_val_2090_, v_intZero_2098_);
if (v_isNeg_2099_ == 0)
{
lean_object* v_a_2100_; lean_object* v___x_2101_; 
v_a_2100_ = lean_nat_abs(v_val_2090_);
lean_dec(v_val_2090_);
v___x_2101_ = l_Nat_reprFast(v_a_2100_);
lean_dec(v_a_2100_);
v___y_2093_ = v___x_2101_;
goto v___jp_2092_;
}
else
{
lean_object* v_abs_2102_; lean_object* v_one_2103_; lean_object* v_a_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v_abs_2102_ = lean_nat_abs(v_val_2090_);
lean_dec(v_val_2090_);
v_one_2103_ = lean_unsigned_to_nat(1u);
v_a_2104_ = lean_nat_sub(v_abs_2102_, v_one_2103_);
lean_dec(v_abs_2102_);
v___x_2105_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_2106_ = lean_nat_add(v_a_2104_, v_one_2103_);
lean_dec(v_a_2104_);
v___x_2107_ = l_Nat_reprFast(v___x_2106_);
lean_dec(v___x_2106_);
v___x_2108_ = lean_string_append(v___x_2105_, v___x_2107_);
lean_dec_ref(v___x_2107_);
v___y_2093_ = v___x_2108_;
goto v___jp_2092_;
}
v___jp_2092_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; 
v___x_2094_ = lean_string_append(v___x_2091_, v___y_2093_);
lean_dec_ref(v___y_2093_);
v___x_2095_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_2096_ = lean_string_append(v___x_2094_, v___x_2095_);
v___x_2097_ = lean_string_append(v___x_2080_, v___x_2096_);
lean_dec_ref(v___x_2096_);
return v___x_2097_;
}
}
else
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
v___x_2088_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_2089_ = lean_string_append(v___x_2080_, v___x_2088_);
return v___x_2089_;
}
}
v___jp_2081_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v___x_2084_ = lean_string_append(v___y_2082_, v___y_2083_);
lean_dec_ref(v___y_2083_);
v___x_2085_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_2086_ = lean_string_append(v___x_2084_, v___x_2085_);
v___x_2087_ = lean_string_append(v___x_2080_, v___x_2086_);
lean_dec_ref(v___x_2086_);
return v___x_2087_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__2(lean_object* v___x_2180_, lean_object* v___f_2181_, lean_object* v_l_2182_, lean_object* v_acc_2183_){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = l_Std_DHashMap_Internal_AssocList_foldrM___redArg(v___x_2180_, v___f_2181_, v_acc_2183_, v_l_2182_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3(lean_object* v___f_2206_, lean_object* v___f_2207_, lean_object* v_p_2208_){
_start:
{
uint8_t v_possible_2209_; 
v_possible_2209_ = lean_ctor_get_uint8(v_p_2208_, sizeof(void*)*7);
if (v_possible_2209_ == 0)
{
lean_object* v___x_2210_; 
lean_dec_ref(v_p_2208_);
lean_dec_ref(v___f_2207_);
lean_dec_ref(v___f_2206_);
v___x_2210_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0));
return v___x_2210_;
}
else
{
lean_object* v_constraints_2211_; uint8_t v___x_2212_; 
v_constraints_2211_ = lean_ctor_get(v_p_2208_, 2);
lean_inc_ref(v_constraints_2211_);
v___x_2212_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_2208_);
lean_dec_ref(v_p_2208_);
if (v___x_2212_ == 0)
{
lean_object* v___x_2213_; lean_object* v_buckets_2214_; lean_object* v___x_2215_; lean_object* v___y_2217_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___x_2223_; uint8_t v___x_2224_; 
v___x_2213_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__10));
v_buckets_2214_ = lean_ctor_get(v_constraints_2211_, 1);
lean_inc_ref(v_buckets_2214_);
lean_dec_ref(v_constraints_2211_);
v___x_2215_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_2221_ = lean_box(0);
v___x_2222_ = lean_array_get_size(v_buckets_2214_);
v___x_2223_ = lean_unsigned_to_nat(0u);
v___x_2224_ = lean_nat_dec_lt(v___x_2223_, v___x_2222_);
if (v___x_2224_ == 0)
{
lean_dec_ref(v_buckets_2214_);
lean_dec_ref(v___f_2207_);
v___y_2217_ = v___x_2221_;
goto v___jp_2216_;
}
else
{
lean_object* v___f_2225_; size_t v___x_2226_; size_t v___x_2227_; lean_object* v___x_2228_; 
v___f_2225_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__2), 4, 2);
lean_closure_set(v___f_2225_, 0, v___x_2213_);
lean_closure_set(v___f_2225_, 1, v___f_2207_);
v___x_2226_ = lean_usize_of_nat(v___x_2222_);
v___x_2227_ = ((size_t)0ULL);
v___x_2228_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2213_, v___f_2225_, v_buckets_2214_, v___x_2226_, v___x_2227_, v___x_2221_);
v___y_2217_ = v___x_2228_;
goto v___jp_2216_;
}
v___jp_2216_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; 
v___x_2218_ = lean_box(0);
v___x_2219_ = l_List_mapTR_loop___redArg(v___f_2206_, v___y_2217_, v___x_2218_);
v___x_2220_ = l_String_intercalate(v___x_2215_, v___x_2219_);
return v___x_2220_;
}
}
else
{
lean_object* v___x_2229_; 
lean_dec_ref(v_constraints_2211_);
lean_dec_ref(v___f_2207_);
lean_dec_ref(v___f_2206_);
v___x_2229_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11));
return v___x_2229_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; lean_object* v___x_2246_; 
v___x_2244_ = lean_box(0);
v___x_2245_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__1));
v___x_2246_ = l_Lean_Expr_const___override(v___x_2245_, v___x_2244_);
return v___x_2246_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6(void){
_start:
{
lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2254_; 
v___x_2252_ = lean_box(0);
v___x_2253_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__5));
v___x_2254_ = l_Lean_Expr_const___override(v___x_2253_, v___x_2252_);
return v___x_2254_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; 
v___x_2261_ = lean_box(0);
v___x_2262_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__8));
v___x_2263_ = l_Lean_Expr_const___override(v___x_2262_, v___x_2261_);
return v___x_2263_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_proveFalse(lean_object* v_s_2264_, lean_object* v_x_2265_, lean_object* v_j_2266_, lean_object* v_assumptions_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_, lean_object* v_a_2270_, uint8_t v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_){
_start:
{
lean_object* v___y_2278_; uint8_t v___y_2279_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_2269_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
v___y_2278_ = _res.v0;
v___y_2279_ = _res.v1;
}
if (v___y_2279_ == 0)
{
lean_object* v___y_2280_; uint8_t v___y_2281_; 
lean_inc(v___y_2278_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Justification_proof___redArg(v_x_2265_, v___y_2278_, v_assumptions_2267_, v_j_2266_, v_a_2268_, v_a_2269_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
v___y_2280_ = _res.v0;
v___y_2281_ = _res.v1;
}
if (v___y_2281_ == 0)
{
lean_object* v___x_2282_; lean_object* v_lowerBound_2283_; lean_object* v_upperBound_2284_; lean_object* v_nil_2285_; lean_object* v_cons_2286_; lean_object* v___x_2287_; lean_object* v___y_2289_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___x_2306_; lean_object* v___y_2308_; 
v___x_2282_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v_lowerBound_2283_ = lean_ctor_get(v_s_2264_, 0);
v_upperBound_2284_ = lean_ctor_get(v_s_2264_, 1);
v_nil_2285_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_2286_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_2287_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_2285_, v_cons_2286_, v_x_2265_);
v___x_2306_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__2);
if (!lean_is_scalar(v_lowerBound_2283_))
{
lean_object* v_val_2325_; lean_object* v___x_2326_; lean_object* v___y_2328_; lean_object* v___x_2330_; uint8_t v___x_2331_; 
v_val_2325_ = lean_ctor_get(v_lowerBound_2283_, 0);
v___x_2326_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_2330_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2331_ = lean_int_dec_le(v___x_2330_, v_val_2325_);
if (v___x_2331_ == 0)
{
lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; 
v___x_2332_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_2333_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_2334_ = lean_int_neg(v_val_2325_);
v___x_2335_ = l_Int_toNat(v___x_2334_);
lean_dec(v___x_2334_);
v___x_2336_ = l_Lean_instToExprInt_mkNat(v___x_2335_);
v___x_2337_ = l_Lean_mkApp3(v___x_2332_, v___x_2282_, v___x_2333_, v___x_2336_);
v___y_2328_ = v___x_2337_;
goto v___jp_2327_;
}
else
{
lean_object* v___x_2338_; lean_object* v___x_2339_; 
v___x_2338_ = l_Int_toNat(v_val_2325_);
v___x_2339_ = l_Lean_instToExprInt_mkNat(v___x_2338_);
v___y_2328_ = v___x_2339_;
goto v___jp_2327_;
}
v___jp_2327_:
{
lean_object* v___x_2329_; 
v___x_2329_ = l_Lean_mkAppB(v___x_2326_, v___x_2282_, v___y_2328_);
v___y_2308_ = v___x_2329_;
goto v___jp_2307_;
}
}
else
{
lean_object* v___x_2324_; 
v___x_2324_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___y_2308_ = v___x_2324_;
goto v___jp_2307_;
}
v___jp_2288_:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___y_2293_; uint8_t v___y_2294_; 
v___x_2290_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__2);
lean_inc_ref(v___y_2289_);
v___x_2291_ = l_Lean_Expr_app___override(v___x_2290_, v___y_2289_);
v___x_2292_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__6);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2291_, v___x_2292_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
v___y_2293_ = _res.v0;
v___y_2294_ = _res.v1;
}
if (v___y_2294_ == 0)
{
lean_object* v___y_2295_; uint8_t v___y_2296_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v___y_2293_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v___x_2297_; lean_object* v___x_2298_; uint8_t v_tag_2299_; 
v___x_2297_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9, &l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__9);
v___x_2298_ = l_Lean_mkApp5(v___x_2297_, v___y_2289_, v___y_2295_, v___x_2287_, v___y_2278_, v___y_2280_);
v_tag_2299_ = 0;
struct lean_results_1 _res = {v___x_2298_, v_tag_2299_};
return _res;
}
else
{
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___x_2287_);
lean_dec(v___y_2280_);
lean_dec(v___y_2278_);
struct lean_results_1 _res = {v___y_2295_, v___y_2296_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2289_);
lean_dec_ref(v___x_2287_);
lean_dec(v___y_2280_);
lean_dec(v___y_2278_);
struct lean_results_1 _res = {v___y_2293_, v___y_2294_};
return _res;
}
}
v___jp_2300_:
{
lean_object* v___x_2304_; lean_object* v___x_2305_; 
lean_inc_ref(v___y_2302_);
v___x_2304_ = l_Lean_mkAppB(v___y_2302_, v___x_2282_, v___y_2303_);
v___x_2305_ = l_Lean_Expr_app___override(v___y_2301_, v___x_2304_);
v___y_2289_ = v___x_2305_;
goto v___jp_2288_;
}
v___jp_2307_:
{
lean_object* v___x_2309_; 
v___x_2309_ = l_Lean_Expr_app___override(v___x_2306_, v___y_2308_);
if (!lean_is_scalar(v_upperBound_2284_))
{
lean_object* v_val_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; uint8_t v___x_2315_; 
v_val_2312_ = lean_ctor_get(v_upperBound_2284_, 0);
v___x_2313_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__10);
v___x_2314_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2315_ = lean_int_dec_le(v___x_2314_, v_val_2312_);
if (v___x_2315_ == 0)
{
lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; 
v___x_2316_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_2317_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_2318_ = lean_int_neg(v_val_2312_);
v___x_2319_ = l_Int_toNat(v___x_2318_);
lean_dec(v___x_2318_);
v___x_2320_ = l_Lean_instToExprInt_mkNat(v___x_2319_);
v___x_2321_ = l_Lean_mkApp3(v___x_2316_, v___x_2282_, v___x_2317_, v___x_2320_);
v___y_2301_ = v___x_2309_;
v___y_2302_ = v___x_2313_;
v___y_2303_ = v___x_2321_;
goto v___jp_2300_;
}
else
{
lean_object* v___x_2322_; lean_object* v___x_2323_; 
v___x_2322_ = l_Int_toNat(v_val_2312_);
v___x_2323_ = l_Lean_instToExprInt_mkNat(v___x_2322_);
v___y_2301_ = v___x_2309_;
v___y_2302_ = v___x_2313_;
v___y_2303_ = v___x_2323_;
goto v___jp_2300_;
}
}
else
{
lean_object* v___x_2310_; lean_object* v___x_2311_; 
v___x_2310_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7, &l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7_once, _init_l_Lean_Elab_Tactic_Omega_instToExprConstraint___lam__0___closed__7);
v___x_2311_ = l_Lean_Expr_app___override(v___x_2309_, v___x_2310_);
v___y_2289_ = v___x_2311_;
goto v___jp_2288_;
}
}
}
else
{
lean_dec(v___y_2278_);
struct lean_results_1 _res = {v___y_2280_, v___y_2281_};
return _res;
}
}
else
{
lean_dec_ref(v_j_2266_);
struct lean_results_1 _res = {v___y_2278_, v___y_2279_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_proveFalse___boxed(lean_object* v_s_2340_, lean_object* v_x_2341_, lean_object* v_j_2342_, lean_object* v_assumptions_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
uint8_t v_a_boxed_2354_; lean_object* v_res_2355_; 
v_a_boxed_2354_ = lean_unbox(v_a_2347_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_proveFalse(v_s_2340_, v_x_2341_, v_j_2342_, v_assumptions_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_boxed_2354_, v_a_2348_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
v_res_2355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2355_, 0, _res.v0);
}
lean_dec(v_a_2352_);
lean_dec_ref(v_a_2351_);
lean_dec(v_a_2350_);
lean_dec_ref(v_a_2349_);
lean_dec(v_a_2348_);
lean_dec_ref(v_a_2346_);
lean_dec(v_a_2345_);
lean_dec(v_a_2344_);
lean_dec_ref(v_assumptions_2343_);
lean_dec(v_x_2341_);
lean_dec_ref(v_s_2340_);
return v_res_2355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint___lam__0(lean_object* v_constraint_2356_, lean_object* v_coeffs_2357_, lean_object* v_justification_2358_, lean_object* v_x_2359_){
_start:
{
lean_object* v___x_2360_; 
v___x_2360_ = l_Lean_Elab_Tactic_Omega_Justification_toString(v_constraint_2356_, v_coeffs_2357_, v_justification_2358_);
return v___x_2360_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(lean_object* v_a_2361_, lean_object* v_x_2362_){
_start:
{
if (!lean_is_scalar(v_x_2362_))
{
lean_object* v_key_2364_; lean_object* v_tail_2365_; uint8_t v___x_2366_; 
v_key_2364_ = lean_ctor_get(v_x_2362_, 0);
v_tail_2365_ = lean_ctor_get(v_x_2362_, 2);
v___x_2366_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2364_, v_a_2361_);
if (v___x_2366_ == 0)
{
v_x_2362_ = v_tail_2365_;
goto _start;
}
else
{
return v___x_2366_;
}
}
else
{
uint8_t v___x_2363_; 
v___x_2363_ = 0;
return v___x_2363_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg___boxed(lean_object* v_a_2368_, lean_object* v_x_2369_){
_start:
{
uint8_t v_res_2370_; lean_object* v_r_2371_; 
v_res_2370_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2368_, v_x_2369_);
lean_dec(v_x_2369_);
lean_dec(v_a_2368_);
v_r_2371_ = lean_box(v_res_2370_);
return v_r_2371_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(uint64_t v_x_2372_, lean_object* v_x_2373_){
_start:
{
if (!lean_is_scalar(v_x_2373_))
{
lean_object* v_head_2374_; lean_object* v_tail_2375_; lean_object* v_intZero_2376_; uint8_t v_isNeg_2377_; 
v_head_2374_ = lean_ctor_get(v_x_2373_, 0);
v_tail_2375_ = lean_ctor_get(v_x_2373_, 1);
v_intZero_2376_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_2377_ = lean_int_dec_lt(v_head_2374_, v_intZero_2376_);
if (v_isNeg_2377_ == 0)
{
lean_object* v_a_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; uint64_t v___x_2381_; uint64_t v___x_2382_; 
v_a_2378_ = lean_nat_abs(v_head_2374_);
v___x_2379_ = lean_unsigned_to_nat(2u);
v___x_2380_ = lean_nat_mul(v___x_2379_, v_a_2378_);
lean_dec(v_a_2378_);
v___x_2381_ = lean_uint64_of_nat(v___x_2380_);
lean_dec(v___x_2380_);
v___x_2382_ = lean_uint64_mix_hash(v_x_2372_, v___x_2381_);
v_x_2372_ = v___x_2382_;
v_x_2373_ = v_tail_2375_;
goto _start;
}
else
{
lean_object* v_abs_2384_; lean_object* v_one_2385_; lean_object* v_a_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; uint64_t v___x_2390_; uint64_t v___x_2391_; 
v_abs_2384_ = lean_nat_abs(v_head_2374_);
v_one_2385_ = lean_unsigned_to_nat(1u);
v_a_2386_ = lean_nat_sub(v_abs_2384_, v_one_2385_);
lean_dec(v_abs_2384_);
v___x_2387_ = lean_unsigned_to_nat(2u);
v___x_2388_ = lean_nat_mul(v___x_2387_, v_a_2386_);
lean_dec(v_a_2386_);
v___x_2389_ = lean_nat_add(v___x_2388_, v_one_2385_);
lean_dec(v___x_2388_);
v___x_2390_ = lean_uint64_of_nat(v___x_2389_);
lean_dec(v___x_2389_);
v___x_2391_ = lean_uint64_mix_hash(v_x_2372_, v___x_2390_);
v_x_2372_ = v___x_2391_;
v_x_2373_ = v_tail_2375_;
goto _start;
}
}
else
{
return v_x_2372_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0___boxed(lean_object* v_x_2393_, lean_object* v_x_2394_){
_start:
{
uint64_t v_x_743__boxed_2395_; uint64_t v_res_2396_; lean_object* v_r_2397_; 
v_x_743__boxed_2395_ = lean_unbox_uint64(v_x_2393_);
lean_dec_ref(v_x_2393_);
v_res_2396_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v_x_743__boxed_2395_, v_x_2394_);
lean_dec(v_x_2394_);
v_r_2397_ = lean_box_uint64(v_res_2396_);
return v_r_2397_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_x_2398_, lean_object* v_x_2399_){
_start:
{
if (!lean_is_scalar(v_x_2399_))
{
lean_object* v_key_2400_; lean_object* v_value_2401_; lean_object* v_tail_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2426_; 
v_key_2400_ = lean_ctor_get(v_x_2399_, 0);
v_value_2401_ = lean_ctor_get(v_x_2399_, 1);
v_tail_2402_ = lean_ctor_get(v_x_2399_, 2);
v_isSharedCheck_2426_ = !lean_is_exclusive(v_x_2399_);
if (v_isSharedCheck_2426_ == 0)
{
v___x_2404_ = v_x_2399_;
v_isShared_2405_ = v_isSharedCheck_2426_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_tail_2402_);
lean_inc(v_value_2401_);
lean_inc(v_key_2400_);
lean_dec(v_x_2399_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2426_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___x_2406_; uint64_t v___x_2407_; uint64_t v___x_2408_; uint64_t v___x_2409_; uint64_t v___x_2410_; uint64_t v_fold_2411_; uint64_t v___x_2412_; uint64_t v___x_2413_; uint64_t v___x_2414_; size_t v___x_2415_; size_t v___x_2416_; size_t v___x_2417_; size_t v___x_2418_; size_t v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2422_; 
v___x_2406_ = lean_array_get_size(v_x_2398_);
v___x_2407_ = 7ULL;
v___x_2408_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2407_, v_key_2400_);
v___x_2409_ = 32ULL;
v___x_2410_ = lean_uint64_shift_right(v___x_2408_, v___x_2409_);
v_fold_2411_ = lean_uint64_xor(v___x_2408_, v___x_2410_);
v___x_2412_ = 16ULL;
v___x_2413_ = lean_uint64_shift_right(v_fold_2411_, v___x_2412_);
v___x_2414_ = lean_uint64_xor(v_fold_2411_, v___x_2413_);
v___x_2415_ = lean_uint64_to_usize(v___x_2414_);
v___x_2416_ = lean_usize_of_nat(v___x_2406_);
v___x_2417_ = ((size_t)1ULL);
v___x_2418_ = lean_usize_sub(v___x_2416_, v___x_2417_);
v___x_2419_ = lean_usize_land(v___x_2415_, v___x_2418_);
v___x_2420_ = lean_array_uget_borrowed(v_x_2398_, v___x_2419_);
lean_inc(v___x_2420_);
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 2, v___x_2420_);
v___x_2422_ = v___x_2404_;
goto v_reusejp_2421_;
}
else
{
lean_object* v_reuseFailAlloc_2425_; 
v_reuseFailAlloc_2425_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2425_, 0, v_key_2400_);
lean_ctor_set(v_reuseFailAlloc_2425_, 1, v_value_2401_);
lean_ctor_set(v_reuseFailAlloc_2425_, 2, v___x_2420_);
v___x_2422_ = v_reuseFailAlloc_2425_;
goto v_reusejp_2421_;
}
v_reusejp_2421_:
{
lean_object* v___x_2423_; 
v___x_2423_ = lean_array_uset(v_x_2398_, v___x_2419_, v___x_2422_);
v_x_2398_ = v___x_2423_;
v_x_2399_ = v_tail_2402_;
goto _start;
}
}
}
else
{
return v_x_2398_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(lean_object* v_i_2427_, lean_object* v_source_2428_, lean_object* v_target_2429_){
_start:
{
lean_object* v___x_2430_; uint8_t v___x_2431_; 
v___x_2430_ = lean_array_get_size(v_source_2428_);
v___x_2431_ = lean_nat_dec_lt(v_i_2427_, v___x_2430_);
if (v___x_2431_ == 0)
{
lean_dec_ref(v_source_2428_);
lean_dec(v_i_2427_);
return v_target_2429_;
}
else
{
lean_object* v_xs_2432_; lean_object* v_es_2433_; lean_object* v___x_2434_; lean_object* v_source_2435_; lean_object* v_target_2436_; lean_object* v___x_2437_; lean_object* v___x_2438_; 
v_xs_2432_ = lean_ensure_exclusive_array(v_source_2428_);
v_es_2433_ = lean_array_fget_borrowed(v_xs_2432_, v_i_2427_);
v___x_2434_ = lean_box(0);
v_source_2435_ = lean_array_fset_exclusive_no_dec(v_xs_2432_, v_i_2427_, v___x_2434_);
v_target_2436_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(v_target_2429_, v_es_2433_);
v___x_2437_ = lean_unsigned_to_nat(1u);
v___x_2438_ = lean_nat_add(v_i_2427_, v___x_2437_);
lean_dec(v_i_2427_);
v_i_2427_ = v___x_2438_;
v_source_2428_ = v_source_2435_;
v_target_2429_ = v_target_2436_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(lean_object* v_data_2440_){
_start:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; lean_object* v_nbuckets_2443_; lean_object* v___x_2444_; lean_object* v___x_2445_; lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2441_ = lean_array_get_size(v_data_2440_);
v___x_2442_ = lean_unsigned_to_nat(2u);
v_nbuckets_2443_ = lean_nat_mul(v___x_2441_, v___x_2442_);
v___x_2444_ = lean_unsigned_to_nat(0u);
v___x_2445_ = lean_box(0);
v___x_2446_ = lean_mk_array(v_nbuckets_2443_, v___x_2445_);
v___x_2447_ = lean_array_propagate_mark(v_data_2440_, v___x_2446_);
v___x_2448_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(v___x_2444_, v_data_2440_, v___x_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(lean_object* v_m_2449_, lean_object* v_a_2450_, lean_object* v_b_2451_){
_start:
{
lean_object* v_size_2452_; lean_object* v_buckets_2453_; lean_object* v___x_2454_; uint64_t v___x_2455_; uint64_t v___x_2456_; uint64_t v___x_2457_; uint64_t v___x_2458_; uint64_t v_fold_2459_; uint64_t v___x_2460_; uint64_t v___x_2461_; uint64_t v___x_2462_; size_t v___x_2463_; size_t v___x_2464_; size_t v___x_2465_; size_t v___x_2466_; size_t v___x_2467_; lean_object* v_bkt_2468_; uint8_t v___x_2469_; 
v_size_2452_ = lean_ctor_get(v_m_2449_, 0);
v_buckets_2453_ = lean_ctor_get(v_m_2449_, 1);
v___x_2454_ = lean_array_get_size(v_buckets_2453_);
v___x_2455_ = 7ULL;
v___x_2456_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2455_, v_a_2450_);
v___x_2457_ = 32ULL;
v___x_2458_ = lean_uint64_shift_right(v___x_2456_, v___x_2457_);
v_fold_2459_ = lean_uint64_xor(v___x_2456_, v___x_2458_);
v___x_2460_ = 16ULL;
v___x_2461_ = lean_uint64_shift_right(v_fold_2459_, v___x_2460_);
v___x_2462_ = lean_uint64_xor(v_fold_2459_, v___x_2461_);
v___x_2463_ = lean_uint64_to_usize(v___x_2462_);
v___x_2464_ = lean_usize_of_nat(v___x_2454_);
v___x_2465_ = ((size_t)1ULL);
v___x_2466_ = lean_usize_sub(v___x_2464_, v___x_2465_);
v___x_2467_ = lean_usize_land(v___x_2463_, v___x_2466_);
v_bkt_2468_ = lean_array_uget_borrowed(v_buckets_2453_, v___x_2467_);
v___x_2469_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2450_, v_bkt_2468_);
if (v___x_2469_ == 0)
{
lean_object* v___x_2471_; uint8_t v_isShared_2472_; uint8_t v_isSharedCheck_2490_; 
lean_inc_ref(v_buckets_2453_);
lean_inc(v_size_2452_);
v_isSharedCheck_2490_ = !lean_is_exclusive(v_m_2449_);
if (v_isSharedCheck_2490_ == 0)
{
lean_object* v_unused_2491_; lean_object* v_unused_2492_; 
v_unused_2491_ = lean_ctor_get(v_m_2449_, 1);
lean_dec(v_unused_2491_);
v_unused_2492_ = lean_ctor_get(v_m_2449_, 0);
lean_dec(v_unused_2492_);
v___x_2471_ = v_m_2449_;
v_isShared_2472_ = v_isSharedCheck_2490_;
goto v_resetjp_2470_;
}
else
{
lean_dec(v_m_2449_);
v___x_2471_ = lean_box(0);
v_isShared_2472_ = v_isSharedCheck_2490_;
goto v_resetjp_2470_;
}
v_resetjp_2470_:
{
lean_object* v___x_2473_; lean_object* v_size_x27_2474_; lean_object* v___x_2475_; lean_object* v_buckets_x27_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; uint8_t v___x_2482_; 
v___x_2473_ = lean_unsigned_to_nat(1u);
v_size_x27_2474_ = lean_nat_add(v_size_2452_, v___x_2473_);
lean_dec(v_size_2452_);
lean_inc(v_bkt_2468_);
v___x_2475_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2475_, 0, v_a_2450_);
lean_ctor_set(v___x_2475_, 1, v_b_2451_);
lean_ctor_set(v___x_2475_, 2, v_bkt_2468_);
v_buckets_x27_2476_ = lean_array_uset(v_buckets_2453_, v___x_2467_, v___x_2475_);
v___x_2477_ = lean_unsigned_to_nat(4u);
v___x_2478_ = lean_nat_mul(v_size_x27_2474_, v___x_2477_);
v___x_2479_ = lean_unsigned_to_nat(3u);
v___x_2480_ = lean_nat_div(v___x_2478_, v___x_2479_);
lean_dec(v___x_2478_);
v___x_2481_ = lean_array_get_size(v_buckets_x27_2476_);
v___x_2482_ = lean_nat_dec_le(v___x_2480_, v___x_2481_);
lean_dec(v___x_2480_);
if (v___x_2482_ == 0)
{
lean_object* v_val_2483_; lean_object* v___x_2485_; 
v_val_2483_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_buckets_x27_2476_);
if (v_isShared_2472_ == 0)
{
lean_ctor_set(v___x_2471_, 1, v_val_2483_);
lean_ctor_set(v___x_2471_, 0, v_size_x27_2474_);
v___x_2485_ = v___x_2471_;
goto v_reusejp_2484_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v_size_x27_2474_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v_val_2483_);
v___x_2485_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2484_;
}
v_reusejp_2484_:
{
return v___x_2485_;
}
}
else
{
lean_object* v___x_2488_; 
if (v_isShared_2472_ == 0)
{
lean_ctor_set(v___x_2471_, 1, v_buckets_x27_2476_);
lean_ctor_set(v___x_2471_, 0, v_size_x27_2474_);
v___x_2488_ = v___x_2471_;
goto v_reusejp_2487_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v_size_x27_2474_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v_buckets_x27_2476_);
v___x_2488_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2487_;
}
v_reusejp_2487_:
{
return v___x_2488_;
}
}
}
}
else
{
lean_dec(v_b_2451_);
lean_dec(v_a_2450_);
return v_m_2449_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(lean_object* v_a_2493_, lean_object* v_b_2494_, lean_object* v_x_2495_){
_start:
{
if (!lean_is_scalar(v_x_2495_))
{
lean_object* v_key_2496_; lean_object* v_value_2497_; lean_object* v_tail_2498_; lean_object* v___x_2500_; uint8_t v_isShared_2501_; uint8_t v_isSharedCheck_2510_; 
v_key_2496_ = lean_ctor_get(v_x_2495_, 0);
v_value_2497_ = lean_ctor_get(v_x_2495_, 1);
v_tail_2498_ = lean_ctor_get(v_x_2495_, 2);
v_isSharedCheck_2510_ = !lean_is_exclusive(v_x_2495_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2500_ = v_x_2495_;
v_isShared_2501_ = v_isSharedCheck_2510_;
goto v_resetjp_2499_;
}
else
{
lean_inc(v_tail_2498_);
lean_inc(v_value_2497_);
lean_inc(v_key_2496_);
lean_dec(v_x_2495_);
v___x_2500_ = lean_box(0);
v_isShared_2501_ = v_isSharedCheck_2510_;
goto v_resetjp_2499_;
}
v_resetjp_2499_:
{
uint8_t v___x_2502_; 
v___x_2502_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2496_, v_a_2493_);
if (v___x_2502_ == 0)
{
lean_object* v___x_2503_; lean_object* v___x_2505_; 
v___x_2503_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2493_, v_b_2494_, v_tail_2498_);
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 2, v___x_2503_);
v___x_2505_ = v___x_2500_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2506_; 
v_reuseFailAlloc_2506_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2506_, 0, v_key_2496_);
lean_ctor_set(v_reuseFailAlloc_2506_, 1, v_value_2497_);
lean_ctor_set(v_reuseFailAlloc_2506_, 2, v___x_2503_);
v___x_2505_ = v_reuseFailAlloc_2506_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
return v___x_2505_;
}
}
else
{
lean_object* v___x_2508_; 
lean_dec(v_value_2497_);
lean_dec(v_key_2496_);
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 1, v_b_2494_);
lean_ctor_set(v___x_2500_, 0, v_a_2493_);
v___x_2508_ = v___x_2500_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_a_2493_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_b_2494_);
lean_ctor_set(v_reuseFailAlloc_2509_, 2, v_tail_2498_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
return v___x_2508_;
}
}
}
}
else
{
lean_dec(v_b_2494_);
lean_dec(v_a_2493_);
return v_x_2495_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(lean_object* v_m_2511_, lean_object* v_a_2512_, lean_object* v_b_2513_){
_start:
{
lean_object* v_size_2514_; lean_object* v_buckets_2515_; lean_object* v___x_2517_; uint8_t v_isShared_2518_; uint8_t v_isSharedCheck_2559_; 
v_size_2514_ = lean_ctor_get(v_m_2511_, 0);
v_buckets_2515_ = lean_ctor_get(v_m_2511_, 1);
v_isSharedCheck_2559_ = !lean_is_exclusive(v_m_2511_);
if (v_isSharedCheck_2559_ == 0)
{
v___x_2517_ = v_m_2511_;
v_isShared_2518_ = v_isSharedCheck_2559_;
goto v_resetjp_2516_;
}
else
{
lean_inc(v_buckets_2515_);
lean_inc(v_size_2514_);
lean_dec(v_m_2511_);
v___x_2517_ = lean_box(0);
v_isShared_2518_ = v_isSharedCheck_2559_;
goto v_resetjp_2516_;
}
v_resetjp_2516_:
{
lean_object* v___x_2519_; uint64_t v___x_2520_; uint64_t v___x_2521_; uint64_t v___x_2522_; uint64_t v___x_2523_; uint64_t v_fold_2524_; uint64_t v___x_2525_; uint64_t v___x_2526_; uint64_t v___x_2527_; size_t v___x_2528_; size_t v___x_2529_; size_t v___x_2530_; size_t v___x_2531_; size_t v___x_2532_; lean_object* v_bkt_2533_; uint8_t v___x_2534_; 
v___x_2519_ = lean_array_get_size(v_buckets_2515_);
v___x_2520_ = 7ULL;
v___x_2521_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2520_, v_a_2512_);
v___x_2522_ = 32ULL;
v___x_2523_ = lean_uint64_shift_right(v___x_2521_, v___x_2522_);
v_fold_2524_ = lean_uint64_xor(v___x_2521_, v___x_2523_);
v___x_2525_ = 16ULL;
v___x_2526_ = lean_uint64_shift_right(v_fold_2524_, v___x_2525_);
v___x_2527_ = lean_uint64_xor(v_fold_2524_, v___x_2526_);
v___x_2528_ = lean_uint64_to_usize(v___x_2527_);
v___x_2529_ = lean_usize_of_nat(v___x_2519_);
v___x_2530_ = ((size_t)1ULL);
v___x_2531_ = lean_usize_sub(v___x_2529_, v___x_2530_);
v___x_2532_ = lean_usize_land(v___x_2528_, v___x_2531_);
v_bkt_2533_ = lean_array_uget_borrowed(v_buckets_2515_, v___x_2532_);
v___x_2534_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2512_, v_bkt_2533_);
if (v___x_2534_ == 0)
{
lean_object* v___x_2535_; lean_object* v_size_x27_2536_; lean_object* v___x_2537_; lean_object* v_buckets_x27_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; uint8_t v___x_2544_; 
v___x_2535_ = lean_unsigned_to_nat(1u);
v_size_x27_2536_ = lean_nat_add(v_size_2514_, v___x_2535_);
lean_dec(v_size_2514_);
lean_inc(v_bkt_2533_);
v___x_2537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2537_, 0, v_a_2512_);
lean_ctor_set(v___x_2537_, 1, v_b_2513_);
lean_ctor_set(v___x_2537_, 2, v_bkt_2533_);
v_buckets_x27_2538_ = lean_array_uset(v_buckets_2515_, v___x_2532_, v___x_2537_);
v___x_2539_ = lean_unsigned_to_nat(4u);
v___x_2540_ = lean_nat_mul(v_size_x27_2536_, v___x_2539_);
v___x_2541_ = lean_unsigned_to_nat(3u);
v___x_2542_ = lean_nat_div(v___x_2540_, v___x_2541_);
lean_dec(v___x_2540_);
v___x_2543_ = lean_array_get_size(v_buckets_x27_2538_);
v___x_2544_ = lean_nat_dec_le(v___x_2542_, v___x_2543_);
lean_dec(v___x_2542_);
if (v___x_2544_ == 0)
{
lean_object* v_val_2545_; lean_object* v___x_2547_; 
v_val_2545_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_buckets_x27_2538_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 1, v_val_2545_);
lean_ctor_set(v___x_2517_, 0, v_size_x27_2536_);
v___x_2547_ = v___x_2517_;
goto v_reusejp_2546_;
}
else
{
lean_object* v_reuseFailAlloc_2548_; 
v_reuseFailAlloc_2548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2548_, 0, v_size_x27_2536_);
lean_ctor_set(v_reuseFailAlloc_2548_, 1, v_val_2545_);
v___x_2547_ = v_reuseFailAlloc_2548_;
goto v_reusejp_2546_;
}
v_reusejp_2546_:
{
return v___x_2547_;
}
}
else
{
lean_object* v___x_2550_; 
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 1, v_buckets_x27_2538_);
lean_ctor_set(v___x_2517_, 0, v_size_x27_2536_);
v___x_2550_ = v___x_2517_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2551_; 
v_reuseFailAlloc_2551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2551_, 0, v_size_x27_2536_);
lean_ctor_set(v_reuseFailAlloc_2551_, 1, v_buckets_x27_2538_);
v___x_2550_ = v_reuseFailAlloc_2551_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
return v___x_2550_;
}
}
}
else
{
lean_object* v___x_2552_; lean_object* v_buckets_x27_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2557_; 
lean_inc(v_bkt_2533_);
v___x_2552_ = lean_box(0);
v_buckets_x27_2553_ = lean_array_uset(v_buckets_2515_, v___x_2532_, v___x_2552_);
v___x_2554_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2512_, v_b_2513_, v_bkt_2533_);
v___x_2555_ = lean_array_uset(v_buckets_x27_2553_, v___x_2532_, v___x_2554_);
if (v_isShared_2518_ == 0)
{
lean_ctor_set(v___x_2517_, 1, v___x_2555_);
v___x_2557_ = v___x_2517_;
goto v_reusejp_2556_;
}
else
{
lean_object* v_reuseFailAlloc_2558_; 
v_reuseFailAlloc_2558_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2558_, 0, v_size_2514_);
lean_ctor_set(v_reuseFailAlloc_2558_, 1, v___x_2555_);
v___x_2557_ = v_reuseFailAlloc_2558_;
goto v_reusejp_2556_;
}
v_reusejp_2556_:
{
return v___x_2557_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(lean_object* v_p_2560_, lean_object* v_x_2561_){
_start:
{
lean_object* v_coeffs_2562_; lean_object* v_constraint_2563_; lean_object* v_justification_2564_; uint8_t v___x_2565_; 
v_coeffs_2562_ = lean_ctor_get(v_x_2561_, 0);
lean_inc(v_coeffs_2562_);
v_constraint_2563_ = lean_ctor_get(v_x_2561_, 1);
lean_inc_ref(v_constraint_2563_);
v_justification_2564_ = lean_ctor_get(v_x_2561_, 2);
v___x_2565_ = l_Lean_Omega_Constraint_isImpossible(v_constraint_2563_);
if (v___x_2565_ == 0)
{
lean_object* v_assumptions_2566_; lean_object* v_numVars_2567_; lean_object* v_constraints_2568_; lean_object* v_equalities_2569_; lean_object* v_eliminations_2570_; uint8_t v_possible_2571_; lean_object* v_proveFalse_x3f_2572_; lean_object* v_explanation_x3f_2573_; lean_object* v___x_2575_; uint8_t v_isShared_2576_; uint8_t v_isSharedCheck_2591_; 
v_assumptions_2566_ = lean_ctor_get(v_p_2560_, 0);
v_numVars_2567_ = lean_ctor_get(v_p_2560_, 1);
v_constraints_2568_ = lean_ctor_get(v_p_2560_, 2);
v_equalities_2569_ = lean_ctor_get(v_p_2560_, 3);
v_eliminations_2570_ = lean_ctor_get(v_p_2560_, 4);
v_possible_2571_ = lean_ctor_get_uint8(v_p_2560_, sizeof(void*)*7);
v_proveFalse_x3f_2572_ = lean_ctor_get(v_p_2560_, 5);
v_explanation_x3f_2573_ = lean_ctor_get(v_p_2560_, 6);
v_isSharedCheck_2591_ = !lean_is_exclusive(v_p_2560_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2575_ = v_p_2560_;
v_isShared_2576_ = v_isSharedCheck_2591_;
goto v_resetjp_2574_;
}
else
{
lean_inc(v_explanation_x3f_2573_);
lean_inc(v_proveFalse_x3f_2572_);
lean_inc(v_eliminations_2570_);
lean_inc(v_equalities_2569_);
lean_inc(v_constraints_2568_);
lean_inc(v_numVars_2567_);
lean_inc(v_assumptions_2566_);
lean_dec(v_p_2560_);
v___x_2575_ = lean_box(0);
v_isShared_2576_ = v_isSharedCheck_2591_;
goto v_resetjp_2574_;
}
v_resetjp_2574_:
{
lean_object* v___y_2578_; lean_object* v___x_2589_; uint8_t v___x_2590_; 
v___x_2589_ = l_List_lengthTR___redArg(v_coeffs_2562_);
v___x_2590_ = lean_nat_dec_le(v_numVars_2567_, v___x_2589_);
if (v___x_2590_ == 0)
{
lean_dec(v___x_2589_);
v___y_2578_ = v_numVars_2567_;
goto v___jp_2577_;
}
else
{
lean_dec(v_numVars_2567_);
v___y_2578_ = v___x_2589_;
goto v___jp_2577_;
}
v___jp_2577_:
{
lean_object* v___x_2579_; uint8_t v___x_2580_; 
lean_inc(v_coeffs_2562_);
v___x_2579_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(v_constraints_2568_, v_coeffs_2562_, v_x_2561_);
v___x_2580_ = l_Lean_Omega_Constraint_isExact(v_constraint_2563_);
lean_dec_ref(v_constraint_2563_);
if (v___x_2580_ == 0)
{
lean_object* v___x_2582_; 
lean_dec(v_coeffs_2562_);
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 2, v___x_2579_);
lean_ctor_set(v___x_2575_, 1, v___y_2578_);
v___x_2582_ = v___x_2575_;
goto v_reusejp_2581_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v_assumptions_2566_);
lean_ctor_set(v_reuseFailAlloc_2583_, 1, v___y_2578_);
lean_ctor_set(v_reuseFailAlloc_2583_, 2, v___x_2579_);
lean_ctor_set(v_reuseFailAlloc_2583_, 3, v_equalities_2569_);
lean_ctor_set(v_reuseFailAlloc_2583_, 4, v_eliminations_2570_);
lean_ctor_set(v_reuseFailAlloc_2583_, 5, v_proveFalse_x3f_2572_);
lean_ctor_set(v_reuseFailAlloc_2583_, 6, v_explanation_x3f_2573_);
lean_ctor_set_uint8(v_reuseFailAlloc_2583_, sizeof(void*)*7, v_possible_2571_);
v___x_2582_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2581_;
}
v_reusejp_2581_:
{
return v___x_2582_;
}
}
else
{
lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2587_; 
v___x_2584_ = lean_box(0);
v___x_2585_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(v_equalities_2569_, v_coeffs_2562_, v___x_2584_);
if (v_isShared_2576_ == 0)
{
lean_ctor_set(v___x_2575_, 3, v___x_2585_);
lean_ctor_set(v___x_2575_, 2, v___x_2579_);
lean_ctor_set(v___x_2575_, 1, v___y_2578_);
v___x_2587_ = v___x_2575_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2588_; 
v_reuseFailAlloc_2588_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2588_, 0, v_assumptions_2566_);
lean_ctor_set(v_reuseFailAlloc_2588_, 1, v___y_2578_);
lean_ctor_set(v_reuseFailAlloc_2588_, 2, v___x_2579_);
lean_ctor_set(v_reuseFailAlloc_2588_, 3, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2588_, 4, v_eliminations_2570_);
lean_ctor_set(v_reuseFailAlloc_2588_, 5, v_proveFalse_x3f_2572_);
lean_ctor_set(v_reuseFailAlloc_2588_, 6, v_explanation_x3f_2573_);
lean_ctor_set_uint8(v_reuseFailAlloc_2588_, sizeof(void*)*7, v_possible_2571_);
v___x_2587_ = v_reuseFailAlloc_2588_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
return v___x_2587_;
}
}
}
}
}
else
{
lean_object* v_assumptions_2592_; lean_object* v_numVars_2593_; lean_object* v_constraints_2594_; lean_object* v_equalities_2595_; lean_object* v_eliminations_2596_; lean_object* v___x_2598_; uint8_t v_isShared_2599_; uint8_t v_isSharedCheck_2608_; 
lean_inc_ref(v_justification_2564_);
lean_dec_ref(v_x_2561_);
v_assumptions_2592_ = lean_ctor_get(v_p_2560_, 0);
v_numVars_2593_ = lean_ctor_get(v_p_2560_, 1);
v_constraints_2594_ = lean_ctor_get(v_p_2560_, 2);
v_equalities_2595_ = lean_ctor_get(v_p_2560_, 3);
v_eliminations_2596_ = lean_ctor_get(v_p_2560_, 4);
v_isSharedCheck_2608_ = !lean_is_exclusive(v_p_2560_);
if (v_isSharedCheck_2608_ == 0)
{
lean_object* v_unused_2609_; lean_object* v_unused_2610_; 
v_unused_2609_ = lean_ctor_get(v_p_2560_, 6);
lean_dec(v_unused_2609_);
v_unused_2610_ = lean_ctor_get(v_p_2560_, 5);
lean_dec(v_unused_2610_);
v___x_2598_ = v_p_2560_;
v_isShared_2599_ = v_isSharedCheck_2608_;
goto v_resetjp_2597_;
}
else
{
lean_inc(v_eliminations_2596_);
lean_inc(v_equalities_2595_);
lean_inc(v_constraints_2594_);
lean_inc(v_numVars_2593_);
lean_inc(v_assumptions_2592_);
lean_dec(v_p_2560_);
v___x_2598_ = lean_box(0);
v_isShared_2599_ = v_isSharedCheck_2608_;
goto v_resetjp_2597_;
}
v_resetjp_2597_:
{
lean_object* v___f_2600_; uint8_t v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2606_; 
lean_inc_ref(v_justification_2564_);
lean_inc(v_coeffs_2562_);
lean_inc_ref(v_constraint_2563_);
v___f_2600_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_insertConstraint___lam__0), 4, 3);
lean_closure_set(v___f_2600_, 0, v_constraint_2563_);
lean_closure_set(v___f_2600_, 1, v_coeffs_2562_);
lean_closure_set(v___f_2600_, 2, v_justification_2564_);
v___x_2601_ = 0;
lean_inc_ref(v_assumptions_2592_);
v___x_2602_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___boxed), 14, 4);
lean_closure_set(v___x_2602_, 0, v_constraint_2563_);
lean_closure_set(v___x_2602_, 1, v_coeffs_2562_);
lean_closure_set(v___x_2602_, 2, v_justification_2564_);
lean_closure_set(v___x_2602_, 3, v_assumptions_2592_);
v___x_2603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2603_, 0, v___x_2602_);
v___x_2604_ = lean_mk_thunk(v___f_2600_);
if (v_isShared_2599_ == 0)
{
lean_ctor_set(v___x_2598_, 6, v___x_2604_);
lean_ctor_set(v___x_2598_, 5, v___x_2603_);
v___x_2606_ = v___x_2598_;
goto v_reusejp_2605_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v_assumptions_2592_);
lean_ctor_set(v_reuseFailAlloc_2607_, 1, v_numVars_2593_);
lean_ctor_set(v_reuseFailAlloc_2607_, 2, v_constraints_2594_);
lean_ctor_set(v_reuseFailAlloc_2607_, 3, v_equalities_2595_);
lean_ctor_set(v_reuseFailAlloc_2607_, 4, v_eliminations_2596_);
lean_ctor_set(v_reuseFailAlloc_2607_, 5, v___x_2603_);
lean_ctor_set(v_reuseFailAlloc_2607_, 6, v___x_2604_);
v___x_2606_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2605_;
}
v_reusejp_2605_:
{
lean_ctor_set_uint8(v___x_2606_, sizeof(void*)*7, v___x_2601_);
return v___x_2606_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0(lean_object* v_00_u03b2_2611_, lean_object* v_m_2612_, lean_object* v_a_2613_, lean_object* v_b_2614_){
_start:
{
lean_object* v___x_2615_; 
v___x_2615_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0___redArg(v_m_2612_, v_a_2613_, v_b_2614_);
return v___x_2615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1(lean_object* v_00_u03b2_2616_, lean_object* v_m_2617_, lean_object* v_a_2618_, lean_object* v_b_2619_){
_start:
{
lean_object* v___x_2620_; 
v___x_2620_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__1___redArg(v_m_2617_, v_a_2618_, v_b_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1(lean_object* v_00_u03b2_2621_, lean_object* v_a_2622_, lean_object* v_x_2623_){
_start:
{
uint8_t v___x_2624_; 
v___x_2624_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___redArg(v_a_2622_, v_x_2623_);
return v___x_2624_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2625_, lean_object* v_a_2626_, lean_object* v_x_2627_){
_start:
{
uint8_t v_res_2628_; lean_object* v_r_2629_; 
v_res_2628_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__1(v_00_u03b2_2625_, v_a_2626_, v_x_2627_);
lean_dec(v_x_2627_);
lean_dec(v_a_2626_);
v_r_2629_ = lean_box(v_res_2628_);
return v_r_2629_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2(lean_object* v_00_u03b2_2630_, lean_object* v_data_2631_){
_start:
{
lean_object* v___x_2632_; 
v___x_2632_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2___redArg(v_data_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3(lean_object* v_00_u03b2_2633_, lean_object* v_a_2634_, lean_object* v_b_2635_, lean_object* v_x_2636_){
_start:
{
lean_object* v___x_2637_; 
v___x_2637_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__3___redArg(v_a_2634_, v_b_2635_, v_x_2636_);
return v___x_2637_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_2638_, lean_object* v_i_2639_, lean_object* v_source_2640_, lean_object* v_target_2641_){
_start:
{
lean_object* v___x_2642_; 
v___x_2642_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3___redArg(v_i_2639_, v_source_2640_, v_target_2641_);
return v___x_2642_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_2643_, lean_object* v_x_2644_, lean_object* v_x_2645_){
_start:
{
lean_object* v___x_2646_; 
v___x_2646_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__2_spec__3_spec__5___redArg(v_x_2644_, v_x_2645_);
return v___x_2646_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(lean_object* v_a_2647_, lean_object* v_x_2648_){
_start:
{
if (!lean_is_scalar(v_x_2648_))
{
lean_object* v_key_2650_; lean_object* v_value_2651_; lean_object* v_tail_2652_; uint8_t v___x_2653_; 
v_key_2650_ = lean_ctor_get(v_x_2648_, 0);
v_value_2651_ = lean_ctor_get(v_x_2648_, 1);
v_tail_2652_ = lean_ctor_get(v_x_2648_, 2);
v___x_2653_ = l_List_beq___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__1(v_key_2650_, v_a_2647_);
if (v___x_2653_ == 0)
{
v_x_2648_ = v_tail_2652_;
goto _start;
}
else
{
lean_object* v___x_2655_; 
lean_inc(v_value_2651_);
v___x_2655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2655_, 0, v_value_2651_);
return v___x_2655_;
}
}
else
{
lean_object* v___x_2649_; 
v___x_2649_ = lean_box(0);
return v___x_2649_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg___boxed(lean_object* v_a_2656_, lean_object* v_x_2657_){
_start:
{
lean_object* v_res_2658_; 
v_res_2658_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2656_, v_x_2657_);
lean_dec(v_x_2657_);
lean_dec(v_a_2656_);
return v_res_2658_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(lean_object* v_m_2659_, lean_object* v_a_2660_){
_start:
{
lean_object* v_buckets_2661_; lean_object* v___x_2662_; uint64_t v___x_2663_; uint64_t v___x_2664_; uint64_t v___x_2665_; uint64_t v___x_2666_; uint64_t v_fold_2667_; uint64_t v___x_2668_; uint64_t v___x_2669_; uint64_t v___x_2670_; size_t v___x_2671_; size_t v___x_2672_; size_t v___x_2673_; size_t v___x_2674_; size_t v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; 
v_buckets_2661_ = lean_ctor_get(v_m_2659_, 1);
v___x_2662_ = lean_array_get_size(v_buckets_2661_);
v___x_2663_ = 7ULL;
v___x_2664_ = l_List_foldl___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_Problem_insertConstraint_spec__0_spec__0(v___x_2663_, v_a_2660_);
v___x_2665_ = 32ULL;
v___x_2666_ = lean_uint64_shift_right(v___x_2664_, v___x_2665_);
v_fold_2667_ = lean_uint64_xor(v___x_2664_, v___x_2666_);
v___x_2668_ = 16ULL;
v___x_2669_ = lean_uint64_shift_right(v_fold_2667_, v___x_2668_);
v___x_2670_ = lean_uint64_xor(v_fold_2667_, v___x_2669_);
v___x_2671_ = lean_uint64_to_usize(v___x_2670_);
v___x_2672_ = lean_usize_of_nat(v___x_2662_);
v___x_2673_ = ((size_t)1ULL);
v___x_2674_ = lean_usize_sub(v___x_2672_, v___x_2673_);
v___x_2675_ = lean_usize_land(v___x_2671_, v___x_2674_);
v___x_2676_ = lean_array_uget_borrowed(v_buckets_2661_, v___x_2675_);
v___x_2677_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2660_, v___x_2676_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg___boxed(lean_object* v_m_2678_, lean_object* v_a_2679_){
_start:
{
lean_object* v_res_2680_; 
v_res_2680_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_m_2678_, v_a_2679_);
lean_dec(v_a_2679_);
lean_dec_ref(v_m_2678_);
return v_res_2680_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addConstraint(lean_object* v_p_2681_, lean_object* v_x_2682_){
_start:
{
uint8_t v_possible_2683_; 
v_possible_2683_ = lean_ctor_get_uint8(v_p_2681_, sizeof(void*)*7);
if (v_possible_2683_ == 0)
{
lean_dec_ref(v_x_2682_);
return v_p_2681_;
}
else
{
lean_object* v_coeffs_2684_; lean_object* v_constraint_2685_; lean_object* v_justification_2686_; lean_object* v_constraints_2687_; lean_object* v___x_2688_; 
v_coeffs_2684_ = lean_ctor_get(v_x_2682_, 0);
v_constraint_2685_ = lean_ctor_get(v_x_2682_, 1);
v_justification_2686_ = lean_ctor_get(v_x_2682_, 2);
v_constraints_2687_ = lean_ctor_get(v_p_2681_, 2);
v___x_2688_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_2687_, v_coeffs_2684_);
if (!lean_is_scalar(v___x_2688_))
{
lean_object* v_val_2693_; lean_object* v_coeffs_2694_; lean_object* v_constraint_2695_; lean_object* v_justification_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2711_; 
v_val_2693_ = lean_ctor_get(v___x_2688_, 0);
lean_inc(v_val_2693_);
lean_dec_ref_known(v___x_2688_, 1);
v_coeffs_2694_ = lean_ctor_get(v_val_2693_, 0);
v_constraint_2695_ = lean_ctor_get(v_val_2693_, 1);
v_justification_2696_ = lean_ctor_get(v_val_2693_, 2);
v_isSharedCheck_2711_ = !lean_is_exclusive(v_val_2693_);
if (v_isSharedCheck_2711_ == 0)
{
v___x_2698_ = v_val_2693_;
v_isShared_2699_ = v_isSharedCheck_2711_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_justification_2696_);
lean_inc(v_constraint_2695_);
lean_inc(v_coeffs_2694_);
lean_dec(v_val_2693_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2711_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2700_; uint8_t v___x_2701_; 
v___x_2700_ = lean_alloc_closure((void*)(l_Int_instDecidableEq___boxed), 2, 0);
lean_inc(v_coeffs_2684_);
v___x_2701_ = l_instDecidableEqList___redArg(v___x_2700_, v_coeffs_2684_, v_coeffs_2694_);
if (v___x_2701_ == 0)
{
lean_del_object(v___x_2698_);
lean_dec_ref(v_justification_2696_);
lean_dec_ref(v_constraint_2695_);
lean_dec_ref(v_x_2682_);
return v_p_2681_;
}
else
{
lean_object* v_r_2702_; uint8_t v___x_2703_; 
lean_inc_ref_n(v_constraint_2695_, 2);
lean_inc_ref(v_constraint_2685_);
v_r_2702_ = l_Lean_Omega_Constraint_combine(v_constraint_2685_, v_constraint_2695_);
lean_inc_ref(v_r_2702_);
v___x_2703_ = l_Lean_Omega_instDecidableEqConstraint_decEq(v_r_2702_, v_constraint_2695_);
if (v___x_2703_ == 0)
{
uint8_t v___x_2704_; 
lean_inc_ref(v_constraint_2685_);
lean_inc_ref(v_r_2702_);
v___x_2704_ = l_Lean_Omega_instDecidableEqConstraint_decEq(v_r_2702_, v_constraint_2685_);
if (v___x_2704_ == 0)
{
lean_object* v___x_2705_; lean_object* v___x_2707_; 
lean_inc_ref(v_justification_2686_);
lean_inc_ref(v_constraint_2685_);
lean_inc_n(v_coeffs_2684_, 2);
lean_dec_ref(v_x_2682_);
v___x_2705_ = lean_alloc_ctor(2, 5, 0);
lean_ctor_set(v___x_2705_, 0, v_constraint_2685_);
lean_ctor_set(v___x_2705_, 1, v_constraint_2695_);
lean_ctor_set(v___x_2705_, 2, v_coeffs_2684_);
lean_ctor_set(v___x_2705_, 3, v_justification_2686_);
lean_ctor_set(v___x_2705_, 4, v_justification_2696_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 2, v___x_2705_);
lean_ctor_set(v___x_2698_, 1, v_r_2702_);
lean_ctor_set(v___x_2698_, 0, v_coeffs_2684_);
v___x_2707_ = v___x_2698_;
goto v_reusejp_2706_;
}
else
{
lean_object* v_reuseFailAlloc_2709_; 
v_reuseFailAlloc_2709_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2709_, 0, v_coeffs_2684_);
lean_ctor_set(v_reuseFailAlloc_2709_, 1, v_r_2702_);
lean_ctor_set(v_reuseFailAlloc_2709_, 2, v___x_2705_);
v___x_2707_ = v_reuseFailAlloc_2709_;
goto v_reusejp_2706_;
}
v_reusejp_2706_:
{
lean_object* v___x_2708_; 
v___x_2708_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2681_, v___x_2707_);
return v___x_2708_;
}
}
else
{
lean_object* v___x_2710_; 
lean_dec_ref(v_r_2702_);
lean_del_object(v___x_2698_);
lean_dec_ref(v_justification_2696_);
lean_dec_ref(v_constraint_2695_);
v___x_2710_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2681_, v_x_2682_);
return v___x_2710_;
}
}
else
{
lean_dec_ref(v_r_2702_);
lean_del_object(v___x_2698_);
lean_dec_ref(v_justification_2696_);
lean_dec_ref(v_constraint_2695_);
lean_dec_ref(v_x_2682_);
return v_p_2681_;
}
}
}
}
else
{
lean_object* v_lowerBound_2689_; 
v_lowerBound_2689_ = lean_ctor_get(v_constraint_2685_, 0);
if (lean_obj_tag(v_lowerBound_2689_) == 0)
{
lean_object* v_upperBound_2690_; 
v_upperBound_2690_ = lean_ctor_get(v_constraint_2685_, 1);
if (lean_obj_tag(v_upperBound_2690_) == 0)
{
lean_dec_ref(v_x_2682_);
return v_p_2681_;
}
else
{
lean_object* v___x_2691_; 
v___x_2691_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2681_, v_x_2682_);
return v___x_2691_;
}
}
else
{
lean_object* v___x_2692_; 
v___x_2692_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_p_2681_, v_x_2682_);
return v___x_2692_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0(lean_object* v_00_u03b2_2712_, lean_object* v_m_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_m_2713_, v_a_2714_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___boxed(lean_object* v_00_u03b2_2716_, lean_object* v_m_2717_, lean_object* v_a_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0(v_00_u03b2_2716_, v_m_2717_, v_a_2718_);
lean_dec(v_a_2718_);
lean_dec_ref(v_m_2717_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0(lean_object* v_00_u03b2_2720_, lean_object* v_a_2721_, lean_object* v_x_2722_){
_start:
{
lean_object* v___x_2723_; 
v___x_2723_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___redArg(v_a_2721_, v_x_2722_);
return v___x_2723_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2724_, lean_object* v_a_2725_, lean_object* v_x_2726_){
_start:
{
lean_object* v_res_2727_; 
v_res_2727_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0_spec__0(v_00_u03b2_2724_, v_a_2725_, v_x_2726_);
lean_dec(v_x_2726_);
lean_dec(v_a_2725_);
return v_res_2727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__0(lean_object* v_x_2728_, lean_object* v_x_2729_){
_start:
{
if (!lean_is_scalar(v_x_2729_))
{
if (!lean_is_scalar(v_x_2728_))
{
lean_object* v_val_2736_; lean_object* v_key_2737_; lean_object* v_tail_2738_; lean_object* v_fst_2739_; lean_object* v_snd_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2761_; 
v_val_2736_ = lean_ctor_get(v_x_2728_, 0);
lean_inc(v_val_2736_);
v_key_2737_ = lean_ctor_get(v_x_2729_, 0);
lean_inc(v_key_2737_);
v_tail_2738_ = lean_ctor_get(v_x_2729_, 2);
lean_inc(v_tail_2738_);
lean_dec_ref_known(v_x_2729_, 3);
v_fst_2739_ = lean_ctor_get(v_val_2736_, 0);
v_snd_2740_ = lean_ctor_get(v_val_2736_, 1);
v_isSharedCheck_2761_ = !lean_is_exclusive(v_val_2736_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2742_ = v_val_2736_;
v_isShared_2743_ = v_isSharedCheck_2761_;
goto v_resetjp_2741_;
}
else
{
lean_inc(v_snd_2740_);
lean_inc(v_fst_2739_);
lean_dec(v_val_2736_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2761_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
lean_object* v___x_2744_; uint8_t v___x_2745_; 
v___x_2744_ = lean_unsigned_to_nat(2u);
v___x_2745_ = lean_nat_dec_le(v___x_2744_, v_snd_2740_);
if (v___x_2745_ == 0)
{
lean_del_object(v___x_2742_);
lean_dec(v_snd_2740_);
lean_dec(v_fst_2739_);
lean_dec(v_key_2737_);
v_x_2729_ = v_tail_2738_;
goto _start;
}
else
{
lean_object* v_m_x27_2747_; uint8_t v___x_2754_; 
lean_inc(v_key_2737_);
v_m_x27_2747_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_key_2737_);
v___x_2754_ = lean_nat_dec_lt(v_m_x27_2747_, v_snd_2740_);
if (v___x_2754_ == 0)
{
uint8_t v___x_2755_; 
v___x_2755_ = lean_nat_dec_eq(v_m_x27_2747_, v_snd_2740_);
lean_dec(v_snd_2740_);
if (v___x_2755_ == 0)
{
lean_dec(v_m_x27_2747_);
lean_del_object(v___x_2742_);
lean_dec(v_fst_2739_);
lean_dec(v_key_2737_);
v_x_2729_ = v_tail_2738_;
goto _start;
}
else
{
lean_object* v___x_2757_; lean_object* v___x_2758_; uint8_t v___x_2759_; 
lean_inc(v_key_2737_);
v___x_2757_ = l_Lean_Elab_Tactic_Omega_List_maxNatAbs(v_key_2737_);
v___x_2758_ = l_Lean_Elab_Tactic_Omega_List_maxNatAbs(v_fst_2739_);
v___x_2759_ = lean_nat_dec_lt(v___x_2757_, v___x_2758_);
lean_dec(v___x_2758_);
lean_dec(v___x_2757_);
if (v___x_2759_ == 0)
{
lean_dec(v_m_x27_2747_);
lean_del_object(v___x_2742_);
lean_dec(v_key_2737_);
v_x_2729_ = v_tail_2738_;
goto _start;
}
else
{
lean_dec_ref_known(v_x_2728_, 1);
goto v___jp_2748_;
}
}
}
else
{
lean_dec(v_snd_2740_);
lean_dec(v_fst_2739_);
lean_dec_ref_known(v_x_2728_, 1);
goto v___jp_2748_;
}
v___jp_2748_:
{
lean_object* v___x_2750_; 
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 1, v_m_x27_2747_);
lean_ctor_set(v___x_2742_, 0, v_key_2737_);
v___x_2750_ = v___x_2742_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v_key_2737_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_m_x27_2747_);
v___x_2750_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
lean_object* v___x_2751_; 
v___x_2751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2751_, 0, v___x_2750_);
v_x_2728_ = v___x_2751_;
v_x_2729_ = v_tail_2738_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_key_2730_; lean_object* v_tail_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
v_key_2730_ = lean_ctor_get(v_x_2729_, 0);
lean_inc_n(v_key_2730_, 2);
v_tail_2731_ = lean_ctor_get(v_x_2729_, 2);
lean_inc(v_tail_2731_);
lean_dec_ref_known(v_x_2729_, 3);
v___x_2732_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_key_2730_);
v___x_2733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2733_, 0, v_key_2730_);
lean_ctor_set(v___x_2733_, 1, v___x_2732_);
v___x_2734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2733_);
v_x_2728_ = v___x_2734_;
v_x_2729_ = v_tail_2731_;
goto _start;
}
}
else
{
return v_x_2728_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(lean_object* v_as_2762_, size_t v_i_2763_, size_t v_stop_2764_, lean_object* v_b_2765_){
_start:
{
uint8_t v___x_2766_; 
v___x_2766_ = lean_usize_dec_eq(v_i_2763_, v_stop_2764_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; lean_object* v___x_2768_; size_t v___x_2769_; size_t v___x_2770_; 
v___x_2767_ = lean_array_uget_borrowed(v_as_2762_, v_i_2763_);
lean_inc(v___x_2767_);
v___x_2768_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__0(v_b_2765_, v___x_2767_);
v___x_2769_ = ((size_t)1ULL);
v___x_2770_ = lean_usize_add(v_i_2763_, v___x_2769_);
v_i_2763_ = v___x_2770_;
v_b_2765_ = v___x_2768_;
goto _start;
}
else
{
return v_b_2765_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1___boxed(lean_object* v_as_2772_, lean_object* v_i_2773_, lean_object* v_stop_2774_, lean_object* v_b_2775_){
_start:
{
size_t v_i_boxed_2776_; size_t v_stop_boxed_2777_; lean_object* v_res_2778_; 
v_i_boxed_2776_ = lean_unbox_usize(v_i_2773_);
lean_dec(v_i_2773_);
v_stop_boxed_2777_ = lean_unbox_usize(v_stop_2774_);
lean_dec(v_stop_2774_);
v_res_2778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(v_as_2772_, v_i_boxed_2776_, v_stop_boxed_2777_, v_b_2775_);
lean_dec_ref(v_as_2772_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality(lean_object* v_p_2779_){
_start:
{
lean_object* v_equalities_2780_; lean_object* v_buckets_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; lean_object* v___x_2784_; uint8_t v___x_2785_; 
v_equalities_2780_ = lean_ctor_get(v_p_2779_, 3);
v_buckets_2781_ = lean_ctor_get(v_equalities_2780_, 1);
v___x_2782_ = lean_box(0);
v___x_2783_ = lean_unsigned_to_nat(0u);
v___x_2784_ = lean_array_get_size(v_buckets_2781_);
v___x_2785_ = lean_nat_dec_lt(v___x_2783_, v___x_2784_);
if (v___x_2785_ == 0)
{
return v___x_2782_;
}
else
{
size_t v___x_2786_; size_t v___x_2787_; lean_object* v___x_2788_; 
v___x_2786_ = ((size_t)0ULL);
v___x_2787_ = lean_usize_of_nat(v___x_2784_);
v___x_2788_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_selectEquality_spec__1(v_buckets_2781_, v___x_2786_, v___x_2787_, v___x_2782_);
return v___x_2788_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_selectEquality___boxed(lean_object* v_p_2789_){
_start:
{
lean_object* v_res_2790_; 
v_res_2790_ = l_Lean_Elab_Tactic_Omega_Problem_selectEquality(v_p_2789_);
lean_dec_ref(v_p_2789_);
return v_res_2790_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2791_ = lean_unsigned_to_nat(1u);
v___x_2792_ = lean_nat_to_int(v___x_2791_);
return v___x_2792_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; 
v___x_2793_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2794_ = lean_int_neg(v___x_2793_);
return v___x_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(lean_object* v_as_2795_, size_t v_i_2796_, size_t v_stop_2797_, lean_object* v_b_2798_){
_start:
{
uint8_t v___x_2799_; 
v___x_2799_ = lean_usize_dec_eq(v_i_2796_, v_stop_2797_);
if (v___x_2799_ == 0)
{
size_t v___x_2800_; size_t v___x_2801_; lean_object* v___x_2802_; lean_object* v_snd_2803_; lean_object* v_fst_2804_; lean_object* v_fst_2805_; lean_object* v_snd_2806_; lean_object* v_coeffs_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; uint8_t v___x_2810_; 
v___x_2800_ = ((size_t)1ULL);
v___x_2801_ = lean_usize_sub(v_i_2796_, v___x_2800_);
v___x_2802_ = lean_array_uget_borrowed(v_as_2795_, v___x_2801_);
v_snd_2803_ = lean_ctor_get(v___x_2802_, 1);
v_fst_2804_ = lean_ctor_get(v___x_2802_, 0);
v_fst_2805_ = lean_ctor_get(v_snd_2803_, 0);
v_snd_2806_ = lean_ctor_get(v_snd_2803_, 1);
v_coeffs_2807_ = lean_ctor_get(v_b_2798_, 0);
lean_inc(v_fst_2805_);
v___x_2808_ = l_Lean_Omega_IntList_get(v_coeffs_2807_, v_fst_2805_);
v___x_2809_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2810_ = lean_int_dec_eq(v___x_2808_, v___x_2809_);
if (v___x_2810_ == 0)
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; 
v___x_2811_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2812_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1);
v___x_2813_ = lean_int_mul(v___x_2812_, v_snd_2806_);
v___x_2814_ = lean_int_mul(v___x_2813_, v___x_2808_);
lean_dec(v___x_2808_);
lean_dec(v___x_2813_);
lean_inc(v_fst_2804_);
v___x_2815_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v___x_2814_, v_fst_2804_, v___x_2811_, v_b_2798_);
v_i_2796_ = v___x_2801_;
v_b_2798_ = v___x_2815_;
goto _start;
}
else
{
lean_dec(v___x_2808_);
v_i_2796_ = v___x_2801_;
goto _start;
}
}
else
{
return v_b_2798_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___boxed(lean_object* v_as_2818_, lean_object* v_i_2819_, lean_object* v_stop_2820_, lean_object* v_b_2821_){
_start:
{
size_t v_i_boxed_2822_; size_t v_stop_boxed_2823_; lean_object* v_res_2824_; 
v_i_boxed_2822_ = lean_unbox_usize(v_i_2819_);
lean_dec(v_i_2819_);
v_stop_boxed_2823_ = lean_unbox_usize(v_stop_2820_);
lean_dec(v_stop_2820_);
v_res_2824_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(v_as_2818_, v_i_boxed_2822_, v_stop_boxed_2823_, v_b_2821_);
lean_dec_ref(v_as_2818_);
return v_res_2824_;
}
}
LEAN_EXPORT lean_object* l_List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0(lean_object* v_init_2825_, lean_object* v_l_2826_){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; lean_object* v___x_2829_; uint8_t v___x_2830_; 
v___x_2827_ = lean_array_mk(v_l_2826_);
v___x_2828_ = lean_array_get_size(v___x_2827_);
v___x_2829_ = lean_unsigned_to_nat(0u);
v___x_2830_ = lean_nat_dec_lt(v___x_2829_, v___x_2828_);
if (v___x_2830_ == 0)
{
lean_dec_ref(v___x_2827_);
return v_init_2825_;
}
else
{
size_t v___x_2831_; size_t v___x_2832_; lean_object* v___x_2833_; 
v___x_2831_ = lean_usize_of_nat(v___x_2828_);
v___x_2832_ = ((size_t)0ULL);
v___x_2833_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0(v___x_2827_, v___x_2831_, v___x_2832_, v_init_2825_);
lean_dec_ref(v___x_2827_);
return v___x_2833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(lean_object* v_p_2834_, lean_object* v_f_2835_){
_start:
{
lean_object* v_eliminations_2836_; lean_object* v___x_2837_; 
v_eliminations_2836_ = lean_ctor_get(v_p_2834_, 4);
lean_inc(v_eliminations_2836_);
lean_dec_ref(v_p_2834_);
v___x_2837_ = l_List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0(v_f_2835_, v_eliminations_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___lam__0(lean_object* v_x_2838_){
_start:
{
lean_object* v___x_2839_; 
v___x_2839_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
return v___x_2839_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(lean_object* v___y_2840_, lean_object* v_sign_2841_, lean_object* v_val_2842_, lean_object* v_x_2843_, lean_object* v_x_2844_){
_start:
{
if (!lean_is_scalar(v_x_2844_))
{
lean_object* v_key_2845_; lean_object* v_value_2846_; lean_object* v_tail_2847_; lean_object* v___x_2848_; lean_object* v___x_2849_; uint8_t v___x_2850_; 
v_key_2845_ = lean_ctor_get(v_x_2844_, 0);
lean_inc(v_key_2845_);
v_value_2846_ = lean_ctor_get(v_x_2844_, 1);
lean_inc(v_value_2846_);
v_tail_2847_ = lean_ctor_get(v_x_2844_, 2);
lean_inc(v_tail_2847_);
lean_dec_ref_known(v_x_2844_, 3);
lean_inc(v___y_2840_);
v___x_2848_ = l_Lean_Omega_IntList_get(v_key_2845_, v___y_2840_);
lean_dec(v_key_2845_);
v___x_2849_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_2850_ = lean_int_dec_eq(v___x_2848_, v___x_2849_);
if (v___x_2850_ == 0)
{
lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v_k_2854_; lean_object* v___x_2855_; lean_object* v___x_2856_; lean_object* v___x_2857_; 
v___x_2851_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__0);
v___x_2852_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00Lean_Elab_Tactic_Omega_Problem_replayEliminations_spec__0_spec__0___closed__1);
v___x_2853_ = lean_int_mul(v___x_2852_, v_sign_2841_);
v_k_2854_ = lean_int_mul(v___x_2853_, v___x_2848_);
lean_dec(v___x_2848_);
lean_dec(v___x_2853_);
lean_inc_ref(v_val_2842_);
v___x_2855_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v_k_2854_, v_val_2842_, v___x_2851_, v_value_2846_);
v___x_2856_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v___x_2855_);
v___x_2857_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_x_2843_, v___x_2856_);
v_x_2843_ = v___x_2857_;
v_x_2844_ = v_tail_2847_;
goto _start;
}
else
{
lean_object* v___x_2859_; 
lean_dec(v___x_2848_);
v___x_2859_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_x_2843_, v_value_2846_);
v_x_2843_ = v___x_2859_;
v_x_2844_ = v_tail_2847_;
goto _start;
}
}
else
{
lean_dec_ref(v_val_2842_);
lean_dec(v___y_2840_);
return v_x_2843_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0___boxed(lean_object* v___y_2861_, lean_object* v_sign_2862_, lean_object* v_val_2863_, lean_object* v_x_2864_, lean_object* v_x_2865_){
_start:
{
lean_object* v_res_2866_; 
v_res_2866_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(v___y_2861_, v_sign_2862_, v_val_2863_, v_x_2864_, v_x_2865_);
lean_dec(v_sign_2862_);
return v_res_2866_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(lean_object* v___y_2867_, lean_object* v_sign_2868_, lean_object* v_val_2869_, lean_object* v_as_2870_, size_t v_i_2871_, size_t v_stop_2872_, lean_object* v_b_2873_){
_start:
{
uint8_t v___x_2874_; 
v___x_2874_ = lean_usize_dec_eq(v_i_2871_, v_stop_2872_);
if (v___x_2874_ == 0)
{
lean_object* v___x_2875_; lean_object* v___x_2876_; size_t v___x_2877_; size_t v___x_2878_; 
v___x_2875_ = lean_array_uget_borrowed(v_as_2870_, v_i_2871_);
lean_inc(v___x_2875_);
lean_inc_ref(v_val_2869_);
lean_inc(v___y_2867_);
v___x_2876_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__0(v___y_2867_, v_sign_2868_, v_val_2869_, v_b_2873_, v___x_2875_);
v___x_2877_ = ((size_t)1ULL);
v___x_2878_ = lean_usize_add(v_i_2871_, v___x_2877_);
v_i_2871_ = v___x_2878_;
v_b_2873_ = v___x_2876_;
goto _start;
}
else
{
lean_dec_ref(v_val_2869_);
lean_dec(v___y_2867_);
return v_b_2873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1___boxed(lean_object* v___y_2880_, lean_object* v_sign_2881_, lean_object* v_val_2882_, lean_object* v_as_2883_, lean_object* v_i_2884_, lean_object* v_stop_2885_, lean_object* v_b_2886_){
_start:
{
size_t v_i_boxed_2887_; size_t v_stop_boxed_2888_; lean_object* v_res_2889_; 
v_i_boxed_2887_ = lean_unbox_usize(v_i_2884_);
lean_dec(v_i_2884_);
v_stop_boxed_2888_ = lean_unbox_usize(v_stop_2885_);
lean_dec(v_stop_2885_);
v_res_2889_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(v___y_2880_, v_sign_2881_, v_val_2882_, v_as_2883_, v_i_boxed_2887_, v_stop_boxed_2888_, v_b_2886_);
lean_dec_ref(v_as_2883_);
lean_dec(v_sign_2881_);
return v_res_2889_;
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(lean_object* v_a_2890_, lean_object* v_a_2891_){
_start:
{
if (!lean_is_scalar(v_a_2890_))
{
lean_object* v_head_2893_; lean_object* v_tail_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; 
v_head_2893_ = lean_ctor_get(v_a_2890_, 0);
v_tail_2894_ = lean_ctor_get(v_a_2890_, 1);
v___x_2895_ = lean_nat_abs(v_head_2893_);
v___x_2896_ = lean_unsigned_to_nat(1u);
v___x_2897_ = lean_nat_dec_eq(v___x_2895_, v___x_2896_);
lean_dec(v___x_2895_);
if (v___x_2897_ == 0)
{
lean_object* v___x_2898_; 
v___x_2898_ = lean_nat_add(v_a_2891_, v___x_2896_);
lean_dec(v_a_2891_);
v_a_2890_ = v_tail_2894_;
v_a_2891_ = v___x_2898_;
goto _start;
}
else
{
lean_object* v___x_2900_; 
v___x_2900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2900_, 0, v_a_2891_);
return v___x_2900_;
}
}
else
{
lean_object* v___x_2892_; 
lean_dec(v_a_2891_);
v___x_2892_ = lean_box(0);
return v___x_2892_;
}
}
}
LEAN_EXPORT lean_object* l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2___boxed(lean_object* v_a_2901_, lean_object* v_a_2902_){
_start:
{
lean_object* v_res_2903_; 
v_res_2903_ = l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(v_a_2901_, v_a_2902_);
lean_dec(v_a_2901_);
return v_res_2903_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1(void){
_start:
{
lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; 
v___x_2905_ = lean_box(0);
v___x_2906_ = lean_unsigned_to_nat(16u);
v___x_2907_ = lean_mk_array(v___x_2906_, v___x_2905_);
return v___x_2907_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2(void){
_start:
{
lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
v___x_2908_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__1);
v___x_2909_ = lean_unsigned_to_nat(0u);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v___x_2908_);
return v___x_2910_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3(void){
_start:
{
lean_object* v___f_2911_; lean_object* v___x_2912_; 
v___f_2911_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__0));
v___x_2912_ = lean_mk_thunk(v___f_2911_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(lean_object* v_p_2913_, lean_object* v_c_2914_){
_start:
{
lean_object* v___y_2916_; lean_object* v___x_2959_; lean_object* v___x_2960_; 
v___x_2959_ = lean_unsigned_to_nat(0u);
v___x_2960_ = l_List_findIdx_x3f_go___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__2(v_c_2914_, v___x_2959_);
if (!lean_is_scalar(v___x_2960_))
{
lean_object* v_val_2961_; 
v_val_2961_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_val_2961_);
lean_dec_ref_known(v___x_2960_, 1);
v___y_2916_ = v_val_2961_;
goto v___jp_2915_;
}
else
{
v___y_2916_ = v___x_2959_;
goto v___jp_2915_;
}
v___jp_2915_:
{
lean_object* v_assumptions_2917_; lean_object* v_constraints_2918_; lean_object* v_eliminations_2919_; lean_object* v___x_2920_; 
v_assumptions_2917_ = lean_ctor_get(v_p_2913_, 0);
v_constraints_2918_ = lean_ctor_get(v_p_2913_, 2);
lean_inc_ref(v_constraints_2918_);
v_eliminations_2919_ = lean_ctor_get(v_p_2913_, 4);
v___x_2920_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_2918_, v_c_2914_);
if (lean_obj_tag(v___x_2920_) == 1)
{
lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2951_; 
lean_inc(v_eliminations_2919_);
lean_inc_ref(v_assumptions_2917_);
v_isSharedCheck_2951_ = !lean_is_exclusive(v_p_2913_);
if (v_isSharedCheck_2951_ == 0)
{
lean_object* v_unused_2952_; lean_object* v_unused_2953_; lean_object* v_unused_2954_; lean_object* v_unused_2955_; lean_object* v_unused_2956_; lean_object* v_unused_2957_; lean_object* v_unused_2958_; 
v_unused_2952_ = lean_ctor_get(v_p_2913_, 6);
lean_dec(v_unused_2952_);
v_unused_2953_ = lean_ctor_get(v_p_2913_, 5);
lean_dec(v_unused_2953_);
v_unused_2954_ = lean_ctor_get(v_p_2913_, 4);
lean_dec(v_unused_2954_);
v_unused_2955_ = lean_ctor_get(v_p_2913_, 3);
lean_dec(v_unused_2955_);
v_unused_2956_ = lean_ctor_get(v_p_2913_, 2);
lean_dec(v_unused_2956_);
v_unused_2957_ = lean_ctor_get(v_p_2913_, 1);
lean_dec(v_unused_2957_);
v_unused_2958_ = lean_ctor_get(v_p_2913_, 0);
lean_dec(v_unused_2958_);
v___x_2922_ = v_p_2913_;
v_isShared_2923_ = v_isSharedCheck_2951_;
goto v_resetjp_2921_;
}
else
{
lean_dec(v_p_2913_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2951_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v_val_2924_; lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v_buckets_2927_; lean_object* v___x_2929_; uint8_t v_isShared_2930_; uint8_t v_isSharedCheck_2949_; 
v_val_2924_ = lean_ctor_get(v___x_2920_, 0);
lean_inc(v_val_2924_);
lean_dec_ref_known(v___x_2920_, 1);
v___x_2925_ = lean_unsigned_to_nat(0u);
v___x_2926_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2);
v_buckets_2927_ = lean_ctor_get(v_constraints_2918_, 1);
v_isSharedCheck_2949_ = !lean_is_exclusive(v_constraints_2918_);
if (v_isSharedCheck_2949_ == 0)
{
lean_object* v_unused_2950_; 
v_unused_2950_ = lean_ctor_get(v_constraints_2918_, 0);
lean_dec(v_unused_2950_);
v___x_2929_ = v_constraints_2918_;
v_isShared_2930_ = v_isSharedCheck_2949_;
goto v_resetjp_2928_;
}
else
{
lean_inc(v_buckets_2927_);
lean_dec(v_constraints_2918_);
v___x_2929_ = lean_box(0);
v_isShared_2930_ = v_isSharedCheck_2949_;
goto v_resetjp_2928_;
}
v_resetjp_2928_:
{
lean_object* v___x_2931_; lean_object* v_sign_2932_; lean_object* v___x_2934_; 
lean_inc_n(v___y_2916_, 2);
v___x_2931_ = l_Lean_Omega_IntList_get(v_c_2914_, v___y_2916_);
v_sign_2932_ = l_Int_sign(v___x_2931_);
lean_dec(v___x_2931_);
lean_inc(v_sign_2932_);
if (v_isShared_2930_ == 0)
{
lean_ctor_set(v___x_2929_, 1, v_sign_2932_);
lean_ctor_set(v___x_2929_, 0, v___y_2916_);
v___x_2934_ = v___x_2929_;
goto v_reusejp_2933_;
}
else
{
lean_object* v_reuseFailAlloc_2948_; 
v_reuseFailAlloc_2948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2948_, 0, v___y_2916_);
lean_ctor_set(v_reuseFailAlloc_2948_, 1, v_sign_2932_);
v___x_2934_ = v_reuseFailAlloc_2948_;
goto v_reusejp_2933_;
}
v_reusejp_2933_:
{
lean_object* v___x_2935_; lean_object* v___x_2936_; uint8_t v___x_2937_; lean_object* v___x_2938_; lean_object* v___x_2939_; lean_object* v_init_2941_; 
lean_inc(v_val_2924_);
v___x_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2935_, 0, v_val_2924_);
lean_ctor_set(v___x_2935_, 1, v___x_2934_);
v___x_2936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2936_, 0, v___x_2935_);
lean_ctor_set(v___x_2936_, 1, v_eliminations_2919_);
v___x_2937_ = 1;
v___x_2938_ = lean_box(0);
v___x_2939_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3);
if (v_isShared_2923_ == 0)
{
lean_ctor_set(v___x_2922_, 6, v___x_2939_);
lean_ctor_set(v___x_2922_, 5, v___x_2938_);
lean_ctor_set(v___x_2922_, 4, v___x_2936_);
lean_ctor_set(v___x_2922_, 3, v___x_2926_);
lean_ctor_set(v___x_2922_, 2, v___x_2926_);
lean_ctor_set(v___x_2922_, 1, v___x_2925_);
v_init_2941_ = v___x_2922_;
goto v_reusejp_2940_;
}
else
{
lean_object* v_reuseFailAlloc_2947_; 
v_reuseFailAlloc_2947_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_2947_, 0, v_assumptions_2917_);
lean_ctor_set(v_reuseFailAlloc_2947_, 1, v___x_2925_);
lean_ctor_set(v_reuseFailAlloc_2947_, 2, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2947_, 3, v___x_2926_);
lean_ctor_set(v_reuseFailAlloc_2947_, 4, v___x_2936_);
lean_ctor_set(v_reuseFailAlloc_2947_, 5, v___x_2938_);
lean_ctor_set(v_reuseFailAlloc_2947_, 6, v___x_2939_);
v_init_2941_ = v_reuseFailAlloc_2947_;
goto v_reusejp_2940_;
}
v_reusejp_2940_:
{
lean_object* v___x_2942_; uint8_t v___x_2943_; 
lean_ctor_set_uint8(v_init_2941_, sizeof(void*)*7, v___x_2937_);
v___x_2942_ = lean_array_get_size(v_buckets_2927_);
v___x_2943_ = lean_nat_dec_lt(v___x_2925_, v___x_2942_);
if (v___x_2943_ == 0)
{
lean_dec(v_sign_2932_);
lean_dec_ref(v_buckets_2927_);
lean_dec(v_val_2924_);
lean_dec(v___y_2916_);
return v_init_2941_;
}
else
{
size_t v___x_2944_; size_t v___x_2945_; lean_object* v___x_2946_; 
v___x_2944_ = ((size_t)0ULL);
v___x_2945_ = lean_usize_of_nat(v___x_2942_);
v___x_2946_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_solveEasyEquality_spec__1(v___y_2916_, v_sign_2932_, v_val_2924_, v_buckets_2927_, v___x_2944_, v___x_2945_, v_init_2941_);
lean_dec_ref(v_buckets_2927_);
lean_dec(v_sign_2932_);
return v___x_2946_;
}
}
}
}
}
}
else
{
lean_dec(v___x_2920_);
lean_dec_ref(v_constraints_2918_);
lean_dec(v___y_2916_);
return v_p_2913_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___boxed(lean_object* v_p_2962_, lean_object* v_c_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(v_p_2962_, v_c_2963_);
lean_dec(v_c_2963_);
return v_res_2964_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(lean_object* v_msgData_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_){
_start:
{
lean_object* v___x_2971_; lean_object* v_env_2972_; uint8_t v___x_2973_; lean_object* v_env_2974_; lean_object* v___x_2975_; lean_object* v_toCold_2976_; lean_object* v_mctx_2977_; lean_object* v_lctx_2978_; lean_object* v_options_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; uint8_t v_tag_2982_; 
v___x_2971_ = lean_st_ref_get(v___y_2969_);
v_env_2972_ = lean_ctor_get(v___x_2971_, 0);
lean_inc_ref(v_env_2972_);
lean_dec(v___x_2971_);
v___x_2973_ = 0;
v_env_2974_ = l_Lean_Environment_setRecordingDeps(v_env_2972_, v___x_2973_);
v___x_2975_ = lean_st_ref_get(v___y_2967_);
v_toCold_2976_ = lean_ctor_get(v___y_2968_, 0);
v_mctx_2977_ = lean_ctor_get(v___x_2975_, 0);
lean_inc_ref(v_mctx_2977_);
lean_dec(v___x_2975_);
v_lctx_2978_ = lean_ctor_get(v___y_2966_, 2);
v_options_2979_ = lean_ctor_get(v_toCold_2976_, 2);
lean_inc_ref(v_options_2979_);
lean_inc_ref(v_lctx_2978_);
v___x_2980_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2980_, 0, v_env_2974_);
lean_ctor_set(v___x_2980_, 1, v_mctx_2977_);
lean_ctor_set(v___x_2980_, 2, v_lctx_2978_);
lean_ctor_set(v___x_2980_, 3, v_options_2979_);
v___x_2981_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2981_, 0, v___x_2980_);
lean_ctor_set(v___x_2981_, 1, v_msgData_2965_);
v_tag_2982_ = 0;
struct lean_results_1 _res = {v___x_2981_, v_tag_2982_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0___boxed(lean_object* v_msgData_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_){
_start:
{
lean_object* v_res_2989_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msgData_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
v_res_2989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2989_, 0, _res.v0);
}
lean_dec(v___y_2987_);
lean_dec_ref(v___y_2986_);
lean_dec(v___y_2985_);
lean_dec_ref(v___y_2984_);
return v_res_2989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(lean_object* v_msg_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v_ref_2996_; lean_object* v___y_2997_; uint8_t v___y_2998_; lean_object* v___x_2999_; uint8_t v_tag_3000_; 
v_ref_2996_ = lean_ctor_get(v___y_2993_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_2990_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_);
v___y_2997_ = _res.v0;
v___y_2998_ = _res.v1;
}
lean_inc(v_ref_2996_);
v___x_2999_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2999_, 0, v_ref_2996_);
lean_ctor_set(v___x_2999_, 1, v___y_2997_);
v_tag_3000_ = 1;
struct lean_results_1 _res = {v___x_2999_, v_tag_3000_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg___boxed(lean_object* v_msg_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_, lean_object* v___y_3005_, lean_object* v___y_3006_){
_start:
{
lean_object* v_res_3007_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v_msg_3001_, v___y_3002_, v___y_3003_, v___y_3004_, v___y_3005_);
v_res_3007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3007_, 0, _res.v0);
}
lean_dec(v___y_3005_);
lean_dec_ref(v___y_3004_);
lean_dec(v___y_3003_);
lean_dec_ref(v___y_3002_);
return v_res_3007_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1(void){
_start:
{
lean_object* v___x_3009_; lean_object* v___x_3010_; 
v___x_3009_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__0));
v___x_3010_ = l_Lean_stringToMessageData(v___x_3009_);
return v___x_3010_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3(void){
_start:
{
lean_object* v___x_3012_; lean_object* v___x_3013_; 
v___x_3012_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__2));
v___x_3013_ = l_Lean_stringToMessageData(v___x_3012_);
return v___x_3013_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5(void){
_start:
{
lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3015_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__4));
v___x_3016_ = l_Lean_stringToMessageData(v___x_3015_);
return v___x_3016_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(lean_object* v_p_3017_, lean_object* v_c_3018_, lean_object* v_a_3019_, lean_object* v_a_3020_, lean_object* v_a_3021_, uint8_t v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_, lean_object* v_a_3026_, lean_object* v_a_3027_){
_start:
{
lean_object* v_constraints_3029_; lean_object* v___x_3030_; 
v_constraints_3029_ = lean_ctor_get(v_p_3017_, 2);
v___x_3030_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_Problem_addConstraint_spec__0___redArg(v_constraints_3029_, v_c_3018_);
if (lean_obj_tag(v___x_3030_) == 1)
{
lean_object* v_val_3031_; lean_object* v_constraint_3032_; lean_object* v_lowerBound_3033_; 
v_val_3031_ = lean_ctor_get(v___x_3030_, 0);
lean_inc(v_val_3031_);
lean_dec_ref_known(v___x_3030_, 1);
v_constraint_3032_ = lean_ctor_get(v_val_3031_, 1);
v_lowerBound_3033_ = lean_ctor_get(v_constraint_3032_, 0);
lean_inc(v_lowerBound_3033_);
if (lean_obj_tag(v_lowerBound_3033_) == 1)
{
lean_object* v_upperBound_3034_; 
v_upperBound_3034_ = lean_ctor_get(v_constraint_3032_, 1);
lean_inc(v_upperBound_3034_);
if (lean_obj_tag(v_upperBound_3034_) == 1)
{
lean_object* v_coeffs_3035_; lean_object* v_justification_3036_; lean_object* v___x_3038_; uint8_t v_isShared_3039_; uint8_t v_isSharedCheck_3083_; 
v_coeffs_3035_ = lean_ctor_get(v_val_3031_, 0);
v_justification_3036_ = lean_ctor_get(v_val_3031_, 2);
v_isSharedCheck_3083_ = !lean_is_exclusive(v_val_3031_);
if (v_isSharedCheck_3083_ == 0)
{
lean_object* v_unused_3084_; 
v_unused_3084_ = lean_ctor_get(v_val_3031_, 1);
lean_dec(v_unused_3084_);
v___x_3038_ = v_val_3031_;
v_isShared_3039_ = v_isSharedCheck_3083_;
goto v_resetjp_3037_;
}
else
{
lean_inc(v_justification_3036_);
lean_inc(v_coeffs_3035_);
lean_dec(v_val_3031_);
v___x_3038_ = lean_box(0);
v_isShared_3039_ = v_isSharedCheck_3083_;
goto v_resetjp_3037_;
}
v_resetjp_3037_:
{
lean_object* v_val_3040_; lean_object* v_val_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v_m_3044_; lean_object* v___y_3045_; uint8_t v___y_3046_; 
v_val_3040_ = lean_ctor_get(v_lowerBound_3033_, 0);
lean_inc(v_val_3040_);
lean_dec_ref_known(v_lowerBound_3033_, 1);
v_val_3041_ = lean_ctor_get(v_upperBound_3034_, 0);
lean_inc(v_val_3041_);
lean_dec_ref_known(v_upperBound_3034_, 1);
lean_inc(v_c_3018_);
v___x_3042_ = l_Lean_Elab_Tactic_Omega_List_minNatAbs(v_c_3018_);
v___x_3043_ = lean_unsigned_to_nat(1u);
v_m_3044_ = lean_nat_add(v___x_3042_, v___x_3043_);
lean_dec(v___x_3042_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3020_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_);
v___y_3045_ = _res.v0;
v___y_3046_ = _res.v1;
}
if (v___y_3046_ == 0)
{
lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v_nil_3049_; lean_object* v_cons_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___y_3053_; uint8_t v___y_3054_; 
v___x_3047_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19, &l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19_once, _init_l_Lean_Elab_Tactic_Omega_Justification_bmodProof___closed__19);
lean_inc(v_m_3044_);
v___x_3048_ = l_Lean_mkNatLit(v_m_3044_);
v_nil_3049_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3050_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3051_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3049_, v_cons_3050_, v_c_3018_);
lean_dec(v_c_3018_);
v___x_3052_ = l_Lean_mkApp3(v___x_3047_, v___x_3048_, v___x_3051_, v___y_3045_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_lookup(v___x_3052_, v_a_3019_, v_a_3020_, v_a_3021_, v_a_3022_, v_a_3023_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_);
v___y_3053_ = _res.v0;
v___y_3054_ = _res.v1;
}
if (v___y_3054_ == 0)
{
lean_object* v_fst_3055_; lean_object* v_snd_3056_; uint8_t v___x_3067_; 
v_fst_3055_ = lean_ctor_get(v___y_3053_, 0);
lean_inc(v_fst_3055_);
v_snd_3056_ = lean_ctor_get(v___y_3053_, 1);
lean_inc(v_snd_3056_);
lean_dec(v___y_3053_);
v___x_3067_ = lean_int_dec_eq(v_val_3041_, v_val_3040_);
lean_dec(v_val_3041_);
if (v___x_3067_ == 0)
{
lean_object* v___x_3068_; 
lean_dec(v_snd_3056_);
lean_dec(v_fst_3055_);
lean_dec(v_m_3044_);
lean_dec(v_val_3040_);
lean_del_object(v___x_3038_);
lean_dec_ref(v_justification_3036_);
lean_dec(v_coeffs_3035_);
lean_dec_ref(v_p_3017_);
v___x_3068_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3068_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_);
}
else
{
if (!lean_is_scalar(v_snd_3056_))
{
lean_object* v_val_3075_; uint8_t v___x_3076_; 
v_val_3075_ = lean_ctor_get(v_snd_3056_, 0);
lean_inc(v_val_3075_);
lean_dec_ref_known(v_snd_3056_, 1);
v___x_3076_ = l_List_isEmpty___redArg(v_val_3075_);
lean_dec(v_val_3075_);
if (v___x_3076_ == 0)
{
lean_object* v___x_3077_; lean_object* v___y_3078_; uint8_t v___y_3079_; uint8_t v_tag_3080_; 
lean_dec(v_fst_3055_);
lean_dec(v_m_3044_);
lean_dec(v_val_3040_);
lean_del_object(v___x_3038_);
lean_dec_ref(v_justification_3036_);
lean_dec(v_coeffs_3035_);
lean_dec_ref(v_p_3017_);
v___x_3077_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__5);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3077_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_);
v___y_3078_ = _res.v0;
v___y_3079_ = _res.v1;
}
v_tag_3080_ = 1;
struct lean_results_1 _res = {v___y_3078_, v_tag_3080_};
return _res;
}
else
{
goto v___jp_3057_;
}
}
else
{
lean_object* v___x_3071_; lean_object* v___y_3072_; uint8_t v___y_3073_; uint8_t v_tag_3074_; 
lean_dec(v_fst_3055_);
lean_dec(v_m_3044_);
lean_dec(v_val_3040_);
lean_del_object(v___x_3038_);
lean_dec_ref(v_justification_3036_);
lean_dec(v_coeffs_3035_);
lean_dec_ref(v_p_3017_);
v___x_3071_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v___x_3071_, v_a_3024_, v_a_3025_, v_a_3026_, v_a_3027_);
v___y_3072_ = _res.v0;
v___y_3073_ = _res.v1;
}
v_tag_3074_ = 1;
struct lean_results_1 _res = {v___y_3072_, v_tag_3074_};
return _res;
}
}
v___jp_3057_:
{
lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3063_; 
lean_inc(v_coeffs_3035_);
lean_inc_n(v_m_3044_, 2);
v___x_3058_ = l_Lean_Omega_bmod__coeffs(v_m_3044_, v_fst_3055_, v_coeffs_3035_);
v___x_3059_ = l_Int_bmod(v_val_3040_, v_m_3044_);
v___x_3060_ = l_Lean_Omega_Constraint_exact(v___x_3059_);
v___x_3061_ = lean_alloc_ctor(4, 5, 0);
lean_ctor_set(v___x_3061_, 0, v_m_3044_);
lean_ctor_set(v___x_3061_, 1, v_val_3040_);
lean_ctor_set(v___x_3061_, 2, v_fst_3055_);
lean_ctor_set(v___x_3061_, 3, v_coeffs_3035_);
lean_ctor_set(v___x_3061_, 4, v_justification_3036_);
if (v_isShared_3039_ == 0)
{
lean_ctor_set(v___x_3038_, 2, v___x_3061_);
lean_ctor_set(v___x_3038_, 1, v___x_3060_);
lean_ctor_set(v___x_3038_, 0, v___x_3058_);
v___x_3063_ = v___x_3038_;
goto v_reusejp_3062_;
}
else
{
lean_object* v_reuseFailAlloc_3066_; 
v_reuseFailAlloc_3066_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3066_, 0, v___x_3058_);
lean_ctor_set(v_reuseFailAlloc_3066_, 1, v___x_3060_);
lean_ctor_set(v_reuseFailAlloc_3066_, 2, v___x_3061_);
v___x_3063_ = v_reuseFailAlloc_3066_;
goto v_reusejp_3062_;
}
v_reusejp_3062_:
{
lean_object* v___x_3064_; uint8_t v_tag_3065_; 
v___x_3064_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_3017_, v___x_3063_);
v_tag_3065_ = 0;
struct lean_results_1 _res = {v___x_3064_, v_tag_3065_};
return _res;
}
}
}
else
{
uint8_t v_tag_3081_; 
lean_dec(v_m_3044_);
lean_dec(v_val_3041_);
lean_dec(v_val_3040_);
lean_del_object(v___x_3038_);
lean_dec_ref(v_justification_3036_);
lean_dec(v_coeffs_3035_);
lean_dec_ref(v_p_3017_);
v_tag_3081_ = 1;
struct lean_results_1 _res = {v___y_3053_, v_tag_3081_};
return _res;
}
}
else
{
uint8_t v_tag_3082_; 
lean_dec(v_m_3044_);
lean_dec(v_val_3041_);
lean_dec(v_val_3040_);
lean_del_object(v___x_3038_);
lean_dec_ref(v_justification_3036_);
lean_dec(v_coeffs_3035_);
lean_dec(v_c_3018_);
lean_dec_ref(v_p_3017_);
v_tag_3082_ = 1;
struct lean_results_1 _res = {v___y_3045_, v_tag_3082_};
return _res;
}
}
}
else
{
uint8_t v_tag_3085_; 
lean_dec_ref_known(v_lowerBound_3033_, 1);
lean_dec(v_upperBound_3034_);
lean_dec(v_val_3031_);
lean_dec(v_c_3018_);
v_tag_3085_ = 0;
struct lean_results_1 _res = {v_p_3017_, v_tag_3085_};
return _res;
}
}
else
{
uint8_t v_tag_3086_; 
lean_dec(v_lowerBound_3033_);
lean_dec(v_val_3031_);
lean_dec(v_c_3018_);
v_tag_3086_ = 0;
struct lean_results_1 _res = {v_p_3017_, v_tag_3086_};
return _res;
}
}
else
{
uint8_t v_tag_3087_; 
lean_dec(v___x_3030_);
lean_dec(v_c_3018_);
v_tag_3087_ = 0;
struct lean_results_1 _res = {v_p_3017_, v_tag_3087_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality___boxed(lean_object* v_p_3088_, lean_object* v_c_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_){
_start:
{
uint8_t v_a_boxed_3100_; lean_object* v_res_3101_; 
v_a_boxed_3100_ = lean_unbox(v_a_3093_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(v_p_3088_, v_c_3089_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_boxed_3100_, v_a_3094_, v_a_3095_, v_a_3096_, v_a_3097_, v_a_3098_);
v_res_3101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3101_, 0, _res.v0);
}
lean_dec(v_a_3098_);
lean_dec_ref(v_a_3097_);
lean_dec(v_a_3096_);
lean_dec_ref(v_a_3095_);
lean_dec(v_a_3094_);
lean_dec_ref(v_a_3092_);
lean_dec(v_a_3091_);
lean_dec(v_a_3090_);
return v_res_3101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(lean_object* v_00_u03b1_3102_, lean_object* v_msg_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, uint8_t v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___redArg(v_msg_3103_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0___boxed(lean_object* v_00_u03b1_3116_, lean_object* v_msg_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_, lean_object* v___y_3125_, lean_object* v___y_3126_, lean_object* v___y_3127_){
_start:
{
uint8_t v___y_7695__boxed_3128_; lean_object* v_res_3129_; 
v___y_7695__boxed_3128_ = lean_unbox(v___y_3121_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0(v_00_u03b1_3116_, v_msg_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_7695__boxed_3128_, v___y_3122_, v___y_3123_, v___y_3124_, v___y_3125_, v___y_3126_);
v_res_3129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3129_, 0, _res.v0);
}
lean_dec(v___y_3126_);
lean_dec_ref(v___y_3125_);
lean_dec(v___y_3124_);
lean_dec_ref(v___y_3123_);
lean_dec(v___y_3122_);
lean_dec_ref(v___y_3120_);
lean_dec(v___y_3119_);
lean_dec(v___y_3118_);
return v_res_3129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_solveEquality(lean_object* v_p_3130_, lean_object* v_c_3131_, lean_object* v_m_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, uint8_t v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_){
_start:
{
lean_object* v___x_3143_; uint8_t v___x_3144_; 
v___x_3143_ = lean_unsigned_to_nat(1u);
v___x_3144_ = lean_nat_dec_eq(v_m_3132_, v___x_3143_);
if (v___x_3144_ == 0)
{
return l_Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality(v_p_3130_, v_c_3131_, v_a_3133_, v_a_3134_, v_a_3135_, v_a_3136_, v_a_3137_, v_a_3138_, v_a_3139_, v_a_3140_, v_a_3141_);
}
else
{
lean_object* v___x_3147_; uint8_t v_tag_3148_; 
v___x_3147_ = l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality(v_p_3130_, v_c_3131_);
lean_dec(v_c_3131_);
v_tag_3148_ = 0;
struct lean_results_1 _res = {v___x_3147_, v_tag_3148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEquality___boxed(lean_object* v_p_3149_, lean_object* v_c_3150_, lean_object* v_m_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_){
_start:
{
uint8_t v_a_boxed_3162_; lean_object* v_res_3163_; 
v_a_boxed_3162_ = lean_unbox(v_a_3155_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_solveEquality(v_p_3149_, v_c_3150_, v_m_3151_, v_a_3152_, v_a_3153_, v_a_3154_, v_a_boxed_3162_, v_a_3156_, v_a_3157_, v_a_3158_, v_a_3159_, v_a_3160_);
v_res_3163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3163_, 0, _res.v0);
}
lean_dec(v_a_3160_);
lean_dec_ref(v_a_3159_);
lean_dec(v_a_3158_);
lean_dec_ref(v_a_3157_);
lean_dec(v_a_3156_);
lean_dec_ref(v_a_3154_);
lean_dec(v_a_3153_);
lean_dec(v_a_3152_);
lean_dec(v_m_3151_);
return v_res_3163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(lean_object* v_p_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, uint8_t v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_){
_start:
{
uint8_t v_possible_3175_; 
v_possible_3175_ = lean_ctor_get_uint8(v_p_3164_, sizeof(void*)*7);
if (v_possible_3175_ == 0)
{
uint8_t v_tag_3176_; 
v_tag_3176_ = 0;
struct lean_results_1 _res = {v_p_3164_, v_tag_3176_};
return _res;
}
else
{
lean_object* v___x_3177_; 
v___x_3177_ = l_Lean_Elab_Tactic_Omega_Problem_selectEquality(v_p_3164_);
if (!lean_is_scalar(v___x_3177_))
{
lean_object* v_val_3179_; lean_object* v_fst_3180_; lean_object* v_snd_3181_; lean_object* v___y_3182_; uint8_t v___y_3183_; 
v_val_3179_ = lean_ctor_get(v___x_3177_, 0);
lean_inc(v_val_3179_);
lean_dec_ref_known(v___x_3177_, 1);
v_fst_3180_ = lean_ctor_get(v_val_3179_, 0);
lean_inc(v_fst_3180_);
v_snd_3181_ = lean_ctor_get(v_val_3179_, 1);
lean_inc(v_snd_3181_);
lean_dec(v_val_3179_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_solveEquality(v_p_3164_, v_fst_3180_, v_snd_3181_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_);
v___y_3182_ = _res.v0;
v___y_3183_ = _res.v1;
}
lean_dec(v_snd_3181_);
if (v___y_3183_ == 0)
{
v_p_3164_ = v___y_3182_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3182_, v___y_3183_};
return _res;
}
}
else
{
uint8_t v_tag_3178_; 
v_tag_3178_ = 0;
struct lean_results_1 _res = {v_p_3164_, v_tag_3178_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_solveEqualities___boxed(lean_object* v_p_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_){
_start:
{
uint8_t v_a_boxed_3197_; lean_object* v_res_3198_; 
v_a_boxed_3197_ = lean_unbox(v_a_3190_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(v_p_3186_, v_a_3187_, v_a_3188_, v_a_3189_, v_a_boxed_3197_, v_a_3191_, v_a_3192_, v_a_3193_, v_a_3194_, v_a_3195_);
v_res_3198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3198_, 0, _res.v0);
}
lean_dec(v_a_3195_);
lean_dec_ref(v_a_3194_);
lean_dec(v_a_3193_);
lean_dec_ref(v_a_3192_);
lean_dec(v_a_3191_);
lean_dec_ref(v_a_3189_);
lean_dec(v_a_3188_);
lean_dec(v_a_3187_);
return v_res_3198_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2(void){
_start:
{
lean_object* v___x_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; 
v___x_3205_ = lean_box(0);
v___x_3206_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__1));
v___x_3207_ = l_Lean_Expr_const___override(v___x_3206_, v___x_3205_);
return v___x_3207_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(lean_object* v_c_3208_, lean_object* v_x_3209_, lean_object* v_p_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, uint8_t v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_){
_start:
{
lean_object* v___y_3221_; uint8_t v___y_3222_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3212_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_);
v___y_3221_ = _res.v0;
v___y_3222_ = _res.v1;
}
if (v___y_3222_ == 0)
{
lean_object* v___x_3223_; lean_object* v___x_3224_; 
v___x_3223_ = lean_box(v_a_3214_);
lean_inc(v_a_3219_);
lean_inc_ref(v_a_3218_);
lean_inc(v_a_3217_);
lean_inc_ref(v_a_3216_);
lean_inc(v_a_3215_);
lean_inc_ref(v_a_3213_);
lean_inc(v_a_3212_);
lean_inc(v_a_3211_);
v___x_3224_ = lean_apply_10(v_p_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v___x_3223_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, lean_box(0));
if (lean_ptr_tag(v___x_3224_) == 0)
{
lean_object* v_a_3225_; lean_object* v___x_3226_; lean_object* v___y_3228_; lean_object* v___x_3234_; uint8_t v___x_3235_; 
v_a_3225_ = lean_ctor_get(v___x_3224_, 0);
lean_inc(v_a_3225_);
lean_dec_ref_known(v___x_3224_, 1);
v___x_3226_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___closed__2);
v___x_3234_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3235_ = lean_int_dec_le(v___x_3234_, v_c_3208_);
if (v___x_3235_ == 0)
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___x_3236_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_3237_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_3238_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_3239_ = lean_int_neg(v_c_3208_);
v___x_3240_ = l_Int_toNat(v___x_3239_);
lean_dec(v___x_3239_);
v___x_3241_ = l_Lean_instToExprInt_mkNat(v___x_3240_);
v___x_3242_ = l_Lean_mkApp3(v___x_3236_, v___x_3237_, v___x_3238_, v___x_3241_);
v___y_3228_ = v___x_3242_;
goto v___jp_3227_;
}
else
{
lean_object* v___x_3243_; lean_object* v___x_3244_; 
v___x_3243_ = l_Int_toNat(v_c_3208_);
v___x_3244_ = l_Lean_instToExprInt_mkNat(v___x_3243_);
v___y_3228_ = v___x_3244_;
goto v___jp_3227_;
}
v___jp_3227_:
{
lean_object* v_nil_3229_; lean_object* v_cons_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; uint8_t v_tag_3233_; 
v_nil_3229_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3230_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3231_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3229_, v_cons_3230_, v_x_3209_);
v___x_3232_ = l_Lean_mkApp4(v___x_3226_, v___y_3228_, v___x_3231_, v___y_3221_, v_a_3225_);
v_tag_3233_ = 0;
struct lean_results_1 _res = {v___x_3232_, v_tag_3233_};
return _res;
}
}
else
{
lean_dec(v___y_3221_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3224_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3224_);
lean_dec_ref(v___x_3224_);
return _res;
}
}
else
{
lean_dec_ref(v_p_3210_);
struct lean_results_1 _res = {v___y_3221_, v___y_3222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___boxed(lean_object* v_c_3245_, lean_object* v_x_3246_, lean_object* v_p_3247_, lean_object* v_a_3248_, lean_object* v_a_3249_, lean_object* v_a_3250_, lean_object* v_a_3251_, lean_object* v_a_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_){
_start:
{
uint8_t v_a_boxed_3258_; lean_object* v_res_3259_; 
v_a_boxed_3258_ = lean_unbox(v_a_3251_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof(v_c_3245_, v_x_3246_, v_p_3247_, v_a_3248_, v_a_3249_, v_a_3250_, v_a_boxed_3258_, v_a_3252_, v_a_3253_, v_a_3254_, v_a_3255_, v_a_3256_);
v_res_3259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3259_, 0, _res.v0);
}
lean_dec(v_a_3256_);
lean_dec_ref(v_a_3255_);
lean_dec(v_a_3254_);
lean_dec_ref(v_a_3253_);
lean_dec(v_a_3252_);
lean_dec_ref(v_a_3250_);
lean_dec(v_a_3249_);
lean_dec(v_a_3248_);
lean_dec(v_x_3246_);
lean_dec(v_c_3245_);
return v_res_3259_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2(void){
_start:
{
lean_object* v___x_3266_; lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3266_ = lean_box(0);
v___x_3267_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__1));
v___x_3268_ = l_Lean_Expr_const___override(v___x_3267_, v___x_3266_);
return v___x_3268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(lean_object* v_c_3269_, lean_object* v_x_3270_, lean_object* v_p_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, uint8_t v_a_3275_, lean_object* v_a_3276_, lean_object* v_a_3277_, lean_object* v_a_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_){
_start:
{
lean_object* v___y_3282_; uint8_t v___y_3283_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_3273_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_);
v___y_3282_ = _res.v0;
v___y_3283_ = _res.v1;
}
if (v___y_3283_ == 0)
{
lean_object* v___x_3284_; lean_object* v___x_3285_; 
v___x_3284_ = lean_box(v_a_3275_);
lean_inc(v_a_3280_);
lean_inc_ref(v_a_3279_);
lean_inc(v_a_3278_);
lean_inc_ref(v_a_3277_);
lean_inc(v_a_3276_);
lean_inc_ref(v_a_3274_);
lean_inc(v_a_3273_);
lean_inc(v_a_3272_);
v___x_3285_ = lean_apply_10(v_p_3271_, v_a_3272_, v_a_3273_, v_a_3274_, v___x_3284_, v_a_3276_, v_a_3277_, v_a_3278_, v_a_3279_, v_a_3280_, lean_box(0));
if (lean_ptr_tag(v___x_3285_) == 0)
{
lean_object* v_a_3286_; lean_object* v___x_3287_; lean_object* v___y_3289_; lean_object* v___x_3295_; uint8_t v___x_3296_; 
v_a_3286_ = lean_ctor_get(v___x_3285_, 0);
lean_inc(v_a_3286_);
lean_dec_ref_known(v___x_3285_, 1);
v___x_3287_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___closed__2);
v___x_3295_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3296_ = lean_int_dec_le(v___x_3295_, v_c_3269_);
if (v___x_3296_ == 0)
{
lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3297_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__23);
v___x_3298_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__6);
v___x_3299_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__26);
v___x_3300_ = lean_int_neg(v_c_3269_);
v___x_3301_ = l_Int_toNat(v___x_3300_);
lean_dec(v___x_3300_);
v___x_3302_ = l_Lean_instToExprInt_mkNat(v___x_3301_);
v___x_3303_ = l_Lean_mkApp3(v___x_3297_, v___x_3298_, v___x_3299_, v___x_3302_);
v___y_3289_ = v___x_3303_;
goto v___jp_3288_;
}
else
{
lean_object* v___x_3304_; lean_object* v___x_3305_; 
v___x_3304_ = l_Int_toNat(v_c_3269_);
v___x_3305_ = l_Lean_instToExprInt_mkNat(v___x_3304_);
v___y_3289_ = v___x_3305_;
goto v___jp_3288_;
}
v___jp_3288_:
{
lean_object* v_nil_3290_; lean_object* v_cons_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; uint8_t v_tag_3294_; 
v_nil_3290_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__12);
v_cons_3291_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__16);
v___x_3292_ = l___private_Lean_ToExpr_0__Lean_List_toExprAux___at___00Lean_Elab_Tactic_Omega_Justification_tidyProof_spec__0(v_nil_3290_, v_cons_3291_, v_x_3270_);
v___x_3293_ = l_Lean_mkApp4(v___x_3287_, v___y_3289_, v___x_3292_, v___y_3282_, v_a_3286_);
v_tag_3294_ = 0;
struct lean_results_1 _res = {v___x_3293_, v_tag_3294_};
return _res;
}
}
else
{
lean_dec(v___y_3282_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3285_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3285_);
lean_dec_ref(v___x_3285_);
return _res;
}
}
else
{
lean_dec_ref(v_p_3271_);
struct lean_results_1 _res = {v___y_3282_, v___y_3283_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed(lean_object* v_c_3306_, lean_object* v_x_3307_, lean_object* v_p_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_, lean_object* v_a_3314_, lean_object* v_a_3315_, lean_object* v_a_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_){
_start:
{
uint8_t v_a_boxed_3319_; lean_object* v_res_3320_; 
v_a_boxed_3319_ = lean_unbox(v_a_3312_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof(v_c_3306_, v_x_3307_, v_p_3308_, v_a_3309_, v_a_3310_, v_a_3311_, v_a_boxed_3319_, v_a_3313_, v_a_3314_, v_a_3315_, v_a_3316_, v_a_3317_);
v_res_3320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3320_, 0, _res.v0);
}
lean_dec(v_a_3317_);
lean_dec_ref(v_a_3316_);
lean_dec(v_a_3315_);
lean_dec_ref(v_a_3314_);
lean_dec(v_a_3313_);
lean_dec_ref(v_a_3311_);
lean_dec(v_a_3310_);
lean_dec(v_a_3309_);
lean_dec(v_x_3307_);
lean_dec(v_c_3306_);
return v_res_3320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(lean_object* v_prf_x3f_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, uint8_t v___y_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_, lean_object* v___y_3329_, lean_object* v___y_3330_){
_start:
{
if (!lean_is_scalar(v_prf_x3f_3321_))
{
lean_object* v_val_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v_val_3340_ = lean_ctor_get(v_prf_x3f_3321_, 0);
lean_inc(v_val_3340_);
lean_dec_ref_known(v_prf_x3f_3321_, 1);
v___x_3341_ = lean_box(v___y_3325_);
lean_inc(v___y_3330_);
lean_inc_ref(v___y_3329_);
lean_inc(v___y_3328_);
lean_inc_ref(v___y_3327_);
lean_inc(v___y_3326_);
lean_inc_ref(v___y_3324_);
lean_inc(v___y_3323_);
lean_inc(v___y_3322_);
v___x_3342_ = lean_apply_10(v_val_3340_, v___y_3322_, v___y_3323_, v___y_3324_, v___x_3341_, v___y_3326_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3342_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3342_);
lean_dec_ref(v___x_3342_);
return _res;
}
else
{
lean_object* v___x_3332_; uint8_t v___x_3333_; lean_object* v___x_3334_; lean_object* v___y_3335_; uint8_t v___y_3336_; 
v___x_3332_ = lean_box(0);
v___x_3333_ = 0;
v___x_3334_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_3332_, v___x_3333_, v___x_3334_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
v___y_3335_ = _res.v0;
v___y_3336_ = _res.v1;
}
if (v___y_3336_ == 0)
{
uint8_t v___x_3337_; 
v___x_3337_ = 0;
return l_Lean_Meta_mkSorry(v___y_3335_, v___x_3337_, v___y_3327_, v___y_3328_, v___y_3329_, v___y_3330_);
}
else
{
struct lean_results_1 _res = {v___y_3335_, v___y_3336_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed(lean_object* v_prf_x3f_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
uint8_t v___y_781__boxed_3354_; lean_object* v_res_3355_; 
v___y_781__boxed_3354_ = lean_unbox(v___y_3347_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0(v_prf_x3f_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_781__boxed_3354_, v___y_3348_, v___y_3349_, v___y_3350_, v___y_3351_, v___y_3352_);
v_res_3355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3355_, 0, _res.v0);
}
lean_dec(v___y_3352_);
lean_dec_ref(v___y_3351_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
lean_dec(v___y_3348_);
lean_dec_ref(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec(v___y_3344_);
return v_res_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequality(lean_object* v_p_3356_, lean_object* v_const_3357_, lean_object* v_coeffs_3358_, lean_object* v_prf_x3f_3359_){
_start:
{
lean_object* v_assumptions_3360_; lean_object* v_numVars_3361_; lean_object* v_constraints_3362_; lean_object* v_equalities_3363_; lean_object* v_eliminations_3364_; uint8_t v_possible_3365_; lean_object* v_proveFalse_x3f_3366_; lean_object* v_explanation_x3f_3367_; lean_object* v_prf_3368_; lean_object* v_i_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; lean_object* v_p_x27_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v_f_3378_; lean_object* v_f_3379_; lean_object* v_f_3380_; lean_object* v___x_3381_; 
v_assumptions_3360_ = lean_ctor_get(v_p_3356_, 0);
v_numVars_3361_ = lean_ctor_get(v_p_3356_, 1);
v_constraints_3362_ = lean_ctor_get(v_p_3356_, 2);
v_equalities_3363_ = lean_ctor_get(v_p_3356_, 3);
v_eliminations_3364_ = lean_ctor_get(v_p_3356_, 4);
v_possible_3365_ = lean_ctor_get_uint8(v_p_3356_, sizeof(void*)*7);
v_proveFalse_x3f_3366_ = lean_ctor_get(v_p_3356_, 5);
v_explanation_x3f_3367_ = lean_ctor_get(v_p_3356_, 6);
v_prf_3368_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed), 11, 1);
lean_closure_set(v_prf_3368_, 0, v_prf_x3f_3359_);
v_i_3369_ = lean_array_get_size(v_assumptions_3360_);
lean_inc_n(v_coeffs_3358_, 2);
lean_inc(v_const_3357_);
v___x_3370_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality__proof___boxed), 13, 3);
lean_closure_set(v___x_3370_, 0, v_const_3357_);
lean_closure_set(v___x_3370_, 1, v_coeffs_3358_);
lean_closure_set(v___x_3370_, 2, v_prf_3368_);
lean_inc_ref(v_assumptions_3360_);
v___x_3371_ = lean_array_push(v_assumptions_3360_, v___x_3370_);
lean_inc_ref(v_explanation_x3f_3367_);
lean_inc(v_proveFalse_x3f_3366_);
lean_inc(v_eliminations_3364_);
lean_inc_ref(v_equalities_3363_);
lean_inc_ref(v_constraints_3362_);
lean_inc(v_numVars_3361_);
v_p_x27_3372_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_p_x27_3372_, 0, v___x_3371_);
lean_ctor_set(v_p_x27_3372_, 1, v_numVars_3361_);
lean_ctor_set(v_p_x27_3372_, 2, v_constraints_3362_);
lean_ctor_set(v_p_x27_3372_, 3, v_equalities_3363_);
lean_ctor_set(v_p_x27_3372_, 4, v_eliminations_3364_);
lean_ctor_set(v_p_x27_3372_, 5, v_proveFalse_x3f_3366_);
lean_ctor_set(v_p_x27_3372_, 6, v_explanation_x3f_3367_);
lean_ctor_set_uint8(v_p_x27_3372_, sizeof(void*)*7, v_possible_3365_);
v___x_3373_ = lean_int_neg(v_const_3357_);
lean_dec(v_const_3357_);
v___x_3374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3373_);
v___x_3375_ = lean_box(0);
v___x_3376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3376_, 0, v___x_3374_);
lean_ctor_set(v___x_3376_, 1, v___x_3375_);
lean_inc_ref(v___x_3376_);
v___x_3377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3376_);
lean_ctor_set(v___x_3377_, 1, v_coeffs_3358_);
lean_ctor_set(v___x_3377_, 2, v_i_3369_);
v_f_3378_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_f_3378_, 0, v_coeffs_3358_);
lean_ctor_set(v_f_3378_, 1, v___x_3376_);
lean_ctor_set(v_f_3378_, 2, v___x_3377_);
v_f_3379_ = l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(v_p_3356_, v_f_3378_);
v_f_3380_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v_f_3379_);
v___x_3381_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_x27_3372_, v_f_3380_);
return v___x_3381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEquality(lean_object* v_p_3382_, lean_object* v_const_3383_, lean_object* v_coeffs_3384_, lean_object* v_prf_x3f_3385_){
_start:
{
lean_object* v_assumptions_3386_; lean_object* v_numVars_3387_; lean_object* v_constraints_3388_; lean_object* v_equalities_3389_; lean_object* v_eliminations_3390_; uint8_t v_possible_3391_; lean_object* v_proveFalse_x3f_3392_; lean_object* v_explanation_x3f_3393_; lean_object* v_prf_3394_; lean_object* v_i_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v_p_x27_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v_f_3403_; lean_object* v_f_3404_; lean_object* v_f_3405_; lean_object* v___x_3406_; 
v_assumptions_3386_ = lean_ctor_get(v_p_3382_, 0);
v_numVars_3387_ = lean_ctor_get(v_p_3382_, 1);
v_constraints_3388_ = lean_ctor_get(v_p_3382_, 2);
v_equalities_3389_ = lean_ctor_get(v_p_3382_, 3);
v_eliminations_3390_ = lean_ctor_get(v_p_3382_, 4);
v_possible_3391_ = lean_ctor_get_uint8(v_p_3382_, sizeof(void*)*7);
v_proveFalse_x3f_3392_ = lean_ctor_get(v_p_3382_, 5);
v_explanation_x3f_3393_ = lean_ctor_get(v_p_3382_, 6);
v_prf_3394_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addInequality___lam__0___boxed), 11, 1);
lean_closure_set(v_prf_3394_, 0, v_prf_x3f_3385_);
v_i_3395_ = lean_array_get_size(v_assumptions_3386_);
lean_inc_n(v_coeffs_3384_, 2);
lean_inc(v_const_3383_);
v___x_3396_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_Problem_addEquality__proof___boxed), 13, 3);
lean_closure_set(v___x_3396_, 0, v_const_3383_);
lean_closure_set(v___x_3396_, 1, v_coeffs_3384_);
lean_closure_set(v___x_3396_, 2, v_prf_3394_);
lean_inc_ref(v_assumptions_3386_);
v___x_3397_ = lean_array_push(v_assumptions_3386_, v___x_3396_);
lean_inc_ref(v_explanation_x3f_3393_);
lean_inc(v_proveFalse_x3f_3392_);
lean_inc(v_eliminations_3390_);
lean_inc_ref(v_equalities_3389_);
lean_inc_ref(v_constraints_3388_);
lean_inc(v_numVars_3387_);
v_p_x27_3398_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_p_x27_3398_, 0, v___x_3397_);
lean_ctor_set(v_p_x27_3398_, 1, v_numVars_3387_);
lean_ctor_set(v_p_x27_3398_, 2, v_constraints_3388_);
lean_ctor_set(v_p_x27_3398_, 3, v_equalities_3389_);
lean_ctor_set(v_p_x27_3398_, 4, v_eliminations_3390_);
lean_ctor_set(v_p_x27_3398_, 5, v_proveFalse_x3f_3392_);
lean_ctor_set(v_p_x27_3398_, 6, v_explanation_x3f_3393_);
lean_ctor_set_uint8(v_p_x27_3398_, sizeof(void*)*7, v_possible_3391_);
v___x_3399_ = lean_int_neg(v_const_3383_);
lean_dec(v_const_3383_);
v___x_3400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3400_, 0, v___x_3399_);
lean_inc_ref(v___x_3400_);
v___x_3401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
lean_ctor_set(v___x_3401_, 1, v___x_3400_);
lean_inc_ref(v___x_3401_);
v___x_3402_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3402_, 0, v___x_3401_);
lean_ctor_set(v___x_3402_, 1, v_coeffs_3384_);
lean_ctor_set(v___x_3402_, 2, v_i_3395_);
v_f_3403_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_f_3403_, 0, v_coeffs_3384_);
lean_ctor_set(v_f_3403_, 1, v___x_3401_);
lean_ctor_set(v_f_3403_, 2, v___x_3402_);
v_f_3404_ = l_Lean_Elab_Tactic_Omega_Problem_replayEliminations(v_p_3382_, v_f_3403_);
v_f_3405_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v_f_3404_);
v___x_3406_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_p_x27_3398_, v_f_3405_);
return v___x_3406_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addInequalities_spec__0(lean_object* v_x_3407_, lean_object* v_x_3408_){
_start:
{
if (!lean_is_scalar(v_x_3408_))
{
lean_object* v_head_3409_; lean_object* v_snd_3410_; lean_object* v_tail_3411_; lean_object* v_fst_3412_; lean_object* v_fst_3413_; lean_object* v_snd_3414_; lean_object* v___x_3415_; 
v_head_3409_ = lean_ctor_get(v_x_3408_, 0);
lean_inc(v_head_3409_);
v_snd_3410_ = lean_ctor_get(v_head_3409_, 1);
lean_inc(v_snd_3410_);
v_tail_3411_ = lean_ctor_get(v_x_3408_, 1);
lean_inc(v_tail_3411_);
lean_dec_ref_known(v_x_3408_, 2);
v_fst_3412_ = lean_ctor_get(v_head_3409_, 0);
lean_inc(v_fst_3412_);
lean_dec(v_head_3409_);
v_fst_3413_ = lean_ctor_get(v_snd_3410_, 0);
lean_inc(v_fst_3413_);
v_snd_3414_ = lean_ctor_get(v_snd_3410_, 1);
lean_inc(v_snd_3414_);
lean_dec(v_snd_3410_);
v___x_3415_ = l_Lean_Elab_Tactic_Omega_Problem_addInequality(v_x_3407_, v_fst_3412_, v_fst_3413_, v_snd_3414_);
v_x_3407_ = v___x_3415_;
v_x_3408_ = v_tail_3411_;
goto _start;
}
else
{
return v_x_3407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addInequalities(lean_object* v_p_3417_, lean_object* v_ineqs_3418_){
_start:
{
lean_object* v___x_3419_; 
v___x_3419_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addInequalities_spec__0(v_p_3417_, v_ineqs_3418_);
return v___x_3419_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addEqualities_spec__0(lean_object* v_x_3420_, lean_object* v_x_3421_){
_start:
{
if (!lean_is_scalar(v_x_3421_))
{
lean_object* v_head_3422_; lean_object* v_snd_3423_; lean_object* v_tail_3424_; lean_object* v_fst_3425_; lean_object* v_fst_3426_; lean_object* v_snd_3427_; lean_object* v___x_3428_; 
v_head_3422_ = lean_ctor_get(v_x_3421_, 0);
lean_inc(v_head_3422_);
v_snd_3423_ = lean_ctor_get(v_head_3422_, 1);
lean_inc(v_snd_3423_);
v_tail_3424_ = lean_ctor_get(v_x_3421_, 1);
lean_inc(v_tail_3424_);
lean_dec_ref_known(v_x_3421_, 2);
v_fst_3425_ = lean_ctor_get(v_head_3422_, 0);
lean_inc(v_fst_3425_);
lean_dec(v_head_3422_);
v_fst_3426_ = lean_ctor_get(v_snd_3423_, 0);
lean_inc(v_fst_3426_);
v_snd_3427_ = lean_ctor_get(v_snd_3423_, 1);
lean_inc(v_snd_3427_);
lean_dec(v_snd_3423_);
v___x_3428_ = l_Lean_Elab_Tactic_Omega_Problem_addEquality(v_x_3420_, v_fst_3425_, v_fst_3426_, v_snd_3427_);
v_x_3420_ = v___x_3428_;
v_x_3421_ = v_tail_3424_;
goto _start;
}
else
{
return v_x_3420_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_addEqualities(lean_object* v_p_3430_, lean_object* v_eqs_3431_){
_start:
{
lean_object* v___x_3432_; 
v___x_3432_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_addEqualities_spec__0(v_p_3430_, v_eqs_3431_);
return v___x_3432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__0(lean_object* v___x_3439_, lean_object* v_x_3440_){
_start:
{
lean_object* v_constraint_3441_; lean_object* v_coeffs_3442_; lean_object* v_lowerBound_3443_; lean_object* v_upperBound_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___y_3449_; lean_object* v___y_3450_; 
v_constraint_3441_ = lean_ctor_get(v_x_3440_, 1);
lean_inc_ref(v_constraint_3441_);
v_coeffs_3442_ = lean_ctor_get(v_x_3440_, 0);
lean_inc(v_coeffs_3442_);
lean_dec_ref(v_x_3440_);
v_lowerBound_3443_ = lean_ctor_get(v_constraint_3441_, 0);
lean_inc(v_lowerBound_3443_);
v_upperBound_3444_ = lean_ctor_get(v_constraint_3441_, 1);
lean_inc(v_upperBound_3444_);
lean_dec_ref(v_constraint_3441_);
v___x_3445_ = l_List_toString___redArg(v___x_3439_, v_coeffs_3442_);
v___x_3446_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_3447_ = lean_string_append(v___x_3445_, v___x_3446_);
if (!lean_is_scalar(v_lowerBound_3443_))
{
if (!lean_is_scalar(v_upperBound_3444_))
{
lean_object* v_val_3495_; lean_object* v_val_3496_; uint8_t v___x_3497_; 
v_val_3495_ = lean_ctor_get(v_lowerBound_3443_, 0);
lean_inc(v_val_3495_);
lean_dec_ref_known(v_lowerBound_3443_, 1);
v_val_3496_ = lean_ctor_get(v_upperBound_3444_, 0);
lean_inc(v_val_3496_);
lean_dec_ref_known(v_upperBound_3444_, 1);
v___x_3497_ = lean_int_dec_lt(v_val_3496_, v_val_3495_);
if (v___x_3497_ == 0)
{
uint8_t v___x_3498_; 
v___x_3498_ = lean_int_dec_eq(v_val_3495_, v_val_3496_);
if (v___x_3498_ == 0)
{
lean_object* v___x_3499_; lean_object* v___y_3501_; lean_object* v_intZero_3516_; uint8_t v_isNeg_3517_; 
v___x_3499_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3516_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3517_ = lean_int_dec_lt(v_val_3495_, v_intZero_3516_);
if (v_isNeg_3517_ == 0)
{
lean_object* v_a_3518_; lean_object* v___x_3519_; 
v_a_3518_ = lean_nat_abs(v_val_3495_);
lean_dec(v_val_3495_);
v___x_3519_ = l_Nat_reprFast(v_a_3518_);
lean_dec(v_a_3518_);
v___y_3501_ = v___x_3519_;
goto v___jp_3500_;
}
else
{
lean_object* v_abs_3520_; lean_object* v_one_3521_; lean_object* v_a_3522_; lean_object* v___x_3523_; lean_object* v___x_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; 
v_abs_3520_ = lean_nat_abs(v_val_3495_);
lean_dec(v_val_3495_);
v_one_3521_ = lean_unsigned_to_nat(1u);
v_a_3522_ = lean_nat_sub(v_abs_3520_, v_one_3521_);
lean_dec(v_abs_3520_);
v___x_3523_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3524_ = lean_nat_add(v_a_3522_, v_one_3521_);
lean_dec(v_a_3522_);
v___x_3525_ = l_Nat_reprFast(v___x_3524_);
lean_dec(v___x_3524_);
v___x_3526_ = lean_string_append(v___x_3523_, v___x_3525_);
lean_dec_ref(v___x_3525_);
v___y_3501_ = v___x_3526_;
goto v___jp_3500_;
}
v___jp_3500_:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v_intZero_3505_; uint8_t v_isNeg_3506_; 
v___x_3502_ = lean_string_append(v___x_3499_, v___y_3501_);
lean_dec_ref(v___y_3501_);
v___x_3503_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_3504_ = lean_string_append(v___x_3502_, v___x_3503_);
v_intZero_3505_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3506_ = lean_int_dec_lt(v_val_3496_, v_intZero_3505_);
if (v_isNeg_3506_ == 0)
{
lean_object* v_a_3507_; lean_object* v___x_3508_; 
v_a_3507_ = lean_nat_abs(v_val_3496_);
lean_dec(v_val_3496_);
v___x_3508_ = l_Nat_reprFast(v_a_3507_);
lean_dec(v_a_3507_);
v___y_3449_ = v___x_3504_;
v___y_3450_ = v___x_3508_;
goto v___jp_3448_;
}
else
{
lean_object* v_abs_3509_; lean_object* v_one_3510_; lean_object* v_a_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; 
v_abs_3509_ = lean_nat_abs(v_val_3496_);
lean_dec(v_val_3496_);
v_one_3510_ = lean_unsigned_to_nat(1u);
v_a_3511_ = lean_nat_sub(v_abs_3509_, v_one_3510_);
lean_dec(v_abs_3509_);
v___x_3512_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3513_ = lean_nat_add(v_a_3511_, v_one_3510_);
lean_dec(v_a_3511_);
v___x_3514_ = l_Nat_reprFast(v___x_3513_);
lean_dec(v___x_3513_);
v___x_3515_ = lean_string_append(v___x_3512_, v___x_3514_);
lean_dec_ref(v___x_3514_);
v___y_3449_ = v___x_3504_;
v___y_3450_ = v___x_3515_;
goto v___jp_3448_;
}
}
}
else
{
lean_object* v___x_3527_; lean_object* v___y_3529_; lean_object* v_intZero_3534_; uint8_t v_isNeg_3535_; 
lean_dec(v_val_3496_);
v___x_3527_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_3534_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3535_ = lean_int_dec_lt(v_val_3495_, v_intZero_3534_);
if (v_isNeg_3535_ == 0)
{
lean_object* v_a_3536_; lean_object* v___x_3537_; 
v_a_3536_ = lean_nat_abs(v_val_3495_);
lean_dec(v_val_3495_);
v___x_3537_ = l_Nat_reprFast(v_a_3536_);
lean_dec(v_a_3536_);
v___y_3529_ = v___x_3537_;
goto v___jp_3528_;
}
else
{
lean_object* v_abs_3538_; lean_object* v_one_3539_; lean_object* v_a_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; 
v_abs_3538_ = lean_nat_abs(v_val_3495_);
lean_dec(v_val_3495_);
v_one_3539_ = lean_unsigned_to_nat(1u);
v_a_3540_ = lean_nat_sub(v_abs_3538_, v_one_3539_);
lean_dec(v_abs_3538_);
v___x_3541_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3542_ = lean_nat_add(v_a_3540_, v_one_3539_);
lean_dec(v_a_3540_);
v___x_3543_ = l_Nat_reprFast(v___x_3542_);
lean_dec(v___x_3542_);
v___x_3544_ = lean_string_append(v___x_3541_, v___x_3543_);
lean_dec_ref(v___x_3543_);
v___y_3529_ = v___x_3544_;
goto v___jp_3528_;
}
v___jp_3528_:
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; 
v___x_3530_ = lean_string_append(v___x_3527_, v___y_3529_);
lean_dec_ref(v___y_3529_);
v___x_3531_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_3532_ = lean_string_append(v___x_3530_, v___x_3531_);
v___x_3533_ = lean_string_append(v___x_3447_, v___x_3532_);
lean_dec_ref(v___x_3532_);
return v___x_3533_;
}
}
}
else
{
lean_object* v___x_3545_; lean_object* v___x_3546_; 
lean_dec(v_val_3496_);
lean_dec(v_val_3495_);
v___x_3545_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_3546_ = lean_string_append(v___x_3447_, v___x_3545_);
return v___x_3546_;
}
}
else
{
lean_object* v_val_3476_; lean_object* v___x_3477_; lean_object* v___y_3479_; lean_object* v_intZero_3484_; uint8_t v_isNeg_3485_; 
v_val_3476_ = lean_ctor_get(v_lowerBound_3443_, 0);
lean_inc(v_val_3476_);
lean_dec_ref_known(v_lowerBound_3443_, 1);
v___x_3477_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3484_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3485_ = lean_int_dec_lt(v_val_3476_, v_intZero_3484_);
if (v_isNeg_3485_ == 0)
{
lean_object* v_a_3486_; lean_object* v___x_3487_; 
v_a_3486_ = lean_nat_abs(v_val_3476_);
lean_dec(v_val_3476_);
v___x_3487_ = l_Nat_reprFast(v_a_3486_);
lean_dec(v_a_3486_);
v___y_3479_ = v___x_3487_;
goto v___jp_3478_;
}
else
{
lean_object* v_abs_3488_; lean_object* v_one_3489_; lean_object* v_a_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
v_abs_3488_ = lean_nat_abs(v_val_3476_);
lean_dec(v_val_3476_);
v_one_3489_ = lean_unsigned_to_nat(1u);
v_a_3490_ = lean_nat_sub(v_abs_3488_, v_one_3489_);
lean_dec(v_abs_3488_);
v___x_3491_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3492_ = lean_nat_add(v_a_3490_, v_one_3489_);
lean_dec(v_a_3490_);
v___x_3493_ = l_Nat_reprFast(v___x_3492_);
lean_dec(v___x_3492_);
v___x_3494_ = lean_string_append(v___x_3491_, v___x_3493_);
lean_dec_ref(v___x_3493_);
v___y_3479_ = v___x_3494_;
goto v___jp_3478_;
}
v___jp_3478_:
{
lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; 
v___x_3480_ = lean_string_append(v___x_3477_, v___y_3479_);
lean_dec_ref(v___y_3479_);
v___x_3481_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_3482_ = lean_string_append(v___x_3480_, v___x_3481_);
v___x_3483_ = lean_string_append(v___x_3447_, v___x_3482_);
lean_dec_ref(v___x_3482_);
return v___x_3483_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_3444_))
{
lean_object* v_val_3457_; lean_object* v___x_3458_; lean_object* v___y_3460_; lean_object* v_intZero_3465_; uint8_t v_isNeg_3466_; 
v_val_3457_ = lean_ctor_get(v_upperBound_3444_, 0);
lean_inc(v_val_3457_);
lean_dec_ref_known(v_upperBound_3444_, 1);
v___x_3458_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_3465_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3466_ = lean_int_dec_lt(v_val_3457_, v_intZero_3465_);
if (v_isNeg_3466_ == 0)
{
lean_object* v_a_3467_; lean_object* v___x_3468_; 
v_a_3467_ = lean_nat_abs(v_val_3457_);
lean_dec(v_val_3457_);
v___x_3468_ = l_Nat_reprFast(v_a_3467_);
lean_dec(v_a_3467_);
v___y_3460_ = v___x_3468_;
goto v___jp_3459_;
}
else
{
lean_object* v_abs_3469_; lean_object* v_one_3470_; lean_object* v_a_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; 
v_abs_3469_ = lean_nat_abs(v_val_3457_);
lean_dec(v_val_3457_);
v_one_3470_ = lean_unsigned_to_nat(1u);
v_a_3471_ = lean_nat_sub(v_abs_3469_, v_one_3470_);
lean_dec(v_abs_3469_);
v___x_3472_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3473_ = lean_nat_add(v_a_3471_, v_one_3470_);
lean_dec(v_a_3471_);
v___x_3474_ = l_Nat_reprFast(v___x_3473_);
lean_dec(v___x_3473_);
v___x_3475_ = lean_string_append(v___x_3472_, v___x_3474_);
lean_dec_ref(v___x_3474_);
v___y_3460_ = v___x_3475_;
goto v___jp_3459_;
}
v___jp_3459_:
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
v___x_3461_ = lean_string_append(v___x_3458_, v___y_3460_);
lean_dec_ref(v___y_3460_);
v___x_3462_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3463_ = lean_string_append(v___x_3461_, v___x_3462_);
v___x_3464_ = lean_string_append(v___x_3447_, v___x_3463_);
lean_dec_ref(v___x_3463_);
return v___x_3464_;
}
}
else
{
lean_object* v___x_3455_; lean_object* v___x_3456_; 
v___x_3455_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_3456_ = lean_string_append(v___x_3447_, v___x_3455_);
return v___x_3456_;
}
}
v___jp_3448_:
{
lean_object* v___x_3451_; lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3451_ = lean_string_append(v___y_3449_, v___y_3450_);
lean_dec_ref(v___y_3450_);
v___x_3452_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3453_ = lean_string_append(v___x_3451_, v___x_3452_);
v___x_3454_ = lean_string_append(v___x_3447_, v___x_3453_);
lean_dec_ref(v___x_3453_);
return v___x_3454_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__1(lean_object* v___x_3547_, lean_object* v_x_3548_){
_start:
{
lean_object* v_fst_3549_; lean_object* v_constraint_3550_; lean_object* v_coeffs_3551_; lean_object* v_lowerBound_3552_; lean_object* v_upperBound_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___y_3558_; lean_object* v___y_3559_; 
v_fst_3549_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_fst_3549_);
lean_dec_ref(v_x_3548_);
v_constraint_3550_ = lean_ctor_get(v_fst_3549_, 1);
lean_inc_ref(v_constraint_3550_);
v_coeffs_3551_ = lean_ctor_get(v_fst_3549_, 0);
lean_inc(v_coeffs_3551_);
lean_dec(v_fst_3549_);
v_lowerBound_3552_ = lean_ctor_get(v_constraint_3550_, 0);
lean_inc(v_lowerBound_3552_);
v_upperBound_3553_ = lean_ctor_get(v_constraint_3550_, 1);
lean_inc(v_upperBound_3553_);
lean_dec_ref(v_constraint_3550_);
v___x_3554_ = l_List_toString___redArg(v___x_3547_, v_coeffs_3551_);
v___x_3555_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_3556_ = lean_string_append(v___x_3554_, v___x_3555_);
if (!lean_is_scalar(v_lowerBound_3552_))
{
if (!lean_is_scalar(v_upperBound_3553_))
{
lean_object* v_val_3604_; lean_object* v_val_3605_; uint8_t v___x_3606_; 
v_val_3604_ = lean_ctor_get(v_lowerBound_3552_, 0);
lean_inc(v_val_3604_);
lean_dec_ref_known(v_lowerBound_3552_, 1);
v_val_3605_ = lean_ctor_get(v_upperBound_3553_, 0);
lean_inc(v_val_3605_);
lean_dec_ref_known(v_upperBound_3553_, 1);
v___x_3606_ = lean_int_dec_lt(v_val_3605_, v_val_3604_);
if (v___x_3606_ == 0)
{
uint8_t v___x_3607_; 
v___x_3607_ = lean_int_dec_eq(v_val_3604_, v_val_3605_);
if (v___x_3607_ == 0)
{
lean_object* v___x_3608_; lean_object* v___y_3610_; lean_object* v_intZero_3625_; uint8_t v_isNeg_3626_; 
v___x_3608_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3625_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3626_ = lean_int_dec_lt(v_val_3604_, v_intZero_3625_);
if (v_isNeg_3626_ == 0)
{
lean_object* v_a_3627_; lean_object* v___x_3628_; 
v_a_3627_ = lean_nat_abs(v_val_3604_);
lean_dec(v_val_3604_);
v___x_3628_ = l_Nat_reprFast(v_a_3627_);
lean_dec(v_a_3627_);
v___y_3610_ = v___x_3628_;
goto v___jp_3609_;
}
else
{
lean_object* v_abs_3629_; lean_object* v_one_3630_; lean_object* v_a_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v_abs_3629_ = lean_nat_abs(v_val_3604_);
lean_dec(v_val_3604_);
v_one_3630_ = lean_unsigned_to_nat(1u);
v_a_3631_ = lean_nat_sub(v_abs_3629_, v_one_3630_);
lean_dec(v_abs_3629_);
v___x_3632_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3633_ = lean_nat_add(v_a_3631_, v_one_3630_);
lean_dec(v_a_3631_);
v___x_3634_ = l_Nat_reprFast(v___x_3633_);
lean_dec(v___x_3633_);
v___x_3635_ = lean_string_append(v___x_3632_, v___x_3634_);
lean_dec_ref(v___x_3634_);
v___y_3610_ = v___x_3635_;
goto v___jp_3609_;
}
v___jp_3609_:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; lean_object* v___x_3613_; lean_object* v_intZero_3614_; uint8_t v_isNeg_3615_; 
v___x_3611_ = lean_string_append(v___x_3608_, v___y_3610_);
lean_dec_ref(v___y_3610_);
v___x_3612_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_3613_ = lean_string_append(v___x_3611_, v___x_3612_);
v_intZero_3614_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3615_ = lean_int_dec_lt(v_val_3605_, v_intZero_3614_);
if (v_isNeg_3615_ == 0)
{
lean_object* v_a_3616_; lean_object* v___x_3617_; 
v_a_3616_ = lean_nat_abs(v_val_3605_);
lean_dec(v_val_3605_);
v___x_3617_ = l_Nat_reprFast(v_a_3616_);
lean_dec(v_a_3616_);
v___y_3558_ = v___x_3613_;
v___y_3559_ = v___x_3617_;
goto v___jp_3557_;
}
else
{
lean_object* v_abs_3618_; lean_object* v_one_3619_; lean_object* v_a_3620_; lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; 
v_abs_3618_ = lean_nat_abs(v_val_3605_);
lean_dec(v_val_3605_);
v_one_3619_ = lean_unsigned_to_nat(1u);
v_a_3620_ = lean_nat_sub(v_abs_3618_, v_one_3619_);
lean_dec(v_abs_3618_);
v___x_3621_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3622_ = lean_nat_add(v_a_3620_, v_one_3619_);
lean_dec(v_a_3620_);
v___x_3623_ = l_Nat_reprFast(v___x_3622_);
lean_dec(v___x_3622_);
v___x_3624_ = lean_string_append(v___x_3621_, v___x_3623_);
lean_dec_ref(v___x_3623_);
v___y_3558_ = v___x_3613_;
v___y_3559_ = v___x_3624_;
goto v___jp_3557_;
}
}
}
else
{
lean_object* v___x_3636_; lean_object* v___y_3638_; lean_object* v_intZero_3643_; uint8_t v_isNeg_3644_; 
lean_dec(v_val_3605_);
v___x_3636_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_3643_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3644_ = lean_int_dec_lt(v_val_3604_, v_intZero_3643_);
if (v_isNeg_3644_ == 0)
{
lean_object* v_a_3645_; lean_object* v___x_3646_; 
v_a_3645_ = lean_nat_abs(v_val_3604_);
lean_dec(v_val_3604_);
v___x_3646_ = l_Nat_reprFast(v_a_3645_);
lean_dec(v_a_3645_);
v___y_3638_ = v___x_3646_;
goto v___jp_3637_;
}
else
{
lean_object* v_abs_3647_; lean_object* v_one_3648_; lean_object* v_a_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; 
v_abs_3647_ = lean_nat_abs(v_val_3604_);
lean_dec(v_val_3604_);
v_one_3648_ = lean_unsigned_to_nat(1u);
v_a_3649_ = lean_nat_sub(v_abs_3647_, v_one_3648_);
lean_dec(v_abs_3647_);
v___x_3650_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3651_ = lean_nat_add(v_a_3649_, v_one_3648_);
lean_dec(v_a_3649_);
v___x_3652_ = l_Nat_reprFast(v___x_3651_);
lean_dec(v___x_3651_);
v___x_3653_ = lean_string_append(v___x_3650_, v___x_3652_);
lean_dec_ref(v___x_3652_);
v___y_3638_ = v___x_3653_;
goto v___jp_3637_;
}
v___jp_3637_:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3639_ = lean_string_append(v___x_3636_, v___y_3638_);
lean_dec_ref(v___y_3638_);
v___x_3640_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_3641_ = lean_string_append(v___x_3639_, v___x_3640_);
v___x_3642_ = lean_string_append(v___x_3556_, v___x_3641_);
lean_dec_ref(v___x_3641_);
return v___x_3642_;
}
}
}
else
{
lean_object* v___x_3654_; lean_object* v___x_3655_; 
lean_dec(v_val_3605_);
lean_dec(v_val_3604_);
v___x_3654_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_3655_ = lean_string_append(v___x_3556_, v___x_3654_);
return v___x_3655_;
}
}
else
{
lean_object* v_val_3585_; lean_object* v___x_3586_; lean_object* v___y_3588_; lean_object* v_intZero_3593_; uint8_t v_isNeg_3594_; 
v_val_3585_ = lean_ctor_get(v_lowerBound_3552_, 0);
lean_inc(v_val_3585_);
lean_dec_ref_known(v_lowerBound_3552_, 1);
v___x_3586_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_3593_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3594_ = lean_int_dec_lt(v_val_3585_, v_intZero_3593_);
if (v_isNeg_3594_ == 0)
{
lean_object* v_a_3595_; lean_object* v___x_3596_; 
v_a_3595_ = lean_nat_abs(v_val_3585_);
lean_dec(v_val_3585_);
v___x_3596_ = l_Nat_reprFast(v_a_3595_);
lean_dec(v_a_3595_);
v___y_3588_ = v___x_3596_;
goto v___jp_3587_;
}
else
{
lean_object* v_abs_3597_; lean_object* v_one_3598_; lean_object* v_a_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; 
v_abs_3597_ = lean_nat_abs(v_val_3585_);
lean_dec(v_val_3585_);
v_one_3598_ = lean_unsigned_to_nat(1u);
v_a_3599_ = lean_nat_sub(v_abs_3597_, v_one_3598_);
lean_dec(v_abs_3597_);
v___x_3600_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3601_ = lean_nat_add(v_a_3599_, v_one_3598_);
lean_dec(v_a_3599_);
v___x_3602_ = l_Nat_reprFast(v___x_3601_);
lean_dec(v___x_3601_);
v___x_3603_ = lean_string_append(v___x_3600_, v___x_3602_);
lean_dec_ref(v___x_3602_);
v___y_3588_ = v___x_3603_;
goto v___jp_3587_;
}
v___jp_3587_:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v___x_3592_; 
v___x_3589_ = lean_string_append(v___x_3586_, v___y_3588_);
lean_dec_ref(v___y_3588_);
v___x_3590_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_3591_ = lean_string_append(v___x_3589_, v___x_3590_);
v___x_3592_ = lean_string_append(v___x_3556_, v___x_3591_);
lean_dec_ref(v___x_3591_);
return v___x_3592_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_3553_))
{
lean_object* v_val_3566_; lean_object* v___x_3567_; lean_object* v___y_3569_; lean_object* v_intZero_3574_; uint8_t v_isNeg_3575_; 
v_val_3566_ = lean_ctor_get(v_upperBound_3553_, 0);
lean_inc(v_val_3566_);
lean_dec_ref_known(v_upperBound_3553_, 1);
v___x_3567_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_3574_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_3575_ = lean_int_dec_lt(v_val_3566_, v_intZero_3574_);
if (v_isNeg_3575_ == 0)
{
lean_object* v_a_3576_; lean_object* v___x_3577_; 
v_a_3576_ = lean_nat_abs(v_val_3566_);
lean_dec(v_val_3566_);
v___x_3577_ = l_Nat_reprFast(v_a_3576_);
lean_dec(v_a_3576_);
v___y_3569_ = v___x_3577_;
goto v___jp_3568_;
}
else
{
lean_object* v_abs_3578_; lean_object* v_one_3579_; lean_object* v_a_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; 
v_abs_3578_ = lean_nat_abs(v_val_3566_);
lean_dec(v_val_3566_);
v_one_3579_ = lean_unsigned_to_nat(1u);
v_a_3580_ = lean_nat_sub(v_abs_3578_, v_one_3579_);
lean_dec(v_abs_3578_);
v___x_3581_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_3582_ = lean_nat_add(v_a_3580_, v_one_3579_);
lean_dec(v_a_3580_);
v___x_3583_ = l_Nat_reprFast(v___x_3582_);
lean_dec(v___x_3582_);
v___x_3584_ = lean_string_append(v___x_3581_, v___x_3583_);
lean_dec_ref(v___x_3583_);
v___y_3569_ = v___x_3584_;
goto v___jp_3568_;
}
v___jp_3568_:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___x_3572_; lean_object* v___x_3573_; 
v___x_3570_ = lean_string_append(v___x_3567_, v___y_3569_);
lean_dec_ref(v___y_3569_);
v___x_3571_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3572_ = lean_string_append(v___x_3570_, v___x_3571_);
v___x_3573_ = lean_string_append(v___x_3556_, v___x_3572_);
lean_dec_ref(v___x_3572_);
return v___x_3573_;
}
}
else
{
lean_object* v___x_3564_; lean_object* v___x_3565_; 
v___x_3564_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_3565_ = lean_string_append(v___x_3556_, v___x_3564_);
return v___x_3565_;
}
}
v___jp_3557_:
{
lean_object* v___x_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; 
v___x_3560_ = lean_string_append(v___y_3558_, v___y_3559_);
lean_dec_ref(v___y_3559_);
v___x_3561_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_3562_ = lean_string_append(v___x_3560_, v___x_3561_);
v___x_3563_ = lean_string_append(v___x_3556_, v___x_3562_);
lean_dec_ref(v___x_3562_);
return v___x_3563_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2(lean_object* v___f_3660_, lean_object* v___f_3661_, lean_object* v___f_3662_, lean_object* v_d_3663_){
_start:
{
lean_object* v_var_3664_; lean_object* v_irrelevant_3665_; lean_object* v_lowerBounds_3666_; lean_object* v_upperBounds_3667_; lean_object* v___x_3668_; lean_object* v_irrelevant_3669_; lean_object* v_lowerBounds_3670_; lean_object* v_upperBounds_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v_var_3664_ = lean_ctor_get(v_d_3663_, 0);
lean_inc(v_var_3664_);
v_irrelevant_3665_ = lean_ctor_get(v_d_3663_, 1);
lean_inc(v_irrelevant_3665_);
v_lowerBounds_3666_ = lean_ctor_get(v_d_3663_, 2);
lean_inc(v_lowerBounds_3666_);
v_upperBounds_3667_ = lean_ctor_get(v_d_3663_, 3);
lean_inc(v_upperBounds_3667_);
lean_dec_ref(v_d_3663_);
v___x_3668_ = lean_box(0);
v_irrelevant_3669_ = l_List_mapTR_loop___redArg(v___f_3660_, v_irrelevant_3665_, v___x_3668_);
lean_inc_ref(v___f_3661_);
v_lowerBounds_3670_ = l_List_mapTR_loop___redArg(v___f_3661_, v_lowerBounds_3666_, v___x_3668_);
v_upperBounds_3671_ = l_List_mapTR_loop___redArg(v___f_3661_, v_upperBounds_3667_, v___x_3668_);
v___x_3672_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__0));
v___x_3673_ = l_Nat_reprFast(v_var_3664_);
lean_dec(v_var_3664_);
v___x_3674_ = lean_string_append(v___x_3672_, v___x_3673_);
lean_dec_ref(v___x_3673_);
v___x_3675_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_3676_ = lean_string_append(v___x_3674_, v___x_3675_);
v___x_3677_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__1));
lean_inc_ref_n(v___f_3662_, 2);
v___x_3678_ = l_List_toString___redArg(v___f_3662_, v_irrelevant_3669_);
v___x_3679_ = lean_string_append(v___x_3677_, v___x_3678_);
lean_dec_ref(v___x_3678_);
v___x_3680_ = lean_string_append(v___x_3679_, v___x_3675_);
v___x_3681_ = lean_string_append(v___x_3676_, v___x_3680_);
lean_dec_ref(v___x_3680_);
v___x_3682_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__2));
v___x_3683_ = l_List_toString___redArg(v___f_3662_, v_lowerBounds_3670_);
v___x_3684_ = lean_string_append(v___x_3682_, v___x_3683_);
lean_dec_ref(v___x_3683_);
v___x_3685_ = lean_string_append(v___x_3684_, v___x_3675_);
v___x_3686_ = lean_string_append(v___x_3681_, v___x_3685_);
lean_dec_ref(v___x_3685_);
v___x_3687_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToStringFourierMotzkinData___lam__2___closed__3));
v___x_3688_ = l_List_toString___redArg(v___f_3662_, v_upperBounds_3671_);
v___x_3689_ = lean_string_append(v___x_3687_, v___x_3688_);
lean_dec_ref(v___x_3688_);
v___x_3690_ = lean_string_append(v___x_3686_, v___x_3689_);
lean_dec_ref(v___x_3689_);
return v___x_3690_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(lean_object* v_d_3701_){
_start:
{
lean_object* v_lowerBounds_3702_; lean_object* v_upperBounds_3703_; uint8_t v___x_3704_; 
v_lowerBounds_3702_ = lean_ctor_get(v_d_3701_, 2);
v_upperBounds_3703_ = lean_ctor_get(v_d_3701_, 3);
v___x_3704_ = l_List_isEmpty___redArg(v_lowerBounds_3702_);
if (v___x_3704_ == 0)
{
return v___x_3704_;
}
else
{
uint8_t v___x_3705_; 
v___x_3705_ = l_List_isEmpty___redArg(v_upperBounds_3703_);
return v___x_3705_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty___boxed(lean_object* v_d_3706_){
_start:
{
uint8_t v_res_3707_; lean_object* v_r_3708_; 
v_res_3707_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(v_d_3706_);
lean_dec_ref(v_d_3706_);
v_r_3708_ = lean_box(v_res_3707_);
return v_r_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(lean_object* v_d_3709_){
_start:
{
lean_object* v_lowerBounds_3710_; lean_object* v_upperBounds_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; lean_object* v___x_3714_; 
v_lowerBounds_3710_ = lean_ctor_get(v_d_3709_, 2);
v_upperBounds_3711_ = lean_ctor_get(v_d_3709_, 3);
v___x_3712_ = l_List_lengthTR___redArg(v_lowerBounds_3710_);
v___x_3713_ = l_List_lengthTR___redArg(v_upperBounds_3711_);
v___x_3714_ = lean_nat_mul(v___x_3712_, v___x_3713_);
lean_dec(v___x_3713_);
lean_dec(v___x_3712_);
return v___x_3714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size___boxed(lean_object* v_d_3715_){
_start:
{
lean_object* v_res_3716_; 
v_res_3716_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v_d_3715_);
lean_dec_ref(v_d_3715_);
return v_res_3716_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(lean_object* v_d_3717_){
_start:
{
uint8_t v_lowerExact_3718_; 
v_lowerExact_3718_ = lean_ctor_get_uint8(v_d_3717_, sizeof(void*)*4);
if (v_lowerExact_3718_ == 0)
{
uint8_t v_upperExact_3719_; 
v_upperExact_3719_ = lean_ctor_get_uint8(v_d_3717_, sizeof(void*)*4 + 1);
return v_upperExact_3719_;
}
else
{
return v_lowerExact_3718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact___boxed(lean_object* v_d_3720_){
_start:
{
uint8_t v_res_3721_; lean_object* v_r_3722_; 
v_res_3721_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v_d_3720_);
lean_dec_ref(v_d_3720_);
v_r_3722_ = lean_box(v_res_3721_);
return v_r_3722_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(lean_object* v_x_3723_, lean_object* v_x_3724_){
_start:
{
if (!lean_is_scalar(v_x_3724_))
{
lean_object* v_head_3725_; lean_object* v_tail_3726_; lean_object* v___x_3727_; uint8_t v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; 
v_head_3725_ = lean_ctor_get(v_x_3724_, 0);
v_tail_3726_ = lean_ctor_get(v_x_3724_, 1);
v___x_3727_ = lean_box(0);
v___x_3728_ = 1;
lean_inc(v_head_3725_);
v___x_3729_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3729_, 0, v_head_3725_);
lean_ctor_set(v___x_3729_, 1, v___x_3727_);
lean_ctor_set(v___x_3729_, 2, v___x_3727_);
lean_ctor_set(v___x_3729_, 3, v___x_3727_);
lean_ctor_set_uint8(v___x_3729_, sizeof(void*)*4, v___x_3728_);
lean_ctor_set_uint8(v___x_3729_, sizeof(void*)*4 + 1, v___x_3728_);
v___x_3730_ = lean_array_push(v_x_3723_, v___x_3729_);
v_x_3723_ = v___x_3730_;
v_x_3724_ = v_tail_3726_;
goto _start;
}
else
{
return v_x_3723_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2___boxed(lean_object* v_x_3732_, lean_object* v_x_3733_){
_start:
{
lean_object* v_res_3734_; 
v_res_3734_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(v_x_3732_, v_x_3733_);
lean_dec(v_x_3733_);
return v_res_3734_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(lean_object* v_upperBound_3735_, lean_object* v_b_3736_, lean_object* v___x_3737_, uint8_t v___x_3738_, lean_object* v_____r_3739_, lean_object* v_d_x27_3740_){
_start:
{
if (!lean_is_scalar(v_upperBound_3735_))
{
lean_object* v_var_3741_; lean_object* v_irrelevant_3742_; lean_object* v_lowerBounds_3743_; lean_object* v_upperBounds_3744_; uint8_t v_lowerExact_3745_; uint8_t v_upperExact_3746_; lean_object* v___x_3748_; uint8_t v_isShared_3749_; uint8_t v_isSharedCheck_3761_; 
v_var_3741_ = lean_ctor_get(v_d_x27_3740_, 0);
v_irrelevant_3742_ = lean_ctor_get(v_d_x27_3740_, 1);
v_lowerBounds_3743_ = lean_ctor_get(v_d_x27_3740_, 2);
v_upperBounds_3744_ = lean_ctor_get(v_d_x27_3740_, 3);
v_lowerExact_3745_ = lean_ctor_get_uint8(v_d_x27_3740_, sizeof(void*)*4);
v_upperExact_3746_ = lean_ctor_get_uint8(v_d_x27_3740_, sizeof(void*)*4 + 1);
v_isSharedCheck_3761_ = !lean_is_exclusive(v_d_x27_3740_);
if (v_isSharedCheck_3761_ == 0)
{
v___x_3748_ = v_d_x27_3740_;
v_isShared_3749_ = v_isSharedCheck_3761_;
goto v_resetjp_3747_;
}
else
{
lean_inc(v_upperBounds_3744_);
lean_inc(v_lowerBounds_3743_);
lean_inc(v_irrelevant_3742_);
lean_inc(v_var_3741_);
lean_dec(v_d_x27_3740_);
v___x_3748_ = lean_box(0);
v_isShared_3749_ = v_isSharedCheck_3761_;
goto v_resetjp_3747_;
}
v_resetjp_3747_:
{
lean_object* v___x_3750_; lean_object* v___x_3751_; 
lean_inc(v___x_3737_);
v___x_3750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3750_, 0, v_b_3736_);
lean_ctor_set(v___x_3750_, 1, v___x_3737_);
v___x_3751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3751_, 0, v___x_3750_);
lean_ctor_set(v___x_3751_, 1, v_upperBounds_3744_);
if (v_upperExact_3746_ == 0)
{
lean_object* v___x_3753_; 
lean_dec(v___x_3737_);
if (v_isShared_3749_ == 0)
{
lean_ctor_set(v___x_3748_, 3, v___x_3751_);
v___x_3753_ = v___x_3748_;
goto v_reusejp_3752_;
}
else
{
lean_object* v_reuseFailAlloc_3754_; 
v_reuseFailAlloc_3754_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3754_, 0, v_var_3741_);
lean_ctor_set(v_reuseFailAlloc_3754_, 1, v_irrelevant_3742_);
lean_ctor_set(v_reuseFailAlloc_3754_, 2, v_lowerBounds_3743_);
lean_ctor_set(v_reuseFailAlloc_3754_, 3, v___x_3751_);
lean_ctor_set_uint8(v_reuseFailAlloc_3754_, sizeof(void*)*4, v_lowerExact_3745_);
v___x_3753_ = v_reuseFailAlloc_3754_;
goto v_reusejp_3752_;
}
v_reusejp_3752_:
{
lean_ctor_set_uint8(v___x_3753_, sizeof(void*)*4 + 1, v___x_3738_);
return v___x_3753_;
}
}
else
{
lean_object* v___x_3755_; lean_object* v___x_3756_; uint8_t v___x_3757_; lean_object* v___x_3759_; 
v___x_3755_ = lean_nat_abs(v___x_3737_);
lean_dec(v___x_3737_);
v___x_3756_ = lean_unsigned_to_nat(1u);
v___x_3757_ = lean_nat_dec_eq(v___x_3755_, v___x_3756_);
lean_dec(v___x_3755_);
if (v_isShared_3749_ == 0)
{
lean_ctor_set(v___x_3748_, 3, v___x_3751_);
v___x_3759_ = v___x_3748_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3760_; 
v_reuseFailAlloc_3760_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3760_, 0, v_var_3741_);
lean_ctor_set(v_reuseFailAlloc_3760_, 1, v_irrelevant_3742_);
lean_ctor_set(v_reuseFailAlloc_3760_, 2, v_lowerBounds_3743_);
lean_ctor_set(v_reuseFailAlloc_3760_, 3, v___x_3751_);
lean_ctor_set_uint8(v_reuseFailAlloc_3760_, sizeof(void*)*4, v_lowerExact_3745_);
v___x_3759_ = v_reuseFailAlloc_3760_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
lean_ctor_set_uint8(v___x_3759_, sizeof(void*)*4 + 1, v___x_3757_);
return v___x_3759_;
}
}
}
}
else
{
lean_dec(v___x_3737_);
lean_dec_ref(v_b_3736_);
return v_d_x27_3740_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0___boxed(lean_object* v_upperBound_3762_, lean_object* v_b_3763_, lean_object* v___x_3764_, lean_object* v___x_3765_, lean_object* v_____r_3766_, lean_object* v_d_x27_3767_){
_start:
{
uint8_t v___x_1444__boxed_3768_; lean_object* v_res_3769_; 
v___x_1444__boxed_3768_ = lean_unbox(v___x_3765_);
v_res_3769_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3762_, v_b_3763_, v___x_3764_, v___x_1444__boxed_3768_, v_____r_3766_, v_d_x27_3767_);
lean_dec(v_upperBound_3762_);
return v_res_3769_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(lean_object* v_upperBound_3770_, lean_object* v_coeffs_3771_, lean_object* v_constraint_3772_, lean_object* v_b_3773_, lean_object* v_a_3774_, lean_object* v_b_3775_){
_start:
{
lean_object* v_a_3777_; uint8_t v___x_3781_; 
v___x_3781_ = lean_nat_dec_lt(v_a_3774_, v_upperBound_3770_);
if (v___x_3781_ == 0)
{
lean_dec(v_a_3774_);
lean_dec_ref(v_b_3773_);
lean_dec_ref(v_constraint_3772_);
return v_b_3775_;
}
else
{
lean_object* v___x_3782_; uint8_t v___x_3783_; 
v___x_3782_ = lean_array_get_size(v_b_3775_);
v___x_3783_ = lean_nat_dec_lt(v_a_3774_, v___x_3782_);
if (v___x_3783_ == 0)
{
v_a_3777_ = v_b_3775_;
goto v___jp_3776_;
}
else
{
lean_object* v___x_3784_; lean_object* v_xs_3785_; lean_object* v_v_3786_; lean_object* v___x_3787_; lean_object* v_xs_x27_3788_; lean_object* v___y_3790_; lean_object* v___x_3792_; uint8_t v___x_3793_; 
lean_inc(v_a_3774_);
v___x_3784_ = l_Lean_Omega_IntList_get(v_coeffs_3771_, v_a_3774_);
v_xs_3785_ = lean_ensure_exclusive_array(v_b_3775_);
v_v_3786_ = lean_array_fget_borrowed(v_xs_3785_, v_a_3774_);
v___x_3787_ = lean_box(0);
v_xs_x27_3788_ = lean_array_fset_exclusive_no_dec(v_xs_3785_, v_a_3774_, v___x_3787_);
v___x_3792_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v___x_3793_ = lean_int_dec_eq(v___x_3784_, v___x_3792_);
if (v___x_3793_ == 0)
{
lean_object* v___x_3794_; lean_object* v_lowerBound_3795_; 
lean_inc_ref(v_constraint_3772_);
lean_inc(v___x_3784_);
v___x_3794_ = l_Lean_Omega_Constraint_scale(v___x_3784_, v_constraint_3772_);
v_lowerBound_3795_ = lean_ctor_get(v___x_3794_, 0);
if (!lean_is_scalar(v_lowerBound_3795_))
{
lean_object* v_upperBound_3798_; lean_object* v___x_3800_; uint8_t v_isShared_3801_; uint8_t v_isSharedCheck_3825_; 
v_upperBound_3798_ = lean_ctor_get(v___x_3794_, 1);
v_isSharedCheck_3825_ = !lean_is_exclusive(v___x_3794_);
if (v_isSharedCheck_3825_ == 0)
{
lean_object* v_unused_3826_; 
v_unused_3826_ = lean_ctor_get(v___x_3794_, 0);
lean_dec(v_unused_3826_);
v___x_3800_ = v___x_3794_;
v_isShared_3801_ = v_isSharedCheck_3825_;
goto v_resetjp_3799_;
}
else
{
lean_inc(v_upperBound_3798_);
lean_dec(v___x_3794_);
v___x_3800_ = lean_box(0);
v_isShared_3801_ = v_isSharedCheck_3825_;
goto v_resetjp_3799_;
}
v_resetjp_3799_:
{
lean_object* v_var_3802_; lean_object* v_irrelevant_3803_; lean_object* v_lowerBounds_3804_; lean_object* v_upperBounds_3805_; uint8_t v_lowerExact_3806_; uint8_t v_upperExact_3807_; lean_object* v___x_3809_; uint8_t v_isShared_3810_; uint8_t v_isSharedCheck_3824_; 
v_var_3802_ = lean_ctor_get(v_v_3786_, 0);
v_irrelevant_3803_ = lean_ctor_get(v_v_3786_, 1);
v_lowerBounds_3804_ = lean_ctor_get(v_v_3786_, 2);
v_upperBounds_3805_ = lean_ctor_get(v_v_3786_, 3);
v_lowerExact_3806_ = lean_ctor_get_uint8(v_v_3786_, sizeof(void*)*4);
v_upperExact_3807_ = lean_ctor_get_uint8(v_v_3786_, sizeof(void*)*4 + 1);
v_isSharedCheck_3824_ = !lean_is_exclusive(v_v_3786_);
if (v_isSharedCheck_3824_ == 0)
{
v___x_3809_ = v_v_3786_;
v_isShared_3810_ = v_isSharedCheck_3824_;
goto v_resetjp_3808_;
}
else
{
lean_inc(v_upperBounds_3805_);
lean_inc(v_lowerBounds_3804_);
lean_inc(v_irrelevant_3803_);
lean_inc(v_var_3802_);
lean_dec(v_v_3786_);
v___x_3809_ = lean_box(0);
v_isShared_3810_ = v_isSharedCheck_3824_;
goto v_resetjp_3808_;
}
v_resetjp_3808_:
{
lean_object* v___x_3812_; 
lean_inc(v___x_3784_);
lean_inc_ref(v_b_3773_);
if (v_isShared_3801_ == 0)
{
lean_ctor_set(v___x_3800_, 1, v___x_3784_);
lean_ctor_set(v___x_3800_, 0, v_b_3773_);
v___x_3812_ = v___x_3800_;
goto v_reusejp_3811_;
}
else
{
lean_object* v_reuseFailAlloc_3823_; 
v_reuseFailAlloc_3823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3823_, 0, v_b_3773_);
lean_ctor_set(v_reuseFailAlloc_3823_, 1, v___x_3784_);
v___x_3812_ = v_reuseFailAlloc_3823_;
goto v_reusejp_3811_;
}
v_reusejp_3811_:
{
lean_object* v___x_3813_; uint8_t v___y_3815_; 
v___x_3813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3813_, 0, v___x_3812_);
lean_ctor_set(v___x_3813_, 1, v_lowerBounds_3804_);
if (v_lowerExact_3806_ == 0)
{
v___y_3815_ = v___x_3793_;
goto v___jp_3814_;
}
else
{
lean_object* v___x_3820_; lean_object* v___x_3821_; uint8_t v___x_3822_; 
v___x_3820_ = lean_nat_abs(v___x_3784_);
v___x_3821_ = lean_unsigned_to_nat(1u);
v___x_3822_ = lean_nat_dec_eq(v___x_3820_, v___x_3821_);
lean_dec(v___x_3820_);
v___y_3815_ = v___x_3822_;
goto v___jp_3814_;
}
v___jp_3814_:
{
lean_object* v___x_3817_; 
if (v_isShared_3810_ == 0)
{
lean_ctor_set(v___x_3809_, 2, v___x_3813_);
v___x_3817_ = v___x_3809_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3819_; 
v_reuseFailAlloc_3819_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3819_, 0, v_var_3802_);
lean_ctor_set(v_reuseFailAlloc_3819_, 1, v_irrelevant_3803_);
lean_ctor_set(v_reuseFailAlloc_3819_, 2, v___x_3813_);
lean_ctor_set(v_reuseFailAlloc_3819_, 3, v_upperBounds_3805_);
lean_ctor_set_uint8(v_reuseFailAlloc_3819_, sizeof(void*)*4 + 1, v_upperExact_3807_);
v___x_3817_ = v_reuseFailAlloc_3819_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
lean_object* v___x_3818_; 
lean_ctor_set_uint8(v___x_3817_, sizeof(void*)*4, v___y_3815_);
lean_inc_ref(v_b_3773_);
v___x_3818_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3798_, v_b_3773_, v___x_3784_, v___x_3793_, v___x_3787_, v___x_3817_);
lean_dec(v_upperBound_3798_);
v___y_3790_ = v___x_3818_;
goto v___jp_3789_;
}
}
}
}
}
}
else
{
lean_object* v_upperBound_3796_; lean_object* v___x_3797_; 
v_upperBound_3796_ = lean_ctor_get(v___x_3794_, 1);
lean_inc(v_upperBound_3796_);
lean_dec_ref(v___x_3794_);
lean_inc_ref(v_b_3773_);
v___x_3797_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___lam__0(v_upperBound_3796_, v_b_3773_, v___x_3784_, v___x_3793_, v___x_3787_, v_v_3786_);
lean_dec(v_upperBound_3796_);
v___y_3790_ = v___x_3797_;
goto v___jp_3789_;
}
}
else
{
lean_object* v_var_3827_; lean_object* v_irrelevant_3828_; lean_object* v_lowerBounds_3829_; lean_object* v_upperBounds_3830_; uint8_t v_lowerExact_3831_; uint8_t v_upperExact_3832_; lean_object* v___x_3834_; uint8_t v_isShared_3835_; uint8_t v_isSharedCheck_3840_; 
lean_dec(v___x_3784_);
v_var_3827_ = lean_ctor_get(v_v_3786_, 0);
v_irrelevant_3828_ = lean_ctor_get(v_v_3786_, 1);
v_lowerBounds_3829_ = lean_ctor_get(v_v_3786_, 2);
v_upperBounds_3830_ = lean_ctor_get(v_v_3786_, 3);
v_lowerExact_3831_ = lean_ctor_get_uint8(v_v_3786_, sizeof(void*)*4);
v_upperExact_3832_ = lean_ctor_get_uint8(v_v_3786_, sizeof(void*)*4 + 1);
v_isSharedCheck_3840_ = !lean_is_exclusive(v_v_3786_);
if (v_isSharedCheck_3840_ == 0)
{
v___x_3834_ = v_v_3786_;
v_isShared_3835_ = v_isSharedCheck_3840_;
goto v_resetjp_3833_;
}
else
{
lean_inc(v_upperBounds_3830_);
lean_inc(v_lowerBounds_3829_);
lean_inc(v_irrelevant_3828_);
lean_inc(v_var_3827_);
lean_dec(v_v_3786_);
v___x_3834_ = lean_box(0);
v_isShared_3835_ = v_isSharedCheck_3840_;
goto v_resetjp_3833_;
}
v_resetjp_3833_:
{
lean_object* v___x_3836_; lean_object* v___x_3838_; 
lean_inc_ref(v_b_3773_);
v___x_3836_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3836_, 0, v_b_3773_);
lean_ctor_set(v___x_3836_, 1, v_irrelevant_3828_);
if (v_isShared_3835_ == 0)
{
lean_ctor_set(v___x_3834_, 1, v___x_3836_);
v___x_3838_ = v___x_3834_;
goto v_reusejp_3837_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v_var_3827_);
lean_ctor_set(v_reuseFailAlloc_3839_, 1, v___x_3836_);
lean_ctor_set(v_reuseFailAlloc_3839_, 2, v_lowerBounds_3829_);
lean_ctor_set(v_reuseFailAlloc_3839_, 3, v_upperBounds_3830_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, sizeof(void*)*4, v_lowerExact_3831_);
lean_ctor_set_uint8(v_reuseFailAlloc_3839_, sizeof(void*)*4 + 1, v_upperExact_3832_);
v___x_3838_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3837_;
}
v_reusejp_3837_:
{
v___y_3790_ = v___x_3838_;
goto v___jp_3789_;
}
}
}
v___jp_3789_:
{
lean_object* v___x_3791_; 
v___x_3791_ = lean_array_fset(v_xs_x27_3788_, v_a_3774_, v___y_3790_);
v_a_3777_ = v___x_3791_;
goto v___jp_3776_;
}
}
}
v___jp_3776_:
{
lean_object* v___x_3778_; lean_object* v___x_3779_; 
v___x_3778_ = lean_unsigned_to_nat(1u);
v___x_3779_ = lean_nat_add(v_a_3774_, v___x_3778_);
lean_dec(v_a_3774_);
v_a_3774_ = v___x_3779_;
v_b_3775_ = v_a_3777_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg___boxed(lean_object* v_upperBound_3841_, lean_object* v_coeffs_3842_, lean_object* v_constraint_3843_, lean_object* v_b_3844_, lean_object* v_a_3845_, lean_object* v_b_3846_){
_start:
{
lean_object* v_res_3847_; 
v_res_3847_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_upperBound_3841_, v_coeffs_3842_, v_constraint_3843_, v_b_3844_, v_a_3845_, v_b_3846_);
lean_dec(v_coeffs_3842_);
lean_dec(v_upperBound_3841_);
return v_res_3847_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(lean_object* v_n_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_){
_start:
{
if (!lean_is_scalar(v_a_3849_))
{
lean_object* v_value_3852_; lean_object* v_tail_3853_; lean_object* v_coeffs_3854_; lean_object* v_constraint_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; 
v_value_3852_ = lean_ctor_get(v_a_3849_, 1);
lean_inc(v_value_3852_);
v_tail_3853_ = lean_ctor_get(v_a_3849_, 2);
lean_inc(v_tail_3853_);
lean_dec_ref_known(v_a_3849_, 3);
v_coeffs_3854_ = lean_ctor_get(v_value_3852_, 0);
lean_inc(v_coeffs_3854_);
v_constraint_3855_ = lean_ctor_get(v_value_3852_, 1);
lean_inc_ref(v_constraint_3855_);
v___x_3856_ = lean_unsigned_to_nat(0u);
v___x_3857_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_n_3848_, v_coeffs_3854_, v_constraint_3855_, v_value_3852_, v___x_3856_, v_a_3850_);
lean_dec(v_coeffs_3854_);
v_a_3849_ = v_tail_3853_;
v_a_3850_ = v___x_3857_;
goto _start;
}
else
{
lean_object* v___x_3851_; 
v___x_3851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3851_, 0, v_a_3850_);
return v___x_3851_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1___boxed(lean_object* v_n_3859_, lean_object* v_a_3860_, lean_object* v_a_3861_){
_start:
{
lean_object* v_res_3862_; 
v_res_3862_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(v_n_3859_, v_a_3860_, v_a_3861_);
lean_dec(v_n_3859_);
return v_res_3862_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(lean_object* v_n_3863_, lean_object* v_as_3864_, size_t v_sz_3865_, size_t v_i_3866_, lean_object* v_b_3867_){
_start:
{
uint8_t v___x_3868_; 
v___x_3868_ = lean_usize_dec_lt(v_i_3866_, v_sz_3865_);
if (v___x_3868_ == 0)
{
return v_b_3867_;
}
else
{
lean_object* v_a_3869_; lean_object* v___x_3870_; 
v_a_3869_ = lean_array_uget_borrowed(v_as_3864_, v_i_3866_);
lean_inc(v_a_3869_);
v___x_3870_ = l___private_Std_Data_DHashMap_Internal_AssocList_Basic_0__Std_DHashMap_Internal_AssocList_forInStep_go___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__1(v_n_3863_, v_a_3869_, v_b_3867_);
if (lean_ptr_tag(v___x_3870_) == 0)
{
lean_object* v_a_3871_; 
v_a_3871_ = lean_ctor_get(v___x_3870_, 0);
lean_inc(v_a_3871_);
lean_dec_ref_known(v___x_3870_, 1);
return v_a_3871_;
}
else
{
lean_object* v_a_3872_; size_t v___x_3873_; size_t v___x_3874_; 
v_a_3872_ = lean_ctor_get(v___x_3870_, 0);
lean_inc(v_a_3872_);
lean_dec_ref_known(v___x_3870_, 1);
v___x_3873_ = ((size_t)1ULL);
v___x_3874_ = lean_usize_add(v_i_3866_, v___x_3873_);
v_i_3866_ = v___x_3874_;
v_b_3867_ = v_a_3872_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3___boxed(lean_object* v_n_3876_, lean_object* v_as_3877_, lean_object* v_sz_3878_, lean_object* v_i_3879_, lean_object* v_b_3880_){
_start:
{
size_t v_sz_boxed_3881_; size_t v_i_boxed_3882_; lean_object* v_res_3883_; 
v_sz_boxed_3881_ = lean_unbox_usize(v_sz_3878_);
lean_dec(v_sz_3878_);
v_i_boxed_3882_ = lean_unbox_usize(v_i_3879_);
lean_dec(v_i_3879_);
v_res_3883_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(v_n_3876_, v_as_3877_, v_sz_boxed_3881_, v_i_boxed_3882_, v_b_3880_);
lean_dec_ref(v_as_3877_);
lean_dec(v_n_3876_);
return v_res_3883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData(lean_object* v_p_3886_){
_start:
{
lean_object* v_constraints_3887_; lean_object* v_numVars_3888_; lean_object* v_buckets_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v_data_3892_; size_t v_sz_3893_; size_t v___x_3894_; lean_object* v___x_3895_; 
v_constraints_3887_ = lean_ctor_get(v_p_3886_, 2);
lean_inc_ref(v_constraints_3887_);
v_numVars_3888_ = lean_ctor_get(v_p_3886_, 1);
lean_inc_n(v_numVars_3888_, 2);
lean_dec_ref(v_p_3886_);
v_buckets_3889_ = lean_ctor_get(v_constraints_3887_, 1);
lean_inc_ref(v_buckets_3889_);
lean_dec_ref(v_constraints_3887_);
v___x_3890_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0));
v___x_3891_ = l_List_range(v_numVars_3888_);
v_data_3892_ = l_List_foldl___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__2(v___x_3890_, v___x_3891_);
lean_dec(v___x_3891_);
v_sz_3893_ = lean_array_size(v_buckets_3889_);
v___x_3894_ = ((size_t)0ULL);
v___x_3895_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__3(v_numVars_3888_, v_buckets_3889_, v_sz_3893_, v___x_3894_, v_data_3892_);
lean_dec_ref(v_buckets_3889_);
lean_dec(v_numVars_3888_);
return v___x_3895_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0(lean_object* v_upperBound_3896_, lean_object* v_coeffs_3897_, lean_object* v_constraint_3898_, lean_object* v_b_3899_, lean_object* v_inst_3900_, lean_object* v_R_3901_, lean_object* v_a_3902_, lean_object* v_b_3903_, lean_object* v_c_3904_){
_start:
{
lean_object* v___x_3905_; 
v___x_3905_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___redArg(v_upperBound_3896_, v_coeffs_3897_, v_constraint_3898_, v_b_3899_, v_a_3902_, v_b_3903_);
return v___x_3905_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0___boxed(lean_object* v_upperBound_3906_, lean_object* v_coeffs_3907_, lean_object* v_constraint_3908_, lean_object* v_b_3909_, lean_object* v_inst_3910_, lean_object* v_R_3911_, lean_object* v_a_3912_, lean_object* v_b_3913_, lean_object* v_c_3914_){
_start:
{
lean_object* v_res_3915_; 
v_res_3915_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData_spec__0(v_upperBound_3906_, v_coeffs_3907_, v_constraint_3908_, v_b_3909_, v_inst_3910_, v_R_3911_, v_a_3912_, v_b_3913_, v_c_3914_);
lean_dec(v_coeffs_3907_);
lean_dec(v_upperBound_3906_);
return v_res_3915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(lean_object* v_cls_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_, lean_object* v___y_3923_){
_start:
{
lean_object* v_toCold_3925_; lean_object* v_options_3926_; uint8_t v_hasTrace_3927_; 
v_toCold_3925_ = lean_ctor_get(v___y_3922_, 0);
v_options_3926_ = lean_ctor_get(v_toCold_3925_, 2);
v_hasTrace_3927_ = lean_ctor_get_uint8(v_options_3926_, sizeof(void*)*1);
if (v_hasTrace_3927_ == 0)
{
uint8_t v_tag_3928_; lean_object* v___x_3929_; 
lean_dec(v_cls_3919_);
v_tag_3928_ = 0;
v___x_3929_ = lean_box(v_hasTrace_3927_);
struct lean_results_1 _res = {v___x_3929_, v_tag_3928_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; uint8_t v___x_3933_; uint8_t v_tag_3934_; lean_object* v___x_3935_; 
v_inheritedTraceOptions_3930_ = lean_ctor_get(v_toCold_3925_, 11);
v___x_3931_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1));
v___x_3932_ = l_Lean_Name_append(v___x_3931_, v_cls_3919_);
v___x_3933_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3930_, v_options_3926_, v___x_3932_);
lean_dec(v___x_3932_);
v_tag_3934_ = 0;
v___x_3935_ = lean_box(v___x_3933_);
struct lean_results_1 _res = {v___x_3935_, v_tag_3934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___boxed(lean_object* v_cls_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_, lean_object* v___y_3941_){
_start:
{
lean_object* v_res_3942_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(v_cls_3936_, v___y_3937_, v___y_3938_, v___y_3939_, v___y_3940_);
v_res_3942_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3942_, 0, _res.v0);
}
lean_dec(v___y_3940_);
lean_dec_ref(v___y_3939_);
lean_dec(v___y_3938_);
lean_dec_ref(v___y_3937_);
return v_res_3942_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(lean_object* v___x_3943_, lean_object* v_fst_3944_, lean_object* v_snd_3945_, lean_object* v_fst_3946_, lean_object* v_____r_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_){
_start:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; lean_object* v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; uint8_t v_tag_3958_; 
v___x_3953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3953_, 0, v___x_3943_);
v___x_3954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3954_, 0, v_fst_3944_);
lean_ctor_set(v___x_3954_, 1, v_snd_3945_);
v___x_3955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3955_, 0, v_fst_3946_);
lean_ctor_set(v___x_3955_, 1, v___x_3954_);
v___x_3956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3956_, 0, v___x_3953_);
lean_ctor_set(v___x_3956_, 1, v___x_3955_);
v___x_3957_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3957_, 0, v___x_3956_);
v_tag_3958_ = 0;
struct lean_results_1 _res = {v___x_3957_, v_tag_3958_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0___boxed(lean_object* v___x_3959_, lean_object* v_fst_3960_, lean_object* v_snd_3961_, lean_object* v_fst_3962_, lean_object* v_____r_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_){
_start:
{
lean_object* v_res_3969_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_3959_, v_fst_3960_, v_snd_3961_, v_fst_3962_, v_____r_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_);
v_res_3969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3969_, 0, _res.v0);
}
lean_dec(v___y_3967_);
lean_dec_ref(v___y_3966_);
lean_dec(v___y_3965_);
lean_dec_ref(v___y_3964_);
return v_res_3969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(lean_object* v_cls_3972_, lean_object* v_msg_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_){
_start:
{
lean_object* v_ref_3979_; lean_object* v___y_3980_; uint8_t v___y_3981_; lean_object* v___x_3982_; lean_object* v_traceState_3983_; lean_object* v_env_3984_; lean_object* v_nextMacroScope_3985_; lean_object* v_ngen_3986_; lean_object* v_auxDeclNGen_3987_; lean_object* v_cache_3988_; lean_object* v_recordedDeps_3989_; lean_object* v_messages_3990_; lean_object* v_infoState_3991_; lean_object* v_snapshotTasks_3992_; lean_object* v___x_3994_; uint8_t v_isShared_3995_; uint8_t v_isSharedCheck_4020_; 
v_ref_3979_ = lean_ctor_get(v___y_3976_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_);
v___y_3980_ = _res.v0;
v___y_3981_ = _res.v1;
}
v___x_3982_ = lean_st_ref_take(v___y_3977_);
v_traceState_3983_ = lean_ctor_get(v___x_3982_, 4);
v_env_3984_ = lean_ctor_get(v___x_3982_, 0);
v_nextMacroScope_3985_ = lean_ctor_get(v___x_3982_, 1);
v_ngen_3986_ = lean_ctor_get(v___x_3982_, 2);
v_auxDeclNGen_3987_ = lean_ctor_get(v___x_3982_, 3);
v_cache_3988_ = lean_ctor_get(v___x_3982_, 5);
v_recordedDeps_3989_ = lean_ctor_get(v___x_3982_, 6);
v_messages_3990_ = lean_ctor_get(v___x_3982_, 7);
v_infoState_3991_ = lean_ctor_get(v___x_3982_, 8);
v_snapshotTasks_3992_ = lean_ctor_get(v___x_3982_, 9);
v_isSharedCheck_4020_ = !lean_is_exclusive(v___x_3982_);
if (v_isSharedCheck_4020_ == 0)
{
v___x_3994_ = v___x_3982_;
v_isShared_3995_ = v_isSharedCheck_4020_;
goto v_resetjp_3993_;
}
else
{
lean_inc(v_snapshotTasks_3992_);
lean_inc(v_infoState_3991_);
lean_inc(v_messages_3990_);
lean_inc(v_recordedDeps_3989_);
lean_inc(v_cache_3988_);
lean_inc(v_traceState_3983_);
lean_inc(v_auxDeclNGen_3987_);
lean_inc(v_ngen_3986_);
lean_inc(v_nextMacroScope_3985_);
lean_inc(v_env_3984_);
lean_dec(v___x_3982_);
v___x_3994_ = lean_box(0);
v_isShared_3995_ = v_isSharedCheck_4020_;
goto v_resetjp_3993_;
}
v_resetjp_3993_:
{
uint64_t v_tid_3996_; lean_object* v_traces_3997_; lean_object* v___x_3999_; uint8_t v_isShared_4000_; uint8_t v_isSharedCheck_4019_; 
v_tid_3996_ = lean_ctor_get_uint64(v_traceState_3983_, sizeof(void*)*1);
v_traces_3997_ = lean_ctor_get(v_traceState_3983_, 0);
v_isSharedCheck_4019_ = !lean_is_exclusive(v_traceState_3983_);
if (v_isSharedCheck_4019_ == 0)
{
v___x_3999_ = v_traceState_3983_;
v_isShared_4000_ = v_isSharedCheck_4019_;
goto v_resetjp_3998_;
}
else
{
lean_inc(v_traces_3997_);
lean_dec(v_traceState_3983_);
v___x_3999_ = lean_box(0);
v_isShared_4000_ = v_isSharedCheck_4019_;
goto v_resetjp_3998_;
}
v_resetjp_3998_:
{
lean_object* v___x_4001_; lean_object* v___x_4002_; double v___x_4003_; uint8_t v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4012_; 
v___x_4001_ = lean_box(0);
v___x_4002_ = lean_box(0);
v___x_4003_ = lean_float_of_bits(0ULL);
v___x_4004_ = 0;
v___x_4005_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_4006_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4006_, 0, v_cls_3972_);
lean_ctor_set(v___x_4006_, 1, v___x_4002_);
lean_ctor_set(v___x_4006_, 2, v___x_4005_);
lean_ctor_set_float(v___x_4006_, sizeof(void*)*3, v___x_4003_);
lean_ctor_set_float(v___x_4006_, sizeof(void*)*3 + 8, v___x_4003_);
lean_ctor_set_uint8(v___x_4006_, sizeof(void*)*3 + 16, v___x_4004_);
v___x_4007_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0));
v___x_4008_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4008_, 0, v___x_4006_);
lean_ctor_set(v___x_4008_, 1, v___y_3980_);
lean_ctor_set(v___x_4008_, 2, v___x_4007_);
lean_inc(v_ref_3979_);
v___x_4009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4009_, 0, v_ref_3979_);
lean_ctor_set(v___x_4009_, 1, v___x_4008_);
v___x_4010_ = l_Lean_PersistentArray_push___redArg(v_traces_3997_, v___x_4009_);
if (v_isShared_4000_ == 0)
{
lean_ctor_set(v___x_3999_, 0, v___x_4010_);
v___x_4012_ = v___x_3999_;
goto v_reusejp_4011_;
}
else
{
lean_object* v_reuseFailAlloc_4018_; 
v_reuseFailAlloc_4018_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4018_, 0, v___x_4010_);
lean_ctor_set_uint64(v_reuseFailAlloc_4018_, sizeof(void*)*1, v_tid_3996_);
v___x_4012_ = v_reuseFailAlloc_4018_;
goto v_reusejp_4011_;
}
v_reusejp_4011_:
{
lean_object* v___x_4014_; 
if (v_isShared_3995_ == 0)
{
lean_ctor_set(v___x_3994_, 4, v___x_4012_);
v___x_4014_ = v___x_3994_;
goto v_reusejp_4013_;
}
else
{
lean_object* v_reuseFailAlloc_4017_; 
v_reuseFailAlloc_4017_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4017_, 0, v_env_3984_);
lean_ctor_set(v_reuseFailAlloc_4017_, 1, v_nextMacroScope_3985_);
lean_ctor_set(v_reuseFailAlloc_4017_, 2, v_ngen_3986_);
lean_ctor_set(v_reuseFailAlloc_4017_, 3, v_auxDeclNGen_3987_);
lean_ctor_set(v_reuseFailAlloc_4017_, 4, v___x_4012_);
lean_ctor_set(v_reuseFailAlloc_4017_, 5, v_cache_3988_);
lean_ctor_set(v_reuseFailAlloc_4017_, 6, v_recordedDeps_3989_);
lean_ctor_set(v_reuseFailAlloc_4017_, 7, v_messages_3990_);
lean_ctor_set(v_reuseFailAlloc_4017_, 8, v_infoState_3991_);
lean_ctor_set(v_reuseFailAlloc_4017_, 9, v_snapshotTasks_3992_);
v___x_4014_ = v_reuseFailAlloc_4017_;
goto v_reusejp_4013_;
}
v_reusejp_4013_:
{
lean_object* v___x_4015_; uint8_t v_tag_4016_; 
v___x_4015_ = lean_st_ref_put(v___y_3977_, v___x_4014_);
v_tag_4016_ = 0;
struct lean_results_1 _res = {v___x_4001_, v_tag_4016_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___boxed(lean_object* v_cls_4021_, lean_object* v_msg_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_){
_start:
{
lean_object* v_res_4028_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4021_, v_msg_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_);
v_res_4028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4028_, 0, _res.v0);
}
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
lean_dec(v___y_4024_);
lean_dec_ref(v___y_4023_);
return v_res_4028_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v_cls_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; 
v_cls_4029_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4030_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0___closed__1));
v___x_4031_ = l_Lean_Name_append(v___x_4030_, v_cls_4029_);
return v___x_4031_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4033_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__1));
v___x_4034_ = l_Lean_stringToMessageData(v___x_4033_);
return v___x_4034_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(lean_object* v_upperBound_4035_, lean_object* v___y_4036_, lean_object* v_a_4037_, lean_object* v_b_4038_, lean_object* v___y_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_){
_start:
{
lean_object* v_a_4045_; lean_object* v___y_4051_; uint8_t v___x_4058_; 
v___x_4058_ = lean_nat_dec_lt(v_a_4037_, v_upperBound_4035_);
if (v___x_4058_ == 0)
{
uint8_t v_tag_4059_; 
lean_dec(v_a_4037_);
v_tag_4059_ = 0;
struct lean_results_1 _res = {v_b_4038_, v_tag_4059_};
return _res;
}
else
{
lean_object* v_snd_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4123_; 
v_snd_4060_ = lean_ctor_get(v_b_4038_, 1);
v_isSharedCheck_4123_ = !lean_is_exclusive(v_b_4038_);
if (v_isSharedCheck_4123_ == 0)
{
lean_object* v_unused_4124_; 
v_unused_4124_ = lean_ctor_get(v_b_4038_, 0);
lean_dec(v_unused_4124_);
v___x_4062_ = v_b_4038_;
v_isShared_4063_ = v_isSharedCheck_4123_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_snd_4060_);
lean_dec(v_b_4038_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4123_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
lean_object* v_snd_4064_; lean_object* v_fst_4065_; lean_object* v___x_4067_; uint8_t v_isShared_4068_; uint8_t v_isSharedCheck_4122_; 
v_snd_4064_ = lean_ctor_get(v_snd_4060_, 1);
v_fst_4065_ = lean_ctor_get(v_snd_4060_, 0);
v_isSharedCheck_4122_ = !lean_is_exclusive(v_snd_4060_);
if (v_isSharedCheck_4122_ == 0)
{
v___x_4067_ = v_snd_4060_;
v_isShared_4068_ = v_isSharedCheck_4122_;
goto v_resetjp_4066_;
}
else
{
lean_inc(v_snd_4064_);
lean_inc(v_fst_4065_);
lean_dec(v_snd_4060_);
v___x_4067_ = lean_box(0);
v_isShared_4068_ = v_isSharedCheck_4122_;
goto v_resetjp_4066_;
}
v_resetjp_4066_:
{
lean_object* v_fst_4069_; lean_object* v_snd_4070_; lean_object* v___x_4072_; uint8_t v_isShared_4073_; uint8_t v_isSharedCheck_4121_; 
v_fst_4069_ = lean_ctor_get(v_snd_4064_, 0);
v_snd_4070_ = lean_ctor_get(v_snd_4064_, 1);
v_isSharedCheck_4121_ = !lean_is_exclusive(v_snd_4064_);
if (v_isSharedCheck_4121_ == 0)
{
v___x_4072_ = v_snd_4064_;
v_isShared_4073_ = v_isSharedCheck_4121_;
goto v_resetjp_4071_;
}
else
{
lean_inc(v_snd_4070_);
lean_inc(v_fst_4069_);
lean_dec(v_snd_4064_);
v___x_4072_ = lean_box(0);
v_isShared_4073_ = v_isSharedCheck_4121_;
goto v_resetjp_4071_;
}
v_resetjp_4071_:
{
lean_object* v___x_4074_; lean_object* v_bestIdx_4085_; lean_object* v_cls_4086_; lean_object* v___x_4087_; uint8_t v___x_4091_; lean_object* v___x_4092_; uint8_t v___x_4093_; 
v___x_4074_ = lean_box(0);
v_bestIdx_4085_ = lean_unsigned_to_nat(0u);
v_cls_4086_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4087_ = lean_array_fget_borrowed(v___y_4036_, v_a_4037_);
v___x_4091_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v___x_4087_);
v___x_4092_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v___x_4087_);
v___x_4093_ = lean_nat_dec_eq(v___x_4092_, v_bestIdx_4085_);
if (v___x_4093_ == 0)
{
uint8_t v___x_4120_; 
v___x_4120_ = lean_unbox(v_snd_4070_);
if (v___x_4120_ == 0)
{
if (v___x_4091_ == 0)
{
goto v___jp_4117_;
}
else
{
lean_del_object(v___x_4072_);
lean_del_object(v___x_4067_);
lean_del_object(v___x_4062_);
goto v___jp_4094_;
}
}
else
{
goto v___jp_4117_;
}
}
else
{
lean_del_object(v___x_4072_);
lean_del_object(v___x_4067_);
lean_del_object(v___x_4062_);
goto v___jp_4094_;
}
v___jp_4075_:
{
lean_object* v___x_4077_; 
if (v_isShared_4073_ == 0)
{
v___x_4077_ = v___x_4072_;
goto v_reusejp_4076_;
}
else
{
lean_object* v_reuseFailAlloc_4084_; 
v_reuseFailAlloc_4084_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4084_, 0, v_fst_4069_);
lean_ctor_set(v_reuseFailAlloc_4084_, 1, v_snd_4070_);
v___x_4077_ = v_reuseFailAlloc_4084_;
goto v_reusejp_4076_;
}
v_reusejp_4076_:
{
lean_object* v___x_4079_; 
if (v_isShared_4068_ == 0)
{
lean_ctor_set(v___x_4067_, 1, v___x_4077_);
v___x_4079_ = v___x_4067_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4083_; 
v_reuseFailAlloc_4083_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4083_, 0, v_fst_4065_);
lean_ctor_set(v_reuseFailAlloc_4083_, 1, v___x_4077_);
v___x_4079_ = v_reuseFailAlloc_4083_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
lean_object* v___x_4081_; 
if (v_isShared_4063_ == 0)
{
lean_ctor_set(v___x_4062_, 1, v___x_4079_);
lean_ctor_set(v___x_4062_, 0, v___x_4074_);
v___x_4081_ = v___x_4062_;
goto v_reusejp_4080_;
}
else
{
lean_object* v_reuseFailAlloc_4082_; 
v_reuseFailAlloc_4082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4082_, 0, v___x_4074_);
lean_ctor_set(v_reuseFailAlloc_4082_, 1, v___x_4079_);
v___x_4081_ = v_reuseFailAlloc_4082_;
goto v_reusejp_4080_;
}
v_reusejp_4080_:
{
v_a_4045_ = v___x_4081_;
goto v___jp_4044_;
}
}
}
}
v___jp_4088_:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4089_ = lean_box(0);
lean_inc(v___x_4087_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_4087_, v_fst_4069_, v_snd_4070_, v_fst_4065_, v___x_4089_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_);
v___x_4090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4090_, 0, _res.v0);
}
v___y_4051_ = v___x_4090_;
goto v___jp_4050_;
}
v___jp_4094_:
{
if (v___x_4093_ == 0)
{
lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; 
lean_dec(v_snd_4070_);
lean_dec(v_fst_4069_);
lean_dec(v_fst_4065_);
v___x_4095_ = lean_box(v___x_4091_);
v___x_4096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4096_, 0, v___x_4092_);
lean_ctor_set(v___x_4096_, 1, v___x_4095_);
lean_inc(v_a_4037_);
v___x_4097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4097_, 0, v_a_4037_);
lean_ctor_set(v___x_4097_, 1, v___x_4096_);
v___x_4098_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4098_, 0, v___x_4074_);
lean_ctor_set(v___x_4098_, 1, v___x_4097_);
v_a_4045_ = v___x_4098_;
goto v___jp_4044_;
}
else
{
lean_object* v_toCold_4099_; lean_object* v_options_4100_; uint8_t v_hasTrace_4101_; 
lean_dec(v___x_4092_);
v_toCold_4099_ = lean_ctor_get(v___y_4041_, 0);
v_options_4100_ = lean_ctor_get(v_toCold_4099_, 2);
v_hasTrace_4101_ = lean_ctor_get_uint8(v_options_4100_, sizeof(void*)*1);
if (v_hasTrace_4101_ == 0)
{
goto v___jp_4088_;
}
else
{
lean_object* v_inheritedTraceOptions_4102_; lean_object* v___x_4103_; uint8_t v___x_4104_; 
v_inheritedTraceOptions_4102_ = lean_ctor_get(v_toCold_4099_, 11);
v___x_4103_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_4104_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4102_, v_options_4100_, v___x_4103_);
if (v___x_4104_ == 0)
{
goto v___jp_4088_;
}
else
{
lean_object* v_var_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___y_4111_; uint8_t v___y_4112_; 
v_var_4105_ = lean_ctor_get(v___x_4087_, 0);
v___x_4106_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4107_ = l_Nat_reprFast(v_var_4105_);
v___x_4108_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4108_, 0, v___x_4107_);
v___x_4109_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4109_, 0, v___x_4108_);
v___x_4110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4110_, 0, v___x_4106_);
lean_ctor_set(v___x_4110_, 1, v___x_4109_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4086_, v___x_4110_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_);
v___y_4111_ = _res.v0;
v___y_4112_ = _res.v1;
}
if (v___y_4112_ == 0)
{
lean_object* v___x_4113_; 
lean_inc(v___x_4087_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___lam__0(v___x_4087_, v_fst_4069_, v_snd_4070_, v_fst_4065_, v___y_4111_, v___y_4039_, v___y_4040_, v___y_4041_, v___y_4042_);
v___x_4113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4113_, 0, _res.v0);
}
v___y_4051_ = v___x_4113_;
goto v___jp_4050_;
}
else
{
uint8_t v_tag_4114_; 
lean_dec(v_snd_4070_);
lean_dec(v_fst_4069_);
lean_dec(v_fst_4065_);
lean_dec(v_a_4037_);
v_tag_4114_ = 1;
struct lean_results_1 _res = {v___y_4111_, v_tag_4114_};
return _res;
}
}
}
}
}
v___jp_4115_:
{
uint8_t v___x_4116_; 
v___x_4116_ = lean_nat_dec_lt(v___x_4092_, v_fst_4069_);
if (v___x_4116_ == 0)
{
lean_dec(v___x_4092_);
goto v___jp_4075_;
}
else
{
lean_del_object(v___x_4072_);
lean_del_object(v___x_4067_);
lean_del_object(v___x_4062_);
goto v___jp_4094_;
}
}
v___jp_4117_:
{
if (v___x_4091_ == 0)
{
uint8_t v___x_4118_; 
v___x_4118_ = lean_unbox(v_snd_4070_);
if (v___x_4118_ == 0)
{
goto v___jp_4115_;
}
else
{
lean_dec(v___x_4092_);
goto v___jp_4075_;
}
}
else
{
uint8_t v___x_4119_; 
v___x_4119_ = lean_unbox(v_snd_4070_);
if (v___x_4119_ == 0)
{
lean_dec(v___x_4092_);
goto v___jp_4075_;
}
else
{
goto v___jp_4115_;
}
}
}
}
}
}
}
v___jp_4044_:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4046_ = lean_unsigned_to_nat(1u);
v___x_4047_ = lean_nat_add(v_a_4037_, v___x_4046_);
lean_dec(v_a_4037_);
v_a_4037_ = v___x_4047_;
v_b_4038_ = v_a_4045_;
goto _start;
}
v___jp_4050_:
{
if (lean_ptr_tag(v___y_4051_) == 0)
{
lean_object* v_a_4052_; 
v_a_4052_ = lean_ctor_get(v___y_4051_, 0);
lean_inc(v_a_4052_);
lean_dec_ref_known(v___y_4051_, 1);
if (lean_obj_tag(v_a_4052_) == 0)
{
lean_object* v_a_4053_; uint8_t v_tag_4054_; 
lean_dec(v_a_4037_);
v_a_4053_ = lean_ctor_get(v_a_4052_, 0);
lean_inc(v_a_4053_);
lean_dec_ref_known(v_a_4052_, 1);
v_tag_4054_ = 0;
struct lean_results_1 _res = {v_a_4053_, v_tag_4054_};
return _res;
}
else
{
lean_object* v_a_4055_; 
v_a_4055_ = lean_ctor_get(v_a_4052_, 0);
lean_inc(v_a_4055_);
lean_dec_ref_known(v_a_4052_, 1);
v_a_4045_ = v_a_4055_;
goto v___jp_4044_;
}
}
else
{
lean_object* v_a_4056_; uint8_t v_tag_4057_; 
lean_dec(v_a_4037_);
v_a_4056_ = lean_ctor_get(v___y_4051_, 0);
lean_inc(v_a_4056_);
lean_dec_ref_known(v___y_4051_, 1);
v_tag_4057_ = 1;
struct lean_results_1 _res = {v_a_4056_, v_tag_4057_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___boxed(lean_object* v_upperBound_4125_, lean_object* v___y_4126_, lean_object* v_a_4127_, lean_object* v_b_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_){
_start:
{
lean_object* v_res_4134_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v_upperBound_4125_, v___y_4126_, v_a_4127_, v_b_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_);
v_res_4134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4134_, 0, _res.v0);
}
lean_dec(v___y_4132_);
lean_dec_ref(v___y_4131_);
lean_dec(v___y_4130_);
lean_dec_ref(v___y_4129_);
lean_dec_ref(v___y_4126_);
lean_dec(v_upperBound_4125_);
return v_res_4134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(lean_object* v_as_4135_, size_t v_i_4136_, size_t v_stop_4137_, lean_object* v_b_4138_){
_start:
{
lean_object* v___y_4140_; uint8_t v___x_4144_; 
v___x_4144_ = lean_usize_dec_eq(v_i_4136_, v_stop_4137_);
if (v___x_4144_ == 0)
{
lean_object* v___x_4145_; uint8_t v___x_4146_; 
v___x_4145_ = lean_array_uget_borrowed(v_as_4135_, v_i_4136_);
v___x_4146_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_isEmpty(v___x_4145_);
if (v___x_4146_ == 0)
{
lean_object* v___x_4147_; 
lean_inc(v___x_4145_);
v___x_4147_ = lean_array_push(v_b_4138_, v___x_4145_);
v___y_4140_ = v___x_4147_;
goto v___jp_4139_;
}
else
{
v___y_4140_ = v_b_4138_;
goto v___jp_4139_;
}
}
else
{
return v_b_4138_;
}
v___jp_4139_:
{
size_t v___x_4141_; size_t v___x_4142_; 
v___x_4141_ = ((size_t)1ULL);
v___x_4142_ = lean_usize_add(v_i_4136_, v___x_4141_);
v_i_4136_ = v___x_4142_;
v_b_4138_ = v___y_4140_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4___boxed(lean_object* v_as_4148_, lean_object* v_i_4149_, lean_object* v_stop_4150_, lean_object* v_b_4151_){
_start:
{
size_t v_i_boxed_4152_; size_t v_stop_boxed_4153_; lean_object* v_res_4154_; 
v_i_boxed_4152_ = lean_unbox_usize(v_i_4149_);
lean_dec(v_i_4149_);
v_stop_boxed_4153_ = lean_unbox_usize(v_stop_4150_);
lean_dec(v_stop_4150_);
v_res_4154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(v_as_4148_, v_i_boxed_4152_, v_stop_boxed_4153_, v_b_4151_);
lean_dec_ref(v_as_4148_);
return v_res_4154_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3(lean_object* v_a_4163_, lean_object* v_a_4164_){
_start:
{
if (!lean_is_scalar(v_a_4163_))
{
lean_object* v_head_4166_; lean_object* v_snd_4167_; lean_object* v_tail_4168_; lean_object* v___x_4170_; uint8_t v_isShared_4171_; uint8_t v_isSharedCheck_4215_; 
v_head_4166_ = lean_ctor_get(v_a_4163_, 0);
lean_inc(v_head_4166_);
v_snd_4167_ = lean_ctor_get(v_head_4166_, 1);
lean_inc(v_snd_4167_);
v_tail_4168_ = lean_ctor_get(v_a_4163_, 1);
v_isSharedCheck_4215_ = !lean_is_exclusive(v_a_4163_);
if (v_isSharedCheck_4215_ == 0)
{
lean_object* v_unused_4216_; 
v_unused_4216_ = lean_ctor_get(v_a_4163_, 0);
lean_dec(v_unused_4216_);
v___x_4170_ = v_a_4163_;
v_isShared_4171_ = v_isSharedCheck_4215_;
goto v_resetjp_4169_;
}
else
{
lean_inc(v_tail_4168_);
lean_dec(v_a_4163_);
v___x_4170_ = lean_box(0);
v_isShared_4171_ = v_isSharedCheck_4215_;
goto v_resetjp_4169_;
}
v_resetjp_4169_:
{
lean_object* v_fst_4172_; lean_object* v___x_4174_; uint8_t v_isShared_4175_; uint8_t v_isSharedCheck_4213_; 
v_fst_4172_ = lean_ctor_get(v_head_4166_, 0);
v_isSharedCheck_4213_ = !lean_is_exclusive(v_head_4166_);
if (v_isSharedCheck_4213_ == 0)
{
lean_object* v_unused_4214_; 
v_unused_4214_ = lean_ctor_get(v_head_4166_, 1);
lean_dec(v_unused_4214_);
v___x_4174_ = v_head_4166_;
v_isShared_4175_ = v_isSharedCheck_4213_;
goto v_resetjp_4173_;
}
else
{
lean_inc(v_fst_4172_);
lean_dec(v_head_4166_);
v___x_4174_ = lean_box(0);
v_isShared_4175_ = v_isSharedCheck_4213_;
goto v_resetjp_4173_;
}
v_resetjp_4173_:
{
lean_object* v_fst_4176_; lean_object* v_snd_4177_; lean_object* v___x_4179_; uint8_t v_isShared_4180_; uint8_t v_isSharedCheck_4212_; 
v_fst_4176_ = lean_ctor_get(v_snd_4167_, 0);
v_snd_4177_ = lean_ctor_get(v_snd_4167_, 1);
v_isSharedCheck_4212_ = !lean_is_exclusive(v_snd_4167_);
if (v_isSharedCheck_4212_ == 0)
{
v___x_4179_ = v_snd_4167_;
v_isShared_4180_ = v_isSharedCheck_4212_;
goto v_resetjp_4178_;
}
else
{
lean_inc(v_snd_4177_);
lean_inc(v_fst_4176_);
lean_dec(v_snd_4167_);
v___x_4179_ = lean_box(0);
v_isShared_4180_ = v_isSharedCheck_4212_;
goto v_resetjp_4178_;
}
v_resetjp_4178_:
{
lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___x_4183_; lean_object* v___x_4184_; lean_object* v___x_4186_; 
v___x_4181_ = l_Nat_reprFast(v_fst_4172_);
lean_dec(v_fst_4172_);
v___x_4182_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4182_, 0, v___x_4181_);
v___x_4183_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4183_, 0, v___x_4182_);
v___x_4184_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__2));
if (v_isShared_4180_ == 0)
{
lean_ctor_set_tag(v___x_4179_, 8);
lean_ctor_set(v___x_4179_, 1, v___x_4184_);
lean_ctor_set(v___x_4179_, 0, v___x_4183_);
v___x_4186_ = v___x_4179_;
goto v_reusejp_4185_;
}
else
{
lean_object* v_reuseFailAlloc_4211_; 
v_reuseFailAlloc_4211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4211_, 0, v___x_4183_);
lean_ctor_set(v_reuseFailAlloc_4211_, 1, v___x_4184_);
v___x_4186_ = v_reuseFailAlloc_4211_;
goto v_reusejp_4185_;
}
v_reusejp_4185_:
{
lean_object* v___x_4187_; lean_object* v___x_4189_; 
v___x_4187_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__3));
if (v_isShared_4175_ == 0)
{
lean_ctor_set_tag(v___x_4174_, 8);
lean_ctor_set(v___x_4174_, 1, v___x_4187_);
lean_ctor_set(v___x_4174_, 0, v___x_4186_);
v___x_4189_ = v___x_4174_;
goto v_reusejp_4188_;
}
else
{
lean_object* v_reuseFailAlloc_4210_; 
v_reuseFailAlloc_4210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4210_, 0, v___x_4186_);
lean_ctor_set(v_reuseFailAlloc_4210_, 1, v___x_4187_);
v___x_4189_ = v_reuseFailAlloc_4210_;
goto v_reusejp_4188_;
}
v_reusejp_4188_:
{
lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v___x_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___y_4196_; uint8_t v___x_4207_; 
v___x_4190_ = l_Nat_reprFast(v_fst_4176_);
lean_dec(v_fst_4176_);
v___x_4191_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4191_, 0, v___x_4190_);
v___x_4192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4192_, 0, v___x_4191_);
v___x_4193_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4193_, 0, v___x_4192_);
lean_ctor_set(v___x_4193_, 1, v___x_4184_);
v___x_4194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4194_, 0, v___x_4193_);
lean_ctor_set(v___x_4194_, 1, v___x_4187_);
v___x_4207_ = lean_unbox(v_snd_4177_);
lean_dec(v_snd_4177_);
if (v___x_4207_ == 0)
{
lean_object* v___x_4208_; 
v___x_4208_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3___closed__4));
v___y_4196_ = v___x_4208_;
goto v___jp_4195_;
}
else
{
lean_object* v___x_4209_; 
v___x_4209_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_proveFalse___closed__4));
v___y_4196_ = v___x_4209_;
goto v___jp_4195_;
}
v___jp_4195_:
{
lean_object* v___x_4197_; lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4204_; 
lean_inc_ref(v___y_4196_);
v___x_4197_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4197_, 0, v___y_4196_);
v___x_4198_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4198_, 0, v___x_4197_);
v___x_4199_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4199_, 0, v___x_4194_);
lean_ctor_set(v___x_4199_, 1, v___x_4198_);
v___x_4200_ = l_Lean_MessageData_paren(v___x_4199_);
v___x_4201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4201_, 0, v___x_4189_);
lean_ctor_set(v___x_4201_, 1, v___x_4200_);
v___x_4202_ = l_Lean_MessageData_paren(v___x_4201_);
if (v_isShared_4171_ == 0)
{
lean_ctor_set(v___x_4170_, 1, v_a_4164_);
lean_ctor_set(v___x_4170_, 0, v___x_4202_);
v___x_4204_ = v___x_4170_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4206_; 
v_reuseFailAlloc_4206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4206_, 0, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4206_, 1, v_a_4164_);
v___x_4204_ = v_reuseFailAlloc_4206_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
v_a_4163_ = v_tail_4168_;
v_a_4164_ = v___x_4204_;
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
lean_object* v___x_4165_; 
v___x_4165_ = l_List_reverse___redArg(v_a_4164_);
return v___x_4165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(size_t v_sz_4217_, size_t v_i_4218_, lean_object* v_bs_4219_){
_start:
{
uint8_t v___x_4220_; 
v___x_4220_ = lean_usize_dec_lt(v_i_4218_, v_sz_4217_);
if (v___x_4220_ == 0)
{
return v_bs_4219_;
}
else
{
lean_object* v_v_4221_; lean_object* v_var_4222_; lean_object* v___x_4223_; lean_object* v_bs_x27_4224_; lean_object* v___x_4225_; uint8_t v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; size_t v___x_4230_; size_t v___x_4231_; lean_object* v___x_4232_; 
v_v_4221_ = lean_array_uget(v_bs_4219_, v_i_4218_);
v_var_4222_ = lean_ctor_get(v_v_4221_, 0);
lean_inc(v_var_4222_);
v___x_4223_ = lean_unsigned_to_nat(0u);
v_bs_x27_4224_ = lean_array_uset(v_bs_4219_, v_i_4218_, v___x_4223_);
v___x_4225_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v_v_4221_);
v___x_4226_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v_v_4221_);
lean_dec(v_v_4221_);
v___x_4227_ = lean_box(v___x_4226_);
v___x_4228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4228_, 0, v___x_4225_);
lean_ctor_set(v___x_4228_, 1, v___x_4227_);
v___x_4229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4229_, 0, v_var_4222_);
lean_ctor_set(v___x_4229_, 1, v___x_4228_);
v___x_4230_ = ((size_t)1ULL);
v___x_4231_ = lean_usize_add(v_i_4218_, v___x_4230_);
v___x_4232_ = lean_array_uset(v_bs_x27_4224_, v_i_4218_, v___x_4229_);
v_i_4218_ = v___x_4231_;
v_bs_4219_ = v___x_4232_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2___boxed(lean_object* v_sz_4234_, lean_object* v_i_4235_, lean_object* v_bs_4236_){
_start:
{
size_t v_sz_boxed_4237_; size_t v_i_boxed_4238_; lean_object* v_res_4239_; 
v_sz_boxed_4237_ = lean_unbox_usize(v_sz_4234_);
lean_dec(v_sz_4234_);
v_i_boxed_4238_ = lean_unbox_usize(v_i_4235_);
lean_dec(v_i_4235_);
v_res_4239_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(v_sz_boxed_4237_, v_i_boxed_4238_, v_bs_4236_);
return v_res_4239_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1(void){
_start:
{
lean_object* v___x_4241_; lean_object* v___x_4242_; 
v___x_4241_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__0));
v___x_4242_ = l_Lean_stringToMessageData(v___x_4241_);
return v___x_4242_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4(void){
_start:
{
lean_object* v___x_4246_; lean_object* v___x_4247_; 
v___x_4246_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__3));
v___x_4247_ = l_Lean_stringToMessageData(v___x_4246_);
return v___x_4247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(lean_object* v_data_4248_, lean_object* v_a_4249_, lean_object* v_a_4250_, lean_object* v_a_4251_, lean_object* v_a_4252_){
_start:
{
lean_object* v___x_4254_; lean_object* v___y_4256_; lean_object* v___y_4257_; lean_object* v_bestIdx_4260_; lean_object* v___y_4262_; lean_object* v___y_4263_; lean_object* v___y_4264_; lean_object* v___y_4265_; lean_object* v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___y_4350_; lean_object* v___x_4368_; lean_object* v___x_4369_; uint8_t v___x_4370_; 
v___x_4254_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData_default));
v_bestIdx_4260_ = lean_unsigned_to_nat(0u);
v___x_4368_ = lean_array_get_size(v_data_4248_);
v___x_4369_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData___closed__0));
v___x_4370_ = lean_nat_dec_lt(v_bestIdx_4260_, v___x_4368_);
if (v___x_4370_ == 0)
{
v___y_4350_ = v___x_4369_;
goto v___jp_4349_;
}
else
{
size_t v___x_4371_; size_t v___x_4372_; lean_object* v___x_4373_; 
v___x_4371_ = ((size_t)0ULL);
v___x_4372_ = lean_usize_of_nat(v___x_4368_);
v___x_4373_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__4(v_data_4248_, v___x_4371_, v___x_4372_, v___x_4369_);
v___y_4350_ = v___x_4373_;
goto v___jp_4349_;
}
v___jp_4255_:
{
lean_object* v___x_4258_; uint8_t v_tag_4259_; 
v___x_4258_ = lean_array_get(v___x_4254_, v___y_4257_, v___y_4256_);
lean_dec(v___y_4256_);
lean_dec_ref(v___y_4257_);
v_tag_4259_ = 0;
struct lean_results_1 _res = {v___x_4258_, v_tag_4259_};
return _res;
}
v___jp_4261_:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; uint8_t v___x_4271_; 
v___x_4269_ = lean_array_get_borrowed(v___x_4254_, v___y_4262_, v_bestIdx_4260_);
v___x_4270_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_size(v___x_4269_);
v___x_4271_ = lean_nat_dec_eq(v___x_4270_, v_bestIdx_4260_);
if (v___x_4271_ == 0)
{
lean_object* v___x_4272_; lean_object* v___x_4273_; uint8_t v___x_4274_; lean_object* v___x_4275_; lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___y_4280_; uint8_t v___y_4281_; 
v___x_4272_ = lean_unsigned_to_nat(1u);
v___x_4273_ = lean_array_get_size(v___y_4262_);
v___x_4274_ = l_Lean_Elab_Tactic_Omega_Problem_FourierMotzkinData_exact(v___x_4269_);
v___x_4275_ = lean_box(0);
v___x_4276_ = lean_box(v___x_4274_);
v___x_4277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4277_, 0, v___x_4270_);
lean_ctor_set(v___x_4277_, 1, v___x_4276_);
v___x_4278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4278_, 0, v_bestIdx_4260_);
lean_ctor_set(v___x_4278_, 1, v___x_4277_);
v___x_4279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4279_, 0, v___x_4275_);
lean_ctor_set(v___x_4279_, 1, v___x_4278_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v___x_4273_, v___y_4262_, v___x_4272_, v___x_4279_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4280_ = _res.v0;
v___y_4281_ = _res.v1;
}
if (v___y_4281_ == 0)
{
lean_object* v_fst_4282_; 
v_fst_4282_ = lean_ctor_get(v___y_4280_, 0);
if (!lean_is_scalar(v_fst_4282_))
{
lean_object* v_val_4322_; uint8_t v_tag_4323_; 
lean_inc_ref(v_fst_4282_);
lean_dec(v___y_4280_);
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
v_val_4322_ = lean_ctor_get(v_fst_4282_, 0);
lean_inc(v_val_4322_);
lean_dec_ref_known(v_fst_4282_, 1);
v_tag_4323_ = 0;
struct lean_results_1 _res = {v_val_4322_, v_tag_4323_};
return _res;
}
else
{
lean_object* v_snd_4283_; lean_object* v___x_4285_; uint8_t v_isShared_4286_; uint8_t v_isSharedCheck_4320_; 
v_snd_4283_ = lean_ctor_get(v___y_4280_, 1);
v_isSharedCheck_4320_ = !lean_is_exclusive(v___y_4280_);
if (v_isSharedCheck_4320_ == 0)
{
lean_object* v_unused_4321_; 
v_unused_4321_ = lean_ctor_get(v___y_4280_, 0);
lean_dec(v_unused_4321_);
v___x_4285_ = v___y_4280_;
v_isShared_4286_ = v_isSharedCheck_4320_;
goto v_resetjp_4284_;
}
else
{
lean_inc(v_snd_4283_);
lean_dec(v___y_4280_);
v___x_4285_ = lean_box(0);
v_isShared_4286_ = v_isSharedCheck_4320_;
goto v_resetjp_4284_;
}
v_resetjp_4284_:
{
lean_object* v_fst_4287_; lean_object* v___x_4289_; uint8_t v_isShared_4290_; uint8_t v_isSharedCheck_4318_; 
v_fst_4287_ = lean_ctor_get(v_snd_4283_, 0);
v_isSharedCheck_4318_ = !lean_is_exclusive(v_snd_4283_);
if (v_isSharedCheck_4318_ == 0)
{
lean_object* v_unused_4319_; 
v_unused_4319_ = lean_ctor_get(v_snd_4283_, 1);
lean_dec(v_unused_4319_);
v___x_4289_ = v_snd_4283_;
v_isShared_4290_ = v_isSharedCheck_4318_;
goto v_resetjp_4288_;
}
else
{
lean_inc(v_fst_4287_);
lean_dec(v_snd_4283_);
v___x_4289_ = lean_box(0);
v_isShared_4290_ = v_isSharedCheck_4318_;
goto v_resetjp_4288_;
}
v_resetjp_4288_:
{
lean_object* v___x_4291_; 
lean_inc_ref(v___y_4264_);
lean_inc(v___y_4268_);
lean_inc_ref(v___y_4267_);
lean_inc(v___y_4266_);
lean_inc_ref(v___y_4265_);
v___x_4291_ = lean_apply_5(v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_, lean_box(0));
if (lean_ptr_tag(v___x_4291_) == 0)
{
lean_object* v_a_4292_; lean_object* v___x_4294_; uint8_t v_isShared_4295_; uint8_t v_isSharedCheck_4315_; 
v_a_4292_ = lean_ctor_get(v___x_4291_, 0);
v_isSharedCheck_4315_ = !lean_is_exclusive(v___x_4291_);
if (v_isSharedCheck_4315_ == 0)
{
v___x_4294_ = v___x_4291_;
v_isShared_4295_ = v_isSharedCheck_4315_;
goto v_resetjp_4293_;
}
else
{
lean_inc(v_a_4292_);
lean_dec(v___x_4291_);
v___x_4294_ = lean_box(0);
v_isShared_4295_ = v_isSharedCheck_4315_;
goto v_resetjp_4293_;
}
v_resetjp_4293_:
{
uint8_t v___x_4296_; 
v___x_4296_ = lean_unbox(v_a_4292_);
lean_dec(v_a_4292_);
if (v___x_4296_ == 0)
{
lean_del_object(v___x_4294_);
lean_del_object(v___x_4289_);
lean_del_object(v___x_4285_);
lean_dec(v___y_4263_);
v___y_4256_ = v_fst_4287_;
v___y_4257_ = v___y_4262_;
goto v___jp_4255_;
}
else
{
lean_object* v___x_4297_; lean_object* v_var_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4302_; 
v___x_4297_ = lean_array_get_borrowed(v___x_4254_, v___y_4262_, v_fst_4287_);
v_var_4298_ = lean_ctor_get(v___x_4297_, 0);
v___x_4299_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4300_ = l_Nat_reprFast(v_var_4298_);
if (v_isShared_4295_ == 0)
{
lean_ctor_set_tag(v___x_4294_, 3);
lean_ctor_set(v___x_4294_, 0, v___x_4300_);
v___x_4302_ = v___x_4294_;
goto v_reusejp_4301_;
}
else
{
lean_object* v_reuseFailAlloc_4314_; 
v_reuseFailAlloc_4314_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4314_, 0, v___x_4300_);
v___x_4302_ = v_reuseFailAlloc_4314_;
goto v_reusejp_4301_;
}
v_reusejp_4301_:
{
lean_object* v___x_4303_; lean_object* v___x_4305_; 
v___x_4303_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4302_);
if (v_isShared_4290_ == 0)
{
lean_ctor_set_tag(v___x_4289_, 8);
lean_ctor_set(v___x_4289_, 1, v___x_4303_);
lean_ctor_set(v___x_4289_, 0, v___x_4299_);
v___x_4305_ = v___x_4289_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4313_; 
v_reuseFailAlloc_4313_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4313_, 0, v___x_4299_);
lean_ctor_set(v_reuseFailAlloc_4313_, 1, v___x_4303_);
v___x_4305_ = v_reuseFailAlloc_4313_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
lean_object* v___x_4306_; lean_object* v___x_4308_; 
v___x_4306_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1);
if (v_isShared_4286_ == 0)
{
lean_ctor_set_tag(v___x_4285_, 8);
lean_ctor_set(v___x_4285_, 1, v___x_4306_);
lean_ctor_set(v___x_4285_, 0, v___x_4305_);
v___x_4308_ = v___x_4285_;
goto v_reusejp_4307_;
}
else
{
lean_object* v_reuseFailAlloc_4312_; 
v_reuseFailAlloc_4312_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4312_, 0, v___x_4305_);
lean_ctor_set(v_reuseFailAlloc_4312_, 1, v___x_4306_);
v___x_4308_ = v_reuseFailAlloc_4312_;
goto v_reusejp_4307_;
}
v_reusejp_4307_:
{
lean_object* v___y_4309_; uint8_t v___y_4310_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v___y_4263_, v___x_4308_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4309_ = _res.v0;
v___y_4310_ = _res.v1;
}
if (v___y_4310_ == 0)
{
lean_dec(v___y_4309_);
v___y_4256_ = v_fst_4287_;
v___y_4257_ = v___y_4262_;
goto v___jp_4255_;
}
else
{
uint8_t v_tag_4311_; 
lean_dec(v_fst_4287_);
lean_dec_ref(v___y_4262_);
v_tag_4311_ = 1;
struct lean_results_1 _res = {v___y_4309_, v_tag_4311_};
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
lean_object* v_a_4316_; uint8_t v_tag_4317_; 
lean_del_object(v___x_4289_);
lean_dec(v_fst_4287_);
lean_del_object(v___x_4285_);
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
v_a_4316_ = lean_ctor_get(v___x_4291_, 0);
lean_inc(v_a_4316_);
lean_dec_ref_known(v___x_4291_, 1);
v_tag_4317_ = 1;
struct lean_results_1 _res = {v_a_4316_, v_tag_4317_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4324_; 
lean_dec(v___y_4263_);
lean_dec_ref(v___y_4262_);
v_tag_4324_ = 1;
struct lean_results_1 _res = {v___y_4280_, v_tag_4324_};
return _res;
}
}
else
{
lean_object* v___x_4325_; 
lean_inc(v___x_4269_);
lean_dec(v___x_4270_);
lean_dec_ref(v___y_4262_);
lean_inc_ref(v___y_4264_);
lean_inc(v___y_4268_);
lean_inc_ref(v___y_4267_);
lean_inc(v___y_4266_);
lean_inc_ref(v___y_4265_);
v___x_4325_ = lean_apply_5(v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_, lean_box(0));
if (lean_ptr_tag(v___x_4325_) == 0)
{
lean_object* v_a_4326_; lean_object* v___x_4328_; uint8_t v_isShared_4329_; uint8_t v_isSharedCheck_4346_; 
v_a_4326_ = lean_ctor_get(v___x_4325_, 0);
v_isSharedCheck_4346_ = !lean_is_exclusive(v___x_4325_);
if (v_isSharedCheck_4346_ == 0)
{
v___x_4328_ = v___x_4325_;
v_isShared_4329_ = v_isSharedCheck_4346_;
goto v_resetjp_4327_;
}
else
{
lean_inc(v_a_4326_);
lean_dec(v___x_4325_);
v___x_4328_ = lean_box(0);
v_isShared_4329_ = v_isSharedCheck_4346_;
goto v_resetjp_4327_;
}
v_resetjp_4327_:
{
uint8_t v___x_4330_; 
v___x_4330_ = lean_unbox(v_a_4326_);
lean_dec(v_a_4326_);
if (v___x_4330_ == 0)
{
uint8_t v_tag_4331_; 
lean_del_object(v___x_4328_);
lean_dec(v___y_4263_);
v_tag_4331_ = 0;
struct lean_results_1 _res = {v___x_4269_, v_tag_4331_};
return _res;
}
else
{
lean_object* v_var_4332_; lean_object* v___x_4333_; lean_object* v___x_4334_; lean_object* v___x_4336_; 
v_var_4332_ = lean_ctor_get(v___x_4269_, 0);
v___x_4333_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__2);
v___x_4334_ = l_Nat_reprFast(v_var_4332_);
if (v_isShared_4329_ == 0)
{
lean_ctor_set_tag(v___x_4328_, 3);
lean_ctor_set(v___x_4328_, 0, v___x_4334_);
v___x_4336_ = v___x_4328_;
goto v_reusejp_4335_;
}
else
{
lean_object* v_reuseFailAlloc_4345_; 
v_reuseFailAlloc_4345_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4345_, 0, v___x_4334_);
v___x_4336_ = v_reuseFailAlloc_4345_;
goto v_reusejp_4335_;
}
v_reusejp_4335_:
{
lean_object* v___x_4337_; lean_object* v___x_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___y_4341_; uint8_t v___y_4342_; 
v___x_4337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4337_, 0, v___x_4336_);
v___x_4338_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4338_, 0, v___x_4333_);
lean_ctor_set(v___x_4338_, 1, v___x_4337_);
v___x_4339_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__1);
v___x_4340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4340_, 0, v___x_4338_);
lean_ctor_set(v___x_4340_, 1, v___x_4339_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v___y_4263_, v___x_4340_, v___y_4265_, v___y_4266_, v___y_4267_, v___y_4268_);
v___y_4341_ = _res.v0;
v___y_4342_ = _res.v1;
}
if (v___y_4342_ == 0)
{
uint8_t v_tag_4343_; 
lean_dec(v___y_4341_);
v_tag_4343_ = 0;
struct lean_results_1 _res = {v___x_4269_, v_tag_4343_};
return _res;
}
else
{
uint8_t v_tag_4344_; 
lean_dec(v___x_4269_);
v_tag_4344_ = 1;
struct lean_results_1 _res = {v___y_4341_, v_tag_4344_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_4347_; uint8_t v_tag_4348_; 
lean_dec(v___x_4269_);
lean_dec(v___y_4263_);
v_a_4347_ = lean_ctor_get(v___x_4325_, 0);
lean_inc(v_a_4347_);
lean_dec_ref_known(v___x_4325_, 1);
v_tag_4348_ = 1;
struct lean_results_1 _res = {v_a_4347_, v_tag_4348_};
return _res;
}
}
}
v___jp_4349_:
{
lean_object* v_cls_4351_; lean_object* v___f_4352_; lean_object* v___y_4353_; uint8_t v___y_4354_; uint8_t v___x_4355_; 
v_cls_4351_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___f_4352_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__2));
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___lam__0(v_cls_4351_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_);
v___y_4353_ = _res.v0;
v___y_4354_ = _res.v1;
}
v___x_4355_ = lean_unbox(v___y_4353_);
lean_dec(v___y_4353_);
if (v___x_4355_ == 0)
{
v___y_4262_ = v___y_4350_;
v___y_4263_ = v_cls_4351_;
v___y_4264_ = v___f_4352_;
v___y_4265_ = v_a_4249_;
v___y_4266_ = v_a_4250_;
v___y_4267_ = v_a_4251_;
v___y_4268_ = v_a_4252_;
goto v___jp_4261_;
}
else
{
lean_object* v___x_4356_; size_t v_sz_4357_; size_t v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; lean_object* v___y_4365_; uint8_t v___y_4366_; 
v___x_4356_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4, &l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___closed__4);
v_sz_4357_ = lean_array_size(v___y_4350_);
v___x_4358_ = ((size_t)0ULL);
lean_inc_ref(v___y_4350_);
v___x_4359_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__2(v_sz_4357_, v___x_4358_, v___y_4350_);
v___x_4360_ = lean_array_to_list(v___x_4359_);
v___x_4361_ = lean_box(0);
v___x_4362_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__3(v___x_4360_, v___x_4361_);
v___x_4363_ = l_Lean_MessageData_ofList(v___x_4362_);
v___x_4364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4364_, 0, v___x_4356_);
lean_ctor_set(v___x_4364_, 1, v___x_4363_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0(v_cls_4351_, v___x_4364_, v_a_4249_, v_a_4250_, v_a_4251_, v_a_4252_);
v___y_4365_ = _res.v0;
v___y_4366_ = _res.v1;
}
if (v___y_4366_ == 0)
{
lean_dec(v___y_4365_);
v___y_4262_ = v___y_4350_;
v___y_4263_ = v_cls_4351_;
v___y_4264_ = v___f_4352_;
v___y_4265_ = v_a_4249_;
v___y_4266_ = v_a_4250_;
v___y_4267_ = v_a_4251_;
v___y_4268_ = v_a_4252_;
goto v___jp_4261_;
}
else
{
uint8_t v_tag_4367_; 
lean_dec_ref(v___y_4350_);
v_tag_4367_ = 1;
struct lean_results_1 _res = {v___y_4365_, v_tag_4367_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect___boxed(lean_object* v_data_4374_, lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_){
_start:
{
lean_object* v_res_4380_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(v_data_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_);
v_res_4380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4380_, 0, _res.v0);
}
lean_dec(v_a_4378_);
lean_dec_ref(v_a_4377_);
lean_dec(v_a_4376_);
lean_dec_ref(v_a_4375_);
lean_dec_ref(v_data_4374_);
return v_res_4380_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(lean_object* v_upperBound_4381_, lean_object* v___y_4382_, lean_object* v_inst_4383_, lean_object* v_R_4384_, lean_object* v_a_4385_, lean_object* v_b_4386_, lean_object* v_c_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_, lean_object* v___y_4391_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg(v_upperBound_4381_, v___y_4382_, v_a_4385_, v_b_4386_, v___y_4388_, v___y_4389_, v___y_4390_, v___y_4391_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___boxed(lean_object* v_upperBound_4395_, lean_object* v___y_4396_, lean_object* v_inst_4397_, lean_object* v_R_4398_, lean_object* v_a_4399_, lean_object* v_b_4400_, lean_object* v_c_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_){
_start:
{
lean_object* v_res_4407_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1(v_upperBound_4395_, v___y_4396_, v_inst_4397_, v_R_4398_, v_a_4399_, v_b_4400_, v_c_4401_, v___y_4402_, v___y_4403_, v___y_4404_, v___y_4405_);
v_res_4407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4407_, 0, _res.v0);
}
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
lean_dec(v___y_4403_);
lean_dec_ref(v___y_4402_);
lean_dec_ref(v___y_4396_);
lean_dec(v_upperBound_4395_);
return v_res_4407_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(lean_object* v_snd_4408_, lean_object* v_fst_4409_, lean_object* v_as_x27_4410_, lean_object* v_b_4411_){
_start:
{
if (!lean_is_scalar(v_as_x27_4410_))
{
lean_object* v_head_4414_; lean_object* v_tail_4415_; lean_object* v_fst_4416_; lean_object* v_snd_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; 
v_head_4414_ = lean_ctor_get(v_as_x27_4410_, 0);
v_tail_4415_ = lean_ctor_get(v_as_x27_4410_, 1);
v_fst_4416_ = lean_ctor_get(v_head_4414_, 0);
v_snd_4417_ = lean_ctor_get(v_head_4414_, 1);
v___x_4418_ = lean_int_neg(v_snd_4408_);
lean_inc(v_fst_4416_);
lean_inc_ref(v_fst_4409_);
lean_inc(v_snd_4417_);
v___x_4419_ = l_Lean_Elab_Tactic_Omega_Fact_combo(v_snd_4417_, v_fst_4409_, v___x_4418_, v_fst_4416_);
v___x_4420_ = l_Lean_Elab_Tactic_Omega_Fact_tidy(v___x_4419_);
v___x_4421_ = l_Lean_Elab_Tactic_Omega_Problem_addConstraint(v_b_4411_, v___x_4420_);
v_as_x27_4410_ = v_tail_4415_;
v_b_4411_ = v___x_4421_;
goto _start;
}
else
{
uint8_t v_tag_4413_; 
lean_dec_ref(v_fst_4409_);
v_tag_4413_ = 0;
struct lean_results_1 _res = {v_b_4411_, v_tag_4413_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg___boxed(lean_object* v_snd_4424_, lean_object* v_fst_4425_, lean_object* v_as_x27_4426_, lean_object* v_b_4427_, lean_object* v___y_4428_){
_start:
{
lean_object* v_res_4429_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4424_, v_fst_4425_, v_as_x27_4426_, v_b_4427_);
v_res_4429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4429_, 0, _res.v0);
}
lean_dec(v_as_x27_4426_);
lean_dec(v_snd_4424_);
return v_res_4429_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(lean_object* v_upperBounds_4430_, lean_object* v_as_x27_4431_, lean_object* v_b_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_){
_start:
{
if (!lean_is_scalar(v_as_x27_4431_))
{
lean_object* v_head_4439_; lean_object* v_tail_4440_; lean_object* v_fst_4441_; lean_object* v_snd_4442_; lean_object* v___y_4443_; uint8_t v___y_4444_; 
v_head_4439_ = lean_ctor_get(v_as_x27_4431_, 0);
v_tail_4440_ = lean_ctor_get(v_as_x27_4431_, 1);
v_fst_4441_ = lean_ctor_get(v_head_4439_, 0);
v_snd_4442_ = lean_ctor_get(v_head_4439_, 1);
lean_inc(v_fst_4441_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4442_, v_fst_4441_, v_upperBounds_4430_, v_b_4432_);
v___y_4443_ = _res.v0;
v___y_4444_ = _res.v1;
}
v_as_x27_4431_ = v_tail_4440_;
v_b_4432_ = v___y_4443_;
goto _start;
}
else
{
uint8_t v_tag_4438_; 
v_tag_4438_ = 0;
struct lean_results_1 _res = {v_b_4432_, v_tag_4438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg___boxed(lean_object* v_upperBounds_4447_, lean_object* v_as_x27_4448_, lean_object* v_b_4449_, lean_object* v___y_4450_, lean_object* v___y_4451_, lean_object* v___y_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_){
_start:
{
lean_object* v_res_4455_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4447_, v_as_x27_4448_, v_b_4449_, v___y_4450_, v___y_4451_, v___y_4452_, v___y_4453_);
v_res_4455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4455_, 0, _res.v0);
}
lean_dec(v___y_4453_);
lean_dec_ref(v___y_4452_);
lean_dec(v___y_4451_);
lean_dec_ref(v___y_4450_);
lean_dec(v_as_x27_4448_);
lean_dec(v_upperBounds_4447_);
return v_res_4455_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(lean_object* v_as_x27_4456_, lean_object* v_b_4457_){
_start:
{
if (!lean_is_scalar(v_as_x27_4456_))
{
lean_object* v_head_4460_; lean_object* v_tail_4461_; lean_object* v___x_4462_; 
v_head_4460_ = lean_ctor_get(v_as_x27_4456_, 0);
v_tail_4461_ = lean_ctor_get(v_as_x27_4456_, 1);
lean_inc(v_head_4460_);
v___x_4462_ = l_Lean_Elab_Tactic_Omega_Problem_insertConstraint(v_b_4457_, v_head_4460_);
v_as_x27_4456_ = v_tail_4461_;
v_b_4457_ = v___x_4462_;
goto _start;
}
else
{
uint8_t v_tag_4459_; 
v_tag_4459_ = 0;
struct lean_results_1 _res = {v_b_4457_, v_tag_4459_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg___boxed(lean_object* v_as_x27_4465_, lean_object* v_b_4466_, lean_object* v___y_4467_){
_start:
{
lean_object* v_res_4468_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_as_x27_4465_, v_b_4466_);
v_res_4468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4468_, 0, _res.v0);
}
lean_dec(v_as_x27_4465_);
return v_res_4468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(lean_object* v_p_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_){
_start:
{
lean_object* v_data_4475_; lean_object* v___y_4476_; uint8_t v___y_4477_; 
lean_inc_ref(v_p_4469_);
v_data_4475_ = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinData(v_p_4469_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect(v_data_4475_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
v___y_4476_ = _res.v0;
v___y_4477_ = _res.v1;
}
lean_dec_ref(v_data_4475_);
if (v___y_4477_ == 0)
{
lean_object* v_irrelevant_4478_; lean_object* v_lowerBounds_4479_; lean_object* v_upperBounds_4480_; lean_object* v_assumptions_4481_; lean_object* v_eliminations_4482_; lean_object* v___x_4484_; uint8_t v_isShared_4485_; uint8_t v_isSharedCheck_4498_; 
v_irrelevant_4478_ = lean_ctor_get(v___y_4476_, 1);
lean_inc(v_irrelevant_4478_);
v_lowerBounds_4479_ = lean_ctor_get(v___y_4476_, 2);
lean_inc(v_lowerBounds_4479_);
v_upperBounds_4480_ = lean_ctor_get(v___y_4476_, 3);
lean_inc(v_upperBounds_4480_);
lean_dec(v___y_4476_);
v_assumptions_4481_ = lean_ctor_get(v_p_4469_, 0);
v_eliminations_4482_ = lean_ctor_get(v_p_4469_, 4);
v_isSharedCheck_4498_ = !lean_is_exclusive(v_p_4469_);
if (v_isSharedCheck_4498_ == 0)
{
lean_object* v_unused_4499_; lean_object* v_unused_4500_; lean_object* v_unused_4501_; lean_object* v_unused_4502_; lean_object* v_unused_4503_; 
v_unused_4499_ = lean_ctor_get(v_p_4469_, 6);
lean_dec(v_unused_4499_);
v_unused_4500_ = lean_ctor_get(v_p_4469_, 5);
lean_dec(v_unused_4500_);
v_unused_4501_ = lean_ctor_get(v_p_4469_, 3);
lean_dec(v_unused_4501_);
v_unused_4502_ = lean_ctor_get(v_p_4469_, 2);
lean_dec(v_unused_4502_);
v_unused_4503_ = lean_ctor_get(v_p_4469_, 1);
lean_dec(v_unused_4503_);
v___x_4484_ = v_p_4469_;
v_isShared_4485_ = v_isSharedCheck_4498_;
goto v_resetjp_4483_;
}
else
{
lean_inc(v_eliminations_4482_);
lean_inc(v_assumptions_4481_);
lean_dec(v_p_4469_);
v___x_4484_ = lean_box(0);
v_isShared_4485_ = v_isSharedCheck_4498_;
goto v_resetjp_4483_;
}
v_resetjp_4483_:
{
lean_object* v___x_4486_; lean_object* v___x_4487_; uint8_t v___x_4488_; lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4492_; 
v___x_4486_ = lean_unsigned_to_nat(0u);
v___x_4487_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__2);
v___x_4488_ = 1;
v___x_4489_ = lean_box(0);
v___x_4490_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3, &l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3_once, _init_l_Lean_Elab_Tactic_Omega_Problem_solveEasyEquality___closed__3);
if (v_isShared_4485_ == 0)
{
lean_ctor_set(v___x_4484_, 6, v___x_4490_);
lean_ctor_set(v___x_4484_, 5, v___x_4489_);
lean_ctor_set(v___x_4484_, 3, v___x_4487_);
lean_ctor_set(v___x_4484_, 2, v___x_4487_);
lean_ctor_set(v___x_4484_, 1, v___x_4486_);
v___x_4492_ = v___x_4484_;
goto v_reusejp_4491_;
}
else
{
lean_object* v_reuseFailAlloc_4497_; 
v_reuseFailAlloc_4497_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_4497_, 0, v_assumptions_4481_);
lean_ctor_set(v_reuseFailAlloc_4497_, 1, v___x_4486_);
lean_ctor_set(v_reuseFailAlloc_4497_, 2, v___x_4487_);
lean_ctor_set(v_reuseFailAlloc_4497_, 3, v___x_4487_);
lean_ctor_set(v_reuseFailAlloc_4497_, 4, v_eliminations_4482_);
lean_ctor_set(v_reuseFailAlloc_4497_, 5, v___x_4489_);
lean_ctor_set(v_reuseFailAlloc_4497_, 6, v___x_4490_);
v___x_4492_ = v_reuseFailAlloc_4497_;
goto v_reusejp_4491_;
}
v_reusejp_4491_:
{
lean_object* v___y_4493_; uint8_t v___y_4494_; lean_object* v___y_4495_; uint8_t v___y_4496_; 
lean_ctor_set_uint8(v___x_4492_, sizeof(void*)*7, v___x_4488_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_irrelevant_4478_, v___x_4492_);
v___y_4493_ = _res.v0;
v___y_4494_ = _res.v1;
}
lean_dec(v_irrelevant_4478_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4480_, v_lowerBounds_4479_, v___y_4493_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
v___y_4495_ = _res.v0;
v___y_4496_ = _res.v1;
}
lean_dec(v_lowerBounds_4479_);
lean_dec(v_upperBounds_4480_);
struct lean_results_1 _res = {v___y_4495_, v___y_4496_};
return _res;
}
}
}
else
{
uint8_t v_tag_4504_; 
lean_dec_ref(v_p_4469_);
v_tag_4504_ = 1;
struct lean_results_1 _res = {v___y_4476_, v_tag_4504_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin___boxed(lean_object* v_p_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_){
_start:
{
lean_object* v_res_4511_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(v_p_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
v_res_4511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4511_, 0, _res.v0);
}
lean_dec(v_a_4509_);
lean_dec_ref(v_a_4508_);
lean_dec(v_a_4507_);
lean_dec_ref(v_a_4506_);
return v_res_4511_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(lean_object* v_snd_4512_, lean_object* v_fst_4513_, lean_object* v_as_4514_, lean_object* v_as_x27_4515_, lean_object* v_b_4516_, lean_object* v_a_4517_, lean_object* v___y_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___redArg(v_snd_4512_, v_fst_4513_, v_as_x27_4515_, v_b_4516_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0___boxed(lean_object* v_snd_4525_, lean_object* v_fst_4526_, lean_object* v_as_4527_, lean_object* v_as_x27_4528_, lean_object* v_b_4529_, lean_object* v_a_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_){
_start:
{
lean_object* v_res_4536_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__0(v_snd_4525_, v_fst_4526_, v_as_4527_, v_as_x27_4528_, v_b_4529_, v_a_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_);
v_res_4536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4536_, 0, _res.v0);
}
lean_dec(v___y_4534_);
lean_dec_ref(v___y_4533_);
lean_dec(v___y_4532_);
lean_dec_ref(v___y_4531_);
lean_dec(v_as_x27_4528_);
lean_dec(v_as_4527_);
lean_dec(v_snd_4525_);
return v_res_4536_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(lean_object* v_as_4537_, lean_object* v_as_x27_4538_, lean_object* v_b_4539_, lean_object* v_a_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_, lean_object* v___y_4543_, lean_object* v___y_4544_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___redArg(v_as_x27_4538_, v_b_4539_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1___boxed(lean_object* v_as_4548_, lean_object* v_as_x27_4549_, lean_object* v_b_4550_, lean_object* v_a_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_){
_start:
{
lean_object* v_res_4557_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__1(v_as_4548_, v_as_x27_4549_, v_b_4550_, v_a_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_);
v_res_4557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4557_, 0, _res.v0);
}
lean_dec(v___y_4555_);
lean_dec_ref(v___y_4554_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
lean_dec(v_as_x27_4549_);
lean_dec(v_as_4548_);
return v_res_4557_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(lean_object* v_upperBounds_4558_, lean_object* v_as_4559_, lean_object* v_as_x27_4560_, lean_object* v_b_4561_, lean_object* v_a_4562_, lean_object* v___y_4563_, lean_object* v___y_4564_, lean_object* v___y_4565_, lean_object* v___y_4566_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___redArg(v_upperBounds_4558_, v_as_x27_4560_, v_b_4561_, v___y_4563_, v___y_4564_, v___y_4565_, v___y_4566_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2___boxed(lean_object* v_upperBounds_4570_, lean_object* v_as_4571_, lean_object* v_as_x27_4572_, lean_object* v_b_4573_, lean_object* v_a_4574_, lean_object* v___y_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_){
_start:
{
lean_object* v_res_4580_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkin_spec__2(v_upperBounds_4570_, v_as_4571_, v_as_x27_4572_, v_b_4573_, v_a_4574_, v___y_4575_, v___y_4576_, v___y_4577_, v___y_4578_);
v_res_4580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4580_, 0, _res.v0);
}
lean_dec(v___y_4578_);
lean_dec_ref(v___y_4577_);
lean_dec(v___y_4576_);
lean_dec_ref(v___y_4575_);
lean_dec(v_as_x27_4572_);
lean_dec(v_as_4571_);
lean_dec(v_upperBounds_4570_);
return v_res_4580_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(lean_object* v_x_4581_, lean_object* v_x_4582_){
_start:
{
if (!lean_is_scalar(v_x_4582_))
{
lean_object* v_key_4583_; lean_object* v_value_4584_; lean_object* v_tail_4585_; lean_object* v___x_4586_; lean_object* v___x_4587_; lean_object* v___x_4588_; 
v_key_4583_ = lean_ctor_get(v_x_4582_, 0);
v_value_4584_ = lean_ctor_get(v_x_4582_, 1);
v_tail_4585_ = lean_ctor_get(v_x_4582_, 2);
v___x_4586_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_x_4581_, v_tail_4585_);
lean_inc(v_value_4584_);
lean_inc(v_key_4583_);
v___x_4587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4587_, 0, v_key_4583_);
lean_ctor_set(v___x_4587_, 1, v_value_4584_);
v___x_4588_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4588_, 0, v___x_4587_);
lean_ctor_set(v___x_4588_, 1, v___x_4586_);
return v___x_4588_;
}
else
{
lean_inc(v_x_4581_);
return v_x_4581_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2___boxed(lean_object* v_x_4589_, lean_object* v_x_4590_){
_start:
{
lean_object* v_res_4591_; 
v_res_4591_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_x_4589_, v_x_4590_);
lean_dec(v_x_4590_);
lean_dec(v_x_4589_);
return v_res_4591_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(lean_object* v_as_4592_, size_t v_i_4593_, size_t v_stop_4594_, lean_object* v_b_4595_){
_start:
{
uint8_t v___x_4596_; 
v___x_4596_ = lean_usize_dec_eq(v_i_4593_, v_stop_4594_);
if (v___x_4596_ == 0)
{
size_t v___x_4597_; size_t v___x_4598_; lean_object* v___x_4599_; lean_object* v___x_4600_; 
v___x_4597_ = ((size_t)1ULL);
v___x_4598_ = lean_usize_sub(v_i_4593_, v___x_4597_);
v___x_4599_ = lean_array_uget_borrowed(v_as_4592_, v___x_4598_);
v___x_4600_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__2(v_b_4595_, v___x_4599_);
lean_dec(v_b_4595_);
v_i_4593_ = v___x_4598_;
v_b_4595_ = v___x_4600_;
goto _start;
}
else
{
return v_b_4595_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3___boxed(lean_object* v_as_4602_, lean_object* v_i_4603_, lean_object* v_stop_4604_, lean_object* v_b_4605_){
_start:
{
size_t v_i_boxed_4606_; size_t v_stop_boxed_4607_; lean_object* v_res_4608_; 
v_i_boxed_4606_ = lean_unbox_usize(v_i_4603_);
lean_dec(v_i_4603_);
v_stop_boxed_4607_ = lean_unbox_usize(v_stop_4604_);
lean_dec(v_stop_4604_);
v_res_4608_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_as_4602_, v_i_boxed_4606_, v_stop_boxed_4607_, v_b_4605_);
lean_dec_ref(v_as_4602_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(lean_object* v_a_4609_, lean_object* v_a_4610_){
_start:
{
if (!lean_is_scalar(v_a_4609_))
{
lean_object* v_head_4612_; lean_object* v_tail_4613_; lean_object* v___x_4615_; uint8_t v_isShared_4616_; uint8_t v_isSharedCheck_4730_; 
v_head_4612_ = lean_ctor_get(v_a_4609_, 0);
v_tail_4613_ = lean_ctor_get(v_a_4609_, 1);
v_isSharedCheck_4730_ = !lean_is_exclusive(v_a_4609_);
if (v_isSharedCheck_4730_ == 0)
{
v___x_4615_ = v_a_4609_;
v_isShared_4616_ = v_isSharedCheck_4730_;
goto v_resetjp_4614_;
}
else
{
lean_inc(v_tail_4613_);
lean_inc(v_head_4612_);
lean_dec(v_a_4609_);
v___x_4615_ = lean_box(0);
v_isShared_4616_ = v_isSharedCheck_4730_;
goto v_resetjp_4614_;
}
v_resetjp_4614_:
{
lean_object* v___y_4618_; lean_object* v_snd_4623_; lean_object* v_constraint_4624_; lean_object* v_fst_4625_; lean_object* v_lowerBound_4626_; lean_object* v_upperBound_4627_; lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; lean_object* v___y_4632_; lean_object* v___y_4633_; 
v_snd_4623_ = lean_ctor_get(v_head_4612_, 1);
v_constraint_4624_ = lean_ctor_get(v_snd_4623_, 1);
lean_inc_ref(v_constraint_4624_);
v_fst_4625_ = lean_ctor_get(v_head_4612_, 0);
lean_inc(v_fst_4625_);
lean_dec(v_head_4612_);
v_lowerBound_4626_ = lean_ctor_get(v_constraint_4624_, 0);
lean_inc(v_lowerBound_4626_);
v_upperBound_4627_ = lean_ctor_get(v_constraint_4624_, 1);
lean_inc(v_upperBound_4627_);
lean_dec_ref(v_constraint_4624_);
v___x_4628_ = l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0(v_fst_4625_);
lean_dec(v_fst_4625_);
v___x_4629_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__0));
v___x_4630_ = lean_string_append(v___x_4628_, v___x_4629_);
if (!lean_is_scalar(v_lowerBound_4626_))
{
if (!lean_is_scalar(v_upperBound_4627_))
{
lean_object* v_val_4678_; lean_object* v_val_4679_; uint8_t v___x_4680_; 
v_val_4678_ = lean_ctor_get(v_lowerBound_4626_, 0);
lean_inc(v_val_4678_);
lean_dec_ref_known(v_lowerBound_4626_, 1);
v_val_4679_ = lean_ctor_get(v_upperBound_4627_, 0);
lean_inc(v_val_4679_);
lean_dec_ref_known(v_upperBound_4627_, 1);
v___x_4680_ = lean_int_dec_lt(v_val_4679_, v_val_4678_);
if (v___x_4680_ == 0)
{
uint8_t v___x_4681_; 
v___x_4681_ = lean_int_dec_eq(v_val_4678_, v_val_4679_);
if (v___x_4681_ == 0)
{
lean_object* v___x_4682_; lean_object* v___y_4684_; lean_object* v_intZero_4699_; uint8_t v_isNeg_4700_; 
v___x_4682_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_4699_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4700_ = lean_int_dec_lt(v_val_4678_, v_intZero_4699_);
if (v_isNeg_4700_ == 0)
{
lean_object* v_a_4701_; lean_object* v___x_4702_; 
v_a_4701_ = lean_nat_abs(v_val_4678_);
lean_dec(v_val_4678_);
v___x_4702_ = l_Nat_reprFast(v_a_4701_);
lean_dec(v_a_4701_);
v___y_4684_ = v___x_4702_;
goto v___jp_4683_;
}
else
{
lean_object* v_abs_4703_; lean_object* v_one_4704_; lean_object* v_a_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___x_4708_; lean_object* v___x_4709_; 
v_abs_4703_ = lean_nat_abs(v_val_4678_);
lean_dec(v_val_4678_);
v_one_4704_ = lean_unsigned_to_nat(1u);
v_a_4705_ = lean_nat_sub(v_abs_4703_, v_one_4704_);
lean_dec(v_abs_4703_);
v___x_4706_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4707_ = lean_nat_add(v_a_4705_, v_one_4704_);
lean_dec(v_a_4705_);
v___x_4708_ = l_Nat_reprFast(v___x_4707_);
lean_dec(v___x_4707_);
v___x_4709_ = lean_string_append(v___x_4706_, v___x_4708_);
lean_dec_ref(v___x_4708_);
v___y_4684_ = v___x_4709_;
goto v___jp_4683_;
}
v___jp_4683_:
{
lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v_intZero_4688_; uint8_t v_isNeg_4689_; 
v___x_4685_ = lean_string_append(v___x_4682_, v___y_4684_);
lean_dec_ref(v___y_4684_);
v___x_4686_ = ((lean_object*)(l_List_foldl___at___00List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0_spec__0___closed__0));
v___x_4687_ = lean_string_append(v___x_4685_, v___x_4686_);
v_intZero_4688_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4689_ = lean_int_dec_lt(v_val_4679_, v_intZero_4688_);
if (v_isNeg_4689_ == 0)
{
lean_object* v_a_4690_; lean_object* v___x_4691_; 
v_a_4690_ = lean_nat_abs(v_val_4679_);
lean_dec(v_val_4679_);
v___x_4691_ = l_Nat_reprFast(v_a_4690_);
lean_dec(v_a_4690_);
v___y_4632_ = v___x_4687_;
v___y_4633_ = v___x_4691_;
goto v___jp_4631_;
}
else
{
lean_object* v_abs_4692_; lean_object* v_one_4693_; lean_object* v_a_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; 
v_abs_4692_ = lean_nat_abs(v_val_4679_);
lean_dec(v_val_4679_);
v_one_4693_ = lean_unsigned_to_nat(1u);
v_a_4694_ = lean_nat_sub(v_abs_4692_, v_one_4693_);
lean_dec(v_abs_4692_);
v___x_4695_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4696_ = lean_nat_add(v_a_4694_, v_one_4693_);
lean_dec(v_a_4694_);
v___x_4697_ = l_Nat_reprFast(v___x_4696_);
lean_dec(v___x_4696_);
v___x_4698_ = lean_string_append(v___x_4695_, v___x_4697_);
lean_dec_ref(v___x_4697_);
v___y_4632_ = v___x_4687_;
v___y_4633_ = v___x_4698_;
goto v___jp_4631_;
}
}
}
else
{
lean_object* v___x_4710_; lean_object* v___y_4712_; lean_object* v_intZero_4717_; uint8_t v_isNeg_4718_; 
lean_dec(v_val_4679_);
v___x_4710_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__6));
v_intZero_4717_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4718_ = lean_int_dec_lt(v_val_4678_, v_intZero_4717_);
if (v_isNeg_4718_ == 0)
{
lean_object* v_a_4719_; lean_object* v___x_4720_; 
v_a_4719_ = lean_nat_abs(v_val_4678_);
lean_dec(v_val_4678_);
v___x_4720_ = l_Nat_reprFast(v_a_4719_);
lean_dec(v_a_4719_);
v___y_4712_ = v___x_4720_;
goto v___jp_4711_;
}
else
{
lean_object* v_abs_4721_; lean_object* v_one_4722_; lean_object* v_a_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; 
v_abs_4721_ = lean_nat_abs(v_val_4678_);
lean_dec(v_val_4678_);
v_one_4722_ = lean_unsigned_to_nat(1u);
v_a_4723_ = lean_nat_sub(v_abs_4721_, v_one_4722_);
lean_dec(v_abs_4721_);
v___x_4724_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4725_ = lean_nat_add(v_a_4723_, v_one_4722_);
lean_dec(v_a_4723_);
v___x_4726_ = l_Nat_reprFast(v___x_4725_);
lean_dec(v___x_4725_);
v___x_4727_ = lean_string_append(v___x_4724_, v___x_4726_);
lean_dec_ref(v___x_4726_);
v___y_4712_ = v___x_4727_;
goto v___jp_4711_;
}
v___jp_4711_:
{
lean_object* v___x_4713_; lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4716_; 
v___x_4713_ = lean_string_append(v___x_4710_, v___y_4712_);
lean_dec_ref(v___y_4712_);
v___x_4714_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__7));
v___x_4715_ = lean_string_append(v___x_4713_, v___x_4714_);
v___x_4716_ = lean_string_append(v___x_4630_, v___x_4715_);
lean_dec_ref(v___x_4715_);
v___y_4618_ = v___x_4716_;
goto v___jp_4617_;
}
}
}
else
{
lean_object* v___x_4728_; lean_object* v___x_4729_; 
lean_dec(v_val_4679_);
lean_dec(v_val_4678_);
v___x_4728_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__8));
v___x_4729_ = lean_string_append(v___x_4630_, v___x_4728_);
v___y_4618_ = v___x_4729_;
goto v___jp_4617_;
}
}
else
{
lean_object* v_val_4659_; lean_object* v___x_4660_; lean_object* v___y_4662_; lean_object* v_intZero_4667_; uint8_t v_isNeg_4668_; 
v_val_4659_ = lean_ctor_get(v_lowerBound_4626_, 0);
lean_inc(v_val_4659_);
lean_dec_ref_known(v_lowerBound_4626_, 1);
v___x_4660_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__1));
v_intZero_4667_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4668_ = lean_int_dec_lt(v_val_4659_, v_intZero_4667_);
if (v_isNeg_4668_ == 0)
{
lean_object* v_a_4669_; lean_object* v___x_4670_; 
v_a_4669_ = lean_nat_abs(v_val_4659_);
lean_dec(v_val_4659_);
v___x_4670_ = l_Nat_reprFast(v_a_4669_);
lean_dec(v_a_4669_);
v___y_4662_ = v___x_4670_;
goto v___jp_4661_;
}
else
{
lean_object* v_abs_4671_; lean_object* v_one_4672_; lean_object* v_a_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; lean_object* v___x_4677_; 
v_abs_4671_ = lean_nat_abs(v_val_4659_);
lean_dec(v_val_4659_);
v_one_4672_ = lean_unsigned_to_nat(1u);
v_a_4673_ = lean_nat_sub(v_abs_4671_, v_one_4672_);
lean_dec(v_abs_4671_);
v___x_4674_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4675_ = lean_nat_add(v_a_4673_, v_one_4672_);
lean_dec(v_a_4673_);
v___x_4676_ = l_Nat_reprFast(v___x_4675_);
lean_dec(v___x_4675_);
v___x_4677_ = lean_string_append(v___x_4674_, v___x_4676_);
lean_dec_ref(v___x_4676_);
v___y_4662_ = v___x_4677_;
goto v___jp_4661_;
}
v___jp_4661_:
{
lean_object* v___x_4663_; lean_object* v___x_4664_; lean_object* v___x_4665_; lean_object* v___x_4666_; 
v___x_4663_ = lean_string_append(v___x_4660_, v___y_4662_);
lean_dec_ref(v___y_4662_);
v___x_4664_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__5));
v___x_4665_ = lean_string_append(v___x_4663_, v___x_4664_);
v___x_4666_ = lean_string_append(v___x_4630_, v___x_4665_);
lean_dec_ref(v___x_4665_);
v___y_4618_ = v___x_4666_;
goto v___jp_4617_;
}
}
}
else
{
if (!lean_is_scalar(v_upperBound_4627_))
{
lean_object* v_val_4640_; lean_object* v___x_4641_; lean_object* v___y_4643_; lean_object* v_intZero_4648_; uint8_t v_isNeg_4649_; 
v_val_4640_ = lean_ctor_get(v_upperBound_4627_, 0);
lean_inc(v_val_4640_);
lean_dec_ref_known(v_upperBound_4627_, 1);
v___x_4641_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__3));
v_intZero_4648_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17, &l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17_once, _init_l_Lean_Elab_Tactic_Omega_instToExprLinearCombo___lam__0___closed__17);
v_isNeg_4649_ = lean_int_dec_lt(v_val_4640_, v_intZero_4648_);
if (v_isNeg_4649_ == 0)
{
lean_object* v_a_4650_; lean_object* v___x_4651_; 
v_a_4650_ = lean_nat_abs(v_val_4640_);
lean_dec(v_val_4640_);
v___x_4651_ = l_Nat_reprFast(v_a_4650_);
lean_dec(v_a_4650_);
v___y_4643_ = v___x_4651_;
goto v___jp_4642_;
}
else
{
lean_object* v_abs_4652_; lean_object* v_one_4653_; lean_object* v_a_4654_; lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4657_; lean_object* v___x_4658_; 
v_abs_4652_ = lean_nat_abs(v_val_4640_);
lean_dec(v_val_4640_);
v_one_4653_ = lean_unsigned_to_nat(1u);
v_a_4654_ = lean_nat_sub(v_abs_4652_, v_one_4653_);
lean_dec(v_abs_4652_);
v___x_4655_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__4));
v___x_4656_ = lean_nat_add(v_a_4654_, v_one_4653_);
lean_dec(v_a_4654_);
v___x_4657_ = l_Nat_reprFast(v___x_4656_);
lean_dec(v___x_4656_);
v___x_4658_ = lean_string_append(v___x_4655_, v___x_4657_);
lean_dec_ref(v___x_4657_);
v___y_4643_ = v___x_4658_;
goto v___jp_4642_;
}
v___jp_4642_:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; 
v___x_4644_ = lean_string_append(v___x_4641_, v___y_4643_);
lean_dec_ref(v___y_4643_);
v___x_4645_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_4646_ = lean_string_append(v___x_4644_, v___x_4645_);
v___x_4647_ = lean_string_append(v___x_4630_, v___x_4646_);
lean_dec_ref(v___x_4646_);
v___y_4618_ = v___x_4647_;
goto v___jp_4617_;
}
}
else
{
lean_object* v___x_4638_; lean_object* v___x_4639_; 
v___x_4638_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Justification_toString___closed__2));
v___x_4639_ = lean_string_append(v___x_4630_, v___x_4638_);
v___y_4618_ = v___x_4639_;
goto v___jp_4617_;
}
}
v___jp_4617_:
{
lean_object* v___x_4620_; 
if (v_isShared_4616_ == 0)
{
lean_ctor_set(v___x_4615_, 1, v_a_4610_);
lean_ctor_set(v___x_4615_, 0, v___y_4618_);
v___x_4620_ = v___x_4615_;
goto v_reusejp_4619_;
}
else
{
lean_object* v_reuseFailAlloc_4622_; 
v_reuseFailAlloc_4622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4622_, 0, v___y_4618_);
lean_ctor_set(v_reuseFailAlloc_4622_, 1, v_a_4610_);
v___x_4620_ = v_reuseFailAlloc_4622_;
goto v_reusejp_4619_;
}
v_reusejp_4619_:
{
v_a_4609_ = v_tail_4613_;
v_a_4610_ = v___x_4620_;
goto _start;
}
}
v___jp_4631_:
{
lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v___x_4636_; lean_object* v___x_4637_; 
v___x_4634_ = lean_string_append(v___y_4632_, v___y_4633_);
lean_dec_ref(v___y_4633_);
v___x_4635_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_Tactic_Omega_Justification_toString_spec__0___closed__2));
v___x_4636_ = lean_string_append(v___x_4634_, v___x_4635_);
v___x_4637_ = lean_string_append(v___x_4630_, v___x_4636_);
lean_dec_ref(v___x_4636_);
v___y_4618_ = v___x_4637_;
goto v___jp_4617_;
}
}
}
else
{
lean_object* v___x_4611_; 
v___x_4611_ = l_List_reverse___redArg(v_a_4610_);
return v___x_4611_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(lean_object* v_cls_4731_, lean_object* v_msg_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_, lean_object* v___y_4736_){
_start:
{
lean_object* v_ref_4738_; lean_object* v___y_4739_; uint8_t v___y_4740_; lean_object* v___x_4741_; lean_object* v_traceState_4742_; lean_object* v_env_4743_; lean_object* v_nextMacroScope_4744_; lean_object* v_ngen_4745_; lean_object* v_auxDeclNGen_4746_; lean_object* v_cache_4747_; lean_object* v_recordedDeps_4748_; lean_object* v_messages_4749_; lean_object* v_infoState_4750_; lean_object* v_snapshotTasks_4751_; lean_object* v___x_4753_; uint8_t v_isShared_4754_; uint8_t v_isSharedCheck_4779_; 
v_ref_4738_ = lean_ctor_get(v___y_4735_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Tactic_Omega_Problem_dealWithHardEquality_spec__0_spec__0(v_msg_4732_, v___y_4733_, v___y_4734_, v___y_4735_, v___y_4736_);
v___y_4739_ = _res.v0;
v___y_4740_ = _res.v1;
}
v___x_4741_ = lean_st_ref_take(v___y_4736_);
v_traceState_4742_ = lean_ctor_get(v___x_4741_, 4);
v_env_4743_ = lean_ctor_get(v___x_4741_, 0);
v_nextMacroScope_4744_ = lean_ctor_get(v___x_4741_, 1);
v_ngen_4745_ = lean_ctor_get(v___x_4741_, 2);
v_auxDeclNGen_4746_ = lean_ctor_get(v___x_4741_, 3);
v_cache_4747_ = lean_ctor_get(v___x_4741_, 5);
v_recordedDeps_4748_ = lean_ctor_get(v___x_4741_, 6);
v_messages_4749_ = lean_ctor_get(v___x_4741_, 7);
v_infoState_4750_ = lean_ctor_get(v___x_4741_, 8);
v_snapshotTasks_4751_ = lean_ctor_get(v___x_4741_, 9);
v_isSharedCheck_4779_ = !lean_is_exclusive(v___x_4741_);
if (v_isSharedCheck_4779_ == 0)
{
v___x_4753_ = v___x_4741_;
v_isShared_4754_ = v_isSharedCheck_4779_;
goto v_resetjp_4752_;
}
else
{
lean_inc(v_snapshotTasks_4751_);
lean_inc(v_infoState_4750_);
lean_inc(v_messages_4749_);
lean_inc(v_recordedDeps_4748_);
lean_inc(v_cache_4747_);
lean_inc(v_traceState_4742_);
lean_inc(v_auxDeclNGen_4746_);
lean_inc(v_ngen_4745_);
lean_inc(v_nextMacroScope_4744_);
lean_inc(v_env_4743_);
lean_dec(v___x_4741_);
v___x_4753_ = lean_box(0);
v_isShared_4754_ = v_isSharedCheck_4779_;
goto v_resetjp_4752_;
}
v_resetjp_4752_:
{
uint64_t v_tid_4755_; lean_object* v_traces_4756_; lean_object* v___x_4758_; uint8_t v_isShared_4759_; uint8_t v_isSharedCheck_4778_; 
v_tid_4755_ = lean_ctor_get_uint64(v_traceState_4742_, sizeof(void*)*1);
v_traces_4756_ = lean_ctor_get(v_traceState_4742_, 0);
v_isSharedCheck_4778_ = !lean_is_exclusive(v_traceState_4742_);
if (v_isSharedCheck_4778_ == 0)
{
v___x_4758_ = v_traceState_4742_;
v_isShared_4759_ = v_isSharedCheck_4778_;
goto v_resetjp_4757_;
}
else
{
lean_inc(v_traces_4756_);
lean_dec(v_traceState_4742_);
v___x_4758_ = lean_box(0);
v_isShared_4759_ = v_isSharedCheck_4778_;
goto v_resetjp_4757_;
}
v_resetjp_4757_:
{
lean_object* v___x_4760_; lean_object* v___x_4761_; double v___x_4762_; uint8_t v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; lean_object* v___x_4768_; lean_object* v___x_4769_; lean_object* v___x_4771_; 
v___x_4760_ = lean_box(0);
v___x_4761_ = lean_box(0);
v___x_4762_ = lean_float_of_bits(0ULL);
v___x_4763_ = 0;
v___x_4764_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__1));
v___x_4765_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_4765_, 0, v_cls_4731_);
lean_ctor_set(v___x_4765_, 1, v___x_4761_);
lean_ctor_set(v___x_4765_, 2, v___x_4764_);
lean_ctor_set_float(v___x_4765_, sizeof(void*)*3, v___x_4762_);
lean_ctor_set_float(v___x_4765_, sizeof(void*)*3 + 8, v___x_4762_);
lean_ctor_set_uint8(v___x_4765_, sizeof(void*)*3 + 16, v___x_4763_);
v___x_4766_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__0___closed__0));
v___x_4767_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_4767_, 0, v___x_4765_);
lean_ctor_set(v___x_4767_, 1, v___y_4739_);
lean_ctor_set(v___x_4767_, 2, v___x_4766_);
lean_inc(v_ref_4738_);
v___x_4768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4768_, 0, v_ref_4738_);
lean_ctor_set(v___x_4768_, 1, v___x_4767_);
v___x_4769_ = l_Lean_PersistentArray_push___redArg(v_traces_4756_, v___x_4768_);
if (v_isShared_4759_ == 0)
{
lean_ctor_set(v___x_4758_, 0, v___x_4769_);
v___x_4771_ = v___x_4758_;
goto v_reusejp_4770_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4769_);
lean_ctor_set_uint64(v_reuseFailAlloc_4777_, sizeof(void*)*1, v_tid_4755_);
v___x_4771_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4770_;
}
v_reusejp_4770_:
{
lean_object* v___x_4773_; 
if (v_isShared_4754_ == 0)
{
lean_ctor_set(v___x_4753_, 4, v___x_4771_);
v___x_4773_ = v___x_4753_;
goto v_reusejp_4772_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v_env_4743_);
lean_ctor_set(v_reuseFailAlloc_4776_, 1, v_nextMacroScope_4744_);
lean_ctor_set(v_reuseFailAlloc_4776_, 2, v_ngen_4745_);
lean_ctor_set(v_reuseFailAlloc_4776_, 3, v_auxDeclNGen_4746_);
lean_ctor_set(v_reuseFailAlloc_4776_, 4, v___x_4771_);
lean_ctor_set(v_reuseFailAlloc_4776_, 5, v_cache_4747_);
lean_ctor_set(v_reuseFailAlloc_4776_, 6, v_recordedDeps_4748_);
lean_ctor_set(v_reuseFailAlloc_4776_, 7, v_messages_4749_);
lean_ctor_set(v_reuseFailAlloc_4776_, 8, v_infoState_4750_);
lean_ctor_set(v_reuseFailAlloc_4776_, 9, v_snapshotTasks_4751_);
v___x_4773_ = v_reuseFailAlloc_4776_;
goto v_reusejp_4772_;
}
v_reusejp_4772_:
{
lean_object* v___x_4774_; uint8_t v_tag_4775_; 
v___x_4774_ = lean_st_ref_put(v___y_4736_, v___x_4773_);
v_tag_4775_ = 0;
struct lean_results_1 _res = {v___x_4760_, v_tag_4775_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg___boxed(lean_object* v_cls_4780_, lean_object* v_msg_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_, lean_object* v___y_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_){
_start:
{
lean_object* v_res_4787_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4780_, v_msg_4781_, v___y_4782_, v___y_4783_, v___y_4784_, v___y_4785_);
v_res_4787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4787_, 0, _res.v0);
}
lean_dec(v___y_4785_);
lean_dec_ref(v___y_4784_);
lean_dec(v___y_4783_);
lean_dec_ref(v___y_4782_);
return v_res_4787_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1(void){
_start:
{
lean_object* v___x_4789_; lean_object* v___x_4790_; 
v___x_4789_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__0));
v___x_4790_ = l_Lean_stringToMessageData(v___x_4789_);
return v___x_4790_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1(void){
_start:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; 
v___x_4792_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__0));
v___x_4793_ = l_Lean_stringToMessageData(v___x_4792_);
return v___x_4793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_runOmega(lean_object* v_p_4794_, lean_object* v_a_4795_, lean_object* v_a_4796_, lean_object* v_a_4797_, uint8_t v_a_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_){
_start:
{
lean_object* v___y_4806_; lean_object* v___y_4807_; lean_object* v___y_4808_; uint8_t v___y_4809_; lean_object* v___y_4810_; lean_object* v___y_4811_; lean_object* v___y_4812_; lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v_toCold_4821_; lean_object* v_options_4822_; uint8_t v_hasTrace_4823_; 
v_toCold_4821_ = lean_ctor_get(v_a_4802_, 0);
v_options_4822_ = lean_ctor_get(v_toCold_4821_, 2);
v_hasTrace_4823_ = lean_ctor_get_uint8(v_options_4822_, sizeof(void*)*1);
if (v_hasTrace_4823_ == 0)
{
v___y_4806_ = v_a_4795_;
v___y_4807_ = v_a_4796_;
v___y_4808_ = v_a_4797_;
v___y_4809_ = v_a_4798_;
v___y_4810_ = v_a_4799_;
v___y_4811_ = v_a_4800_;
v___y_4812_ = v_a_4801_;
v___y_4813_ = v_a_4802_;
v___y_4814_ = v_a_4803_;
goto v___jp_4805_;
}
else
{
lean_object* v_inheritedTraceOptions_4824_; lean_object* v_cls_4825_; lean_object* v___x_4826_; uint8_t v___x_4827_; 
v_inheritedTraceOptions_4824_ = lean_ctor_get(v_toCold_4821_, 11);
v_cls_4825_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4826_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_4827_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4824_, v_options_4822_, v___x_4826_);
if (v___x_4827_ == 0)
{
v___y_4806_ = v_a_4795_;
v___y_4807_ = v_a_4796_;
v___y_4808_ = v_a_4797_;
v___y_4809_ = v_a_4798_;
v___y_4810_ = v_a_4799_;
v___y_4811_ = v_a_4800_;
v___y_4812_ = v_a_4801_;
v___y_4813_ = v_a_4802_;
v___y_4814_ = v_a_4803_;
goto v___jp_4805_;
}
else
{
lean_object* v_constraints_4828_; uint8_t v_possible_4829_; lean_object* v___x_4830_; lean_object* v___y_4832_; 
v_constraints_4828_ = lean_ctor_get(v_p_4794_, 2);
v_possible_4829_ = lean_ctor_get_uint8(v_p_4794_, sizeof(void*)*7);
v___x_4830_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_runOmega___closed__1);
if (v_possible_4829_ == 0)
{
lean_object* v___x_4839_; 
v___x_4839_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__0));
v___y_4832_ = v___x_4839_;
goto v___jp_4831_;
}
else
{
uint8_t v___x_4840_; 
v___x_4840_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_4794_);
if (v___x_4840_ == 0)
{
lean_object* v_buckets_4841_; lean_object* v___x_4842_; lean_object* v___y_4844_; lean_object* v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; uint8_t v___x_4851_; 
v_buckets_4841_ = lean_ctor_get(v_constraints_4828_, 1);
v___x_4842_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_4848_ = lean_box(0);
v___x_4849_ = lean_array_get_size(v_buckets_4841_);
v___x_4850_ = lean_unsigned_to_nat(0u);
v___x_4851_ = lean_nat_dec_lt(v___x_4850_, v___x_4849_);
if (v___x_4851_ == 0)
{
v___y_4844_ = v___x_4848_;
goto v___jp_4843_;
}
else
{
size_t v___x_4852_; size_t v___x_4853_; lean_object* v___x_4854_; 
v___x_4852_ = lean_usize_of_nat(v___x_4849_);
v___x_4853_ = ((size_t)0ULL);
v___x_4854_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_buckets_4841_, v___x_4852_, v___x_4853_, v___x_4848_);
v___y_4844_ = v___x_4854_;
goto v___jp_4843_;
}
v___jp_4843_:
{
lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4847_; 
v___x_4845_ = lean_box(0);
v___x_4846_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(v___y_4844_, v___x_4845_);
v___x_4847_ = l_String_intercalate(v___x_4842_, v___x_4846_);
v___y_4832_ = v___x_4847_;
goto v___jp_4831_;
}
}
else
{
lean_object* v___x_4855_; 
v___x_4855_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_Problem_instToString___lam__3___closed__11));
v___y_4832_ = v___x_4855_;
goto v___jp_4831_;
}
}
v___jp_4831_:
{
lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___y_4836_; uint8_t v___y_4837_; 
v___x_4833_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4833_, 0, v___y_4832_);
v___x_4834_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4834_, 0, v___x_4833_);
v___x_4835_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4835_, 0, v___x_4830_);
lean_ctor_set(v___x_4835_, 1, v___x_4834_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4825_, v___x_4835_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_);
v___y_4836_ = _res.v0;
v___y_4837_ = _res.v1;
}
if (v___y_4837_ == 0)
{
lean_dec(v___y_4836_);
v___y_4806_ = v_a_4795_;
v___y_4807_ = v_a_4796_;
v___y_4808_ = v_a_4797_;
v___y_4809_ = v_a_4798_;
v___y_4810_ = v_a_4799_;
v___y_4811_ = v_a_4800_;
v___y_4812_ = v_a_4801_;
v___y_4813_ = v_a_4802_;
v___y_4814_ = v_a_4803_;
goto v___jp_4805_;
}
else
{
uint8_t v_tag_4838_; 
lean_dec_ref(v_p_4794_);
v_tag_4838_ = 1;
struct lean_results_1 _res = {v___y_4836_, v_tag_4838_};
return _res;
}
}
}
}
v___jp_4805_:
{
uint8_t v_possible_4815_; 
v_possible_4815_ = lean_ctor_get_uint8(v_p_4794_, sizeof(void*)*7);
if (v_possible_4815_ == 0)
{
uint8_t v_tag_4816_; 
v_tag_4816_ = 0;
struct lean_results_1 _res = {v_p_4794_, v_tag_4816_};
return _res;
}
else
{
lean_object* v___y_4817_; uint8_t v___y_4818_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_solveEqualities(v_p_4794_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_);
v___y_4817_ = _res.v0;
v___y_4818_ = _res.v1;
}
if (v___y_4818_ == 0)
{
return l_Lean_Elab_Tactic_Omega_Problem_elimination(v___y_4817_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_, v___y_4812_, v___y_4813_, v___y_4814_);
}
else
{
struct lean_results_1 _res = {v___y_4817_, v___y_4818_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_Problem_elimination(lean_object* v_p_4856_, lean_object* v_a_4857_, lean_object* v_a_4858_, lean_object* v_a_4859_, uint8_t v_a_4860_, lean_object* v_a_4861_, lean_object* v_a_4862_, lean_object* v_a_4863_, lean_object* v_a_4864_, lean_object* v_a_4865_){
_start:
{
lean_object* v___y_4868_; lean_object* v___y_4869_; lean_object* v___y_4870_; uint8_t v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___y_4876_; uint8_t v_possible_4881_; 
v_possible_4881_ = lean_ctor_get_uint8(v_p_4856_, sizeof(void*)*7);
if (v_possible_4881_ == 0)
{
uint8_t v_tag_4882_; 
v_tag_4882_ = 0;
struct lean_results_1 _res = {v_p_4856_, v_tag_4882_};
return _res;
}
else
{
lean_object* v_constraints_4883_; uint8_t v___x_4884_; 
v_constraints_4883_ = lean_ctor_get(v_p_4856_, 2);
lean_inc_ref(v_constraints_4883_);
v___x_4884_ = l_Lean_Elab_Tactic_Omega_Problem_isEmpty(v_p_4856_);
if (v___x_4884_ == 0)
{
lean_object* v_toCold_4885_; lean_object* v_options_4886_; uint8_t v_hasTrace_4887_; 
v_toCold_4885_ = lean_ctor_get(v_a_4864_, 0);
v_options_4886_ = lean_ctor_get(v_toCold_4885_, 2);
v_hasTrace_4887_ = lean_ctor_get_uint8(v_options_4886_, sizeof(void*)*1);
if (v_hasTrace_4887_ == 0)
{
lean_dec_ref(v_constraints_4883_);
v___y_4868_ = v_a_4857_;
v___y_4869_ = v_a_4858_;
v___y_4870_ = v_a_4859_;
v___y_4871_ = v_a_4860_;
v___y_4872_ = v_a_4861_;
v___y_4873_ = v_a_4862_;
v___y_4874_ = v_a_4863_;
v___y_4875_ = v_a_4864_;
v___y_4876_ = v_a_4865_;
goto v___jp_4867_;
}
else
{
lean_object* v_inheritedTraceOptions_4888_; lean_object* v_cls_4889_; lean_object* v___x_4890_; uint8_t v___x_4891_; 
v_inheritedTraceOptions_4888_ = lean_ctor_get(v_toCold_4885_, 11);
v_cls_4889_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn___closed__1_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2_));
v___x_4890_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0, &l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0_once, _init_l_WellFounded_opaqueFix_u2083___at___00Lean_Elab_Tactic_Omega_Problem_fourierMotzkinSelect_spec__1___redArg___closed__0);
v___x_4891_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4888_, v_options_4886_, v___x_4890_);
if (v___x_4891_ == 0)
{
lean_dec_ref(v_constraints_4883_);
v___y_4868_ = v_a_4857_;
v___y_4869_ = v_a_4858_;
v___y_4870_ = v_a_4859_;
v___y_4871_ = v_a_4860_;
v___y_4872_ = v_a_4861_;
v___y_4873_ = v_a_4862_;
v___y_4874_ = v_a_4863_;
v___y_4875_ = v_a_4864_;
v___y_4876_ = v_a_4865_;
goto v___jp_4867_;
}
else
{
lean_object* v_buckets_4892_; lean_object* v___x_4894_; uint8_t v_isShared_4895_; uint8_t v_isSharedCheck_4918_; 
v_buckets_4892_ = lean_ctor_get(v_constraints_4883_, 1);
v_isSharedCheck_4918_ = !lean_is_exclusive(v_constraints_4883_);
if (v_isSharedCheck_4918_ == 0)
{
lean_object* v_unused_4919_; 
v_unused_4919_ = lean_ctor_get(v_constraints_4883_, 0);
lean_dec(v_unused_4919_);
v___x_4894_ = v_constraints_4883_;
v_isShared_4895_ = v_isSharedCheck_4918_;
goto v_resetjp_4893_;
}
else
{
lean_inc(v_buckets_4892_);
lean_dec(v_constraints_4883_);
v___x_4894_ = lean_box(0);
v_isShared_4895_ = v_isSharedCheck_4918_;
goto v_resetjp_4893_;
}
v_resetjp_4893_:
{
lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___y_4899_; lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; uint8_t v___x_4914_; 
v___x_4896_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1, &l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_Problem_elimination___closed__1);
v___x_4897_ = ((lean_object*)(l_String_Slice_replace___at___00__private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_Justification_bullet_spec__0___redArg___closed__0));
v___x_4911_ = lean_box(0);
v___x_4912_ = lean_array_get_size(v_buckets_4892_);
v___x_4913_ = lean_unsigned_to_nat(0u);
v___x_4914_ = lean_nat_dec_lt(v___x_4913_, v___x_4912_);
if (v___x_4914_ == 0)
{
lean_dec_ref(v_buckets_4892_);
v___y_4899_ = v___x_4911_;
goto v___jp_4898_;
}
else
{
size_t v___x_4915_; size_t v___x_4916_; lean_object* v___x_4917_; 
v___x_4915_ = lean_usize_of_nat(v___x_4912_);
v___x_4916_ = ((size_t)0ULL);
v___x_4917_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__3(v_buckets_4892_, v___x_4915_, v___x_4916_, v___x_4911_);
lean_dec_ref(v_buckets_4892_);
v___y_4899_ = v___x_4917_;
goto v___jp_4898_;
}
v___jp_4898_:
{
lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4906_; 
v___x_4900_ = lean_box(0);
v___x_4901_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__1(v___y_4899_, v___x_4900_);
v___x_4902_ = l_String_intercalate(v___x_4897_, v___x_4901_);
v___x_4903_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4903_, 0, v___x_4902_);
v___x_4904_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4904_, 0, v___x_4903_);
if (v_isShared_4895_ == 0)
{
lean_ctor_set_tag(v___x_4894_, 8);
lean_ctor_set(v___x_4894_, 1, v___x_4904_);
lean_ctor_set(v___x_4894_, 0, v___x_4896_);
v___x_4906_ = v___x_4894_;
goto v_reusejp_4905_;
}
else
{
lean_object* v_reuseFailAlloc_4910_; 
v_reuseFailAlloc_4910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4910_, 0, v___x_4896_);
lean_ctor_set(v_reuseFailAlloc_4910_, 1, v___x_4904_);
v___x_4906_ = v_reuseFailAlloc_4910_;
goto v_reusejp_4905_;
}
v_reusejp_4905_:
{
lean_object* v___y_4907_; uint8_t v___y_4908_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4889_, v___x_4906_, v_a_4862_, v_a_4863_, v_a_4864_, v_a_4865_);
v___y_4907_ = _res.v0;
v___y_4908_ = _res.v1;
}
if (v___y_4908_ == 0)
{
lean_dec(v___y_4907_);
v___y_4868_ = v_a_4857_;
v___y_4869_ = v_a_4858_;
v___y_4870_ = v_a_4859_;
v___y_4871_ = v_a_4860_;
v___y_4872_ = v_a_4861_;
v___y_4873_ = v_a_4862_;
v___y_4874_ = v_a_4863_;
v___y_4875_ = v_a_4864_;
v___y_4876_ = v_a_4865_;
goto v___jp_4867_;
}
else
{
uint8_t v_tag_4909_; 
lean_dec_ref(v_p_4856_);
v_tag_4909_ = 1;
struct lean_results_1 _res = {v___y_4907_, v_tag_4909_};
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
uint8_t v_tag_4920_; 
lean_dec_ref(v_constraints_4883_);
v_tag_4920_ = 0;
struct lean_results_1 _res = {v_p_4856_, v_tag_4920_};
return _res;
}
}
v___jp_4867_:
{
lean_object* v___y_4877_; uint8_t v___y_4878_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_fourierMotzkin(v_p_4856_, v___y_4873_, v___y_4874_, v___y_4875_, v___y_4876_);
v___y_4877_ = _res.v0;
v___y_4878_ = _res.v1;
}
if (v___y_4878_ == 0)
{
return l_Lean_Elab_Tactic_Omega_Problem_runOmega(v___y_4877_, v___y_4868_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_, v___y_4876_);
}
else
{
struct lean_results_1 _res = {v___y_4877_, v___y_4878_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_elimination___boxed(lean_object* v_p_4921_, lean_object* v_a_4922_, lean_object* v_a_4923_, lean_object* v_a_4924_, lean_object* v_a_4925_, lean_object* v_a_4926_, lean_object* v_a_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_, lean_object* v_a_4930_, lean_object* v_a_4931_){
_start:
{
uint8_t v_a_boxed_4932_; lean_object* v_res_4933_; 
v_a_boxed_4932_ = lean_unbox(v_a_4925_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_elimination(v_p_4921_, v_a_4922_, v_a_4923_, v_a_4924_, v_a_boxed_4932_, v_a_4926_, v_a_4927_, v_a_4928_, v_a_4929_, v_a_4930_);
v_res_4933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4933_, 0, _res.v0);
}
lean_dec(v_a_4930_);
lean_dec_ref(v_a_4929_);
lean_dec(v_a_4928_);
lean_dec_ref(v_a_4927_);
lean_dec(v_a_4926_);
lean_dec_ref(v_a_4924_);
lean_dec(v_a_4923_);
lean_dec(v_a_4922_);
return v_res_4933_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_Problem_runOmega___boxed(lean_object* v_p_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_, lean_object* v_a_4938_, lean_object* v_a_4939_, lean_object* v_a_4940_, lean_object* v_a_4941_, lean_object* v_a_4942_, lean_object* v_a_4943_, lean_object* v_a_4944_){
_start:
{
uint8_t v_a_boxed_4945_; lean_object* v_res_4946_; 
v_a_boxed_4945_ = lean_unbox(v_a_4938_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_Problem_runOmega(v_p_4934_, v_a_4935_, v_a_4936_, v_a_4937_, v_a_boxed_4945_, v_a_4939_, v_a_4940_, v_a_4941_, v_a_4942_, v_a_4943_);
v_res_4946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4946_, 0, _res.v0);
}
lean_dec(v_a_4943_);
lean_dec_ref(v_a_4942_);
lean_dec(v_a_4941_);
lean_dec_ref(v_a_4940_);
lean_dec(v_a_4939_);
lean_dec_ref(v_a_4937_);
lean_dec(v_a_4936_);
lean_dec(v_a_4935_);
return v_res_4946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(lean_object* v_cls_4947_, lean_object* v_msg_4948_, lean_object* v___y_4949_, lean_object* v___y_4950_, lean_object* v___y_4951_, uint8_t v___y_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_, lean_object* v___y_4955_, lean_object* v___y_4956_, lean_object* v___y_4957_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___redArg(v_cls_4947_, v_msg_4948_, v___y_4954_, v___y_4955_, v___y_4956_, v___y_4957_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0___boxed(lean_object* v_cls_4961_, lean_object* v_msg_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_, lean_object* v___y_4965_, lean_object* v___y_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_, lean_object* v___y_4969_, lean_object* v___y_4970_, lean_object* v___y_4971_, lean_object* v___y_4972_){
_start:
{
uint8_t v___y_14214__boxed_4973_; lean_object* v_res_4974_; 
v___y_14214__boxed_4973_ = lean_unbox(v___y_4966_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_Problem_runOmega_spec__0(v_cls_4961_, v_msg_4962_, v___y_4963_, v___y_4964_, v___y_4965_, v___y_14214__boxed_4973_, v___y_4967_, v___y_4968_, v___y_4969_, v___y_4970_, v___y_4971_);
v_res_4974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4974_, 0, _res.v0);
}
lean_dec(v___y_4971_);
lean_dec_ref(v___y_4970_);
lean_dec(v___y_4969_);
lean_dec_ref(v___y_4968_);
lean_dec(v___y_4967_);
lean_dec_ref(v___y_4965_);
lean_dec(v___y_4964_);
lean_dec(v___y_4963_);
return v_res_4974_;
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
res = l___private_Lean_Elab_Tactic_Omega_Core_0__Lean_Elab_Tactic_Omega_initFn_00___x40_Lean_Elab_Tactic_Omega_Core_3193685152____hygCtx___hyg_2____boxed(lean_box(0));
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
