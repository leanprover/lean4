// Lean compiler output
// Module: Lean.Elab.Tactic.Omega.OmegaM
// Imports: public import Lean.Meta.AppBuilder public import Lean.Meta.Canonicalizer public import Init.Omega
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
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Canonicalizer_canon(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_getAppFnArgs(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_nat_x3f(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_int_x3f(lean_object*);
lean_object* l_Nat_pow___boxed(lean_object*, lean_object*);
lean_object* l_Nat_div___boxed(lean_object*, lean_object*);
lean_object* l_Nat_sub___boxed(lean_object*, lean_object*);
lean_object* l_Nat_mul___boxed(lean_object*, lean_object*);
lean_object* l_Nat_add___boxed(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* l_Int_ediv___boxed(lean_object*, lean_object*);
lean_object* l_Int_sub___boxed(lean_object*, lean_object*);
lean_object* l_Int_mul___boxed(lean_object*, lean_object*);
lean_object* l_Int_add___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_atoms___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atoms___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Omega"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Coeffs"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofList"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(200, 12, 56, 206, 160, 32, 217, 148)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(16, 98, 247, 173, 146, 185, 161, 158)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cast"};
static const lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_Tactic_Omega_intCast_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HPow"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hPow"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_pow___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__6 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__6_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_div___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__8_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_sub___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_mul___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__12_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Nat_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__14_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_ediv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__0_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_sub___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__1_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_mul___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__2_value;
static const lean_closure_object l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Int_add___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__0_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Min"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Max"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__2_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "max"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "le_max_left"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(202, 116, 120, 162, 144, 249, 91, 118)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "le_max_right"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(187, 64, 160, 147, 232, 106, 148, 64)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "min"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__10_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "min_le_left"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(18, 98, 222, 238, 10, 11, 175, 208)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "min_le_right"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__14 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(89, 109, 128, 29, 84, 251, 120, 13)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__17 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__17_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "emod_ofNat_nonneg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__18 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 141, 7, 147, 89, 24, 200, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__18_value),LEAN_SCALAR_PTR_LITERAL(193, 64, 179, 146, 49, 216, 163, 147)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__20 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__20_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__21 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__21_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__21_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__24 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__24_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTNat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__25 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__25_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__25_value),LEAN_SCALAR_PTR_LITERAL(141, 27, 201, 217, 48, 203, 85, 203)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__26 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__26_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "pow_pos"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__28 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__28_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__28_value),LEAN_SCALAR_PTR_LITERAL(8, 188, 92, 81, 98, 125, 214, 195)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "ofNat_pos_of_pos"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__30 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__30_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 141, 7, 147, 89, 24, 200, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__30_value),LEAN_SCALAR_PTR_LITERAL(40, 203, 156, 230, 39, 171, 106, 183)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "emod_nonneg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__32 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__32_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__32_value),LEAN_SCALAR_PTR_LITERAL(61, 100, 115, 114, 207, 135, 28, 238)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ne_of_gt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__34 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__34_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__34_value),LEAN_SCALAR_PTR_LITERAL(124, 85, 105, 24, 138, 4, 9, 162)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "emod_lt_of_pos"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__36 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__36_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__36_value),LEAN_SCALAR_PTR_LITERAL(179, 253, 191, 46, 213, 199, 79, 210)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__40 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__40_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__41 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__41_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__40_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__41_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__43 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__43_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__43_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instLTInt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__52 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__52_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__52_value),LEAN_SCALAR_PTR_LITERAL(174, 212, 102, 196, 69, 170, 149, 126)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "pos_pow_of_pos"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__55 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__55_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 141, 7, 147, 89, 24, 200, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__55_value),LEAN_SCALAR_PTR_LITERAL(145, 25, 143, 59, 16, 211, 163, 116)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__64 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__64_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__64_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__65 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__65_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "mul_ediv_self_le"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__69 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__69_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__69_value),LEAN_SCALAR_PTR_LITERAL(252, 253, 214, 154, 97, 254, 157, 214)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "lt_mul_ediv_self_add"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__72 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__72_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__72_value),LEAN_SCALAR_PTR_LITERAL(94, 156, 157, 133, 195, 57, 68, 244)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "neg_le_natAbs"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__75 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__75_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 141, 7, 147, 89, 24, 200, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__75_value),LEAN_SCALAR_PTR_LITERAL(217, 253, 117, 167, 254, 111, 180, 184)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "natCast_nonneg"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__77 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__77_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__77_value),LEAN_SCALAR_PTR_LITERAL(78, 189, 5, 123, 91, 219, 85, 246)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "isLt"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__80 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__80_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__80_value),LEAN_SCALAR_PTR_LITERAL(196, 26, 231, 251, 226, 55, 19, 117)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__80_value),LEAN_SCALAR_PTR_LITERAL(222, 150, 50, 101, 25, 222, 136, 68)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "le_natAbs"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__84 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__84_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__84_value),LEAN_SCALAR_PTR_LITERAL(90, 82, 63, 108, 86, 248, 24, 88)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natAbs"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "ofNat_sub_dichotomy"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__89 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__89_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 141, 7, 147, 89, 24, 200, 6)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value_aux_2),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__89_value),LEAN_SCALAR_PTR_LITERAL(132, 176, 7, 204, 155, 0, 78, 60)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__91 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__91_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "ite_disjunction"};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__92 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__92_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value_aux_0),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(113, 76, 155, 247, 209, 92, 141, 248)}};
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value_aux_1),((lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__92_value),LEAN_SCALAR_PTR_LITERAL(77, 139, 125, 42, 52, 100, 157, 106)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__3(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_lookup___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "omega"};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_lookup___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__0_value),LEAN_SCALAR_PTR_LITERAL(107, 155, 144, 136, 132, 122, 189, 157)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__1_value;
static const lean_string_object l_Lean_Elab_Tactic_Omega_lookup___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__2 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_lookup___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__3 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_lookup___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__4;
static const lean_string_object l_Lean_Elab_Tactic_Omega_lookup___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "New facts: "};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__5 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__5_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_lookup___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__6;
static const lean_string_object l_Lean_Elab_Tactic_Omega_lookup___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "New atom: "};
static const lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__7 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_lookup___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_lookup___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_lookup___closed__8;
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(lean_object* v___x_1_, lean_object* v___x_2_, lean_object* v_m_3_, lean_object* v_cfg_4_, uint8_t v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; 
v___x_12_ = lean_st_mk_ref(v___x_1_);
v___x_13_ = lean_st_mk_ref(v___x_2_);
v___x_14_ = lean_box(v___y_5_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc(v___x_12_);
lean_inc(v___x_13_);
v___x_15_ = lean_apply_10(v_m_3_, v___x_13_, v___x_12_, v_cfg_4_, v___x_14_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, lean_box(0));
if (lean_ptr_tag(v___x_15_) == 0)
{
lean_object* v_a_16_; lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_25_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
v_isSharedCheck_25_ = !lean_is_exclusive(v___x_15_);
if (v_isSharedCheck_25_ == 0)
{
v___x_18_ = v___x_15_;
v_isShared_19_ = v_isSharedCheck_25_;
goto v_resetjp_17_;
}
else
{
lean_inc(v_a_16_);
lean_dec(v___x_15_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_25_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_23_; 
v___x_20_ = lean_st_ref_get(v___x_13_);
lean_dec(v___x_13_);
lean_dec(v___x_20_);
v___x_21_ = lean_st_ref_get(v___x_12_);
lean_dec(v___x_12_);
lean_dec(v___x_21_);
if (v_isShared_19_ == 0)
{
v___x_23_ = v___x_18_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v_a_16_);
v___x_23_ = v_reuseFailAlloc_24_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
return v___x_23_;
}
}
}
else
{
lean_dec(v___x_13_);
lean_dec(v___x_12_);
return v___x_15_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed(lean_object* v___x_26_, lean_object* v___x_27_, lean_object* v_m_28_, lean_object* v_cfg_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_){
_start:
{
uint8_t v___y_4079__boxed_37_; lean_object* v_res_38_; 
v___y_4079__boxed_37_ = lean_unbox(v___y_30_);
v_res_38_ = l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(v___x_26_, v___x_27_, v_m_28_, v_cfg_29_, v___y_4079__boxed_37_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
lean_dec(v___y_33_);
lean_dec_ref(v___y_32_);
lean_dec(v___y_31_);
return v_res_38_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lean_box(0);
v___x_40_ = lean_unsigned_to_nat(16u);
v___x_41_ = lean_mk_array(v___x_40_, v___x_39_);
return v___x_41_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0);
v___x_43_ = lean_unsigned_to_nat(0u);
v___x_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_43_);
lean_ctor_set(v___x_44_, 1, v___x_42_);
return v___x_44_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1);
v___x_46_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
lean_ctor_set(v___x_46_, 1, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(lean_object* v_m_47_, lean_object* v_cfg_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_54_; lean_object* v___f_55_; uint8_t v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_54_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1);
v___f_55_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_55_, 0, v___x_54_);
lean_closure_set(v___f_55_, 1, v___x_54_);
lean_closure_set(v___f_55_, 2, v_m_47_);
lean_closure_set(v___f_55_, 3, v_cfg_48_);
v___x_56_ = 3;
v___x_57_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2);
v___x_58_ = l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(v___f_55_, v___x_56_, v___x_57_, v_a_49_, v_a_50_, v_a_51_, v_a_52_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___boxed(lean_object* v_m_59_, lean_object* v_cfg_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(v_m_59_, v_cfg_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run(lean_object* v_00_u03b1_67_, lean_object* v_m_68_, lean_object* v_cfg_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(v_m_68_, v_cfg_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___boxed(lean_object* v_00_u03b1_76_, lean_object* v_m_77_, lean_object* v_cfg_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l_Lean_Elab_Tactic_Omega_OmegaM_run(v_00_u03b1_76_, v_m_77_, v_cfg_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec_ref(v_a_79_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg(lean_object* v_a_85_){
_start:
{
lean_object* v___x_87_; 
lean_inc_ref(v_a_85_);
v___x_87_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_87_, 0, v_a_85_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg___boxed(lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Lean_Elab_Tactic_Omega_cfg___redArg(v_a_88_);
lean_dec_ref(v_a_88_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg(lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, uint8_t v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v___x_101_; 
lean_inc_ref(v_a_93_);
v___x_101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_101_, 0, v_a_93_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___boxed(lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
uint8_t v_a_boxed_112_; lean_object* v_res_113_; 
v_a_boxed_112_ = lean_unbox(v_a_105_);
v_res_113_ = l_Lean_Elab_Tactic_Omega_cfg(v_a_102_, v_a_103_, v_a_104_, v_a_boxed_112_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_);
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec(v_a_102_);
return v_res_113_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(lean_object* v_x1_114_, lean_object* v_x2_115_){
_start:
{
lean_object* v_snd_116_; lean_object* v_snd_117_; uint8_t v___x_118_; 
v_snd_116_ = lean_ctor_get(v_x1_114_, 1);
v_snd_117_ = lean_ctor_get(v_x2_115_, 1);
v___x_118_ = lean_nat_dec_lt(v_snd_116_, v_snd_117_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0___boxed(lean_object* v_x1_119_, lean_object* v_x2_120_){
_start:
{
uint8_t v_res_121_; lean_object* v_r_122_; 
v_res_121_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v_x1_119_, v_x2_120_);
lean_dec_ref(v_x2_120_);
lean_dec_ref(v_x1_119_);
v_r_122_ = lean_box(v_res_121_);
return v_r_122_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(lean_object* v_as_123_, size_t v_lo_124_, size_t v_hi_125_, size_t v_i_126_, size_t v_k_127_){
_start:
{
uint8_t v___x_128_; 
v___x_128_ = lean_usize_dec_lt(v_k_127_, v_hi_125_);
if (v___x_128_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = lean_usize_dec_eq(v_lo_124_, v_hi_125_);
if (v___x_129_ == 0)
{
lean_object* v_as_130_; uint8_t v___x_131_; 
v_as_130_ = lean_array_uswap(v_as_123_, v_i_126_, v_hi_125_);
v___x_131_ = lean_usize_dec_le(v_hi_125_, v_i_126_);
if (v___x_131_ == 0)
{
lean_object* v___x_132_; size_t v___x_133_; size_t v___x_134_; 
v___x_132_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_130_, v_lo_124_, v_i_126_, v_lo_124_, v_lo_124_);
v___x_133_ = ((size_t)1ULL);
v___x_134_ = lean_usize_add(v_i_126_, v___x_133_);
v_as_123_ = v___x_132_;
v_lo_124_ = v___x_134_;
v_i_126_ = v___x_134_;
v_k_127_ = v___x_134_;
goto _start;
}
else
{
return v_as_130_;
}
}
else
{
return v_as_123_;
}
}
else
{
lean_object* v___y_137_; uint8_t v___x_149_; 
v___x_149_ = lean_usize_dec_eq(v_k_127_, v_lo_124_);
if (v___x_149_ == 0)
{
v___y_137_ = v_as_123_;
goto v___jp_136_;
}
else
{
size_t v___x_150_; size_t v___x_151_; size_t v___x_152_; size_t v_mid_153_; lean_object* v___y_155_; lean_object* v___y_161_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v___x_168_; 
v___x_150_ = lean_usize_sub(v_hi_125_, v_lo_124_);
v___x_151_ = ((size_t)1ULL);
v___x_152_ = lean_usize_shift_right(v___x_150_, v___x_151_);
v_mid_153_ = lean_usize_add(v_lo_124_, v___x_152_);
v___x_166_ = lean_array_uget_borrowed(v_as_123_, v_mid_153_);
v___x_167_ = lean_array_uget_borrowed(v_as_123_, v_lo_124_);
v___x_168_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_166_, v___x_167_);
if (v___x_168_ == 0)
{
v___y_161_ = v_as_123_;
goto v___jp_160_;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = lean_array_uswap(v_as_123_, v_lo_124_, v_mid_153_);
v___y_161_ = v___x_169_;
goto v___jp_160_;
}
v___jp_154_:
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v___x_156_ = lean_array_uget_borrowed(v___y_155_, v_mid_153_);
v___x_157_ = lean_array_uget_borrowed(v___y_155_, v_hi_125_);
v___x_158_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_156_, v___x_157_);
if (v___x_158_ == 0)
{
v___y_137_ = v___y_155_;
goto v___jp_136_;
}
else
{
lean_object* v___x_159_; 
v___x_159_ = lean_array_uswap(v___y_155_, v_mid_153_, v_hi_125_);
v___y_137_ = v___x_159_;
goto v___jp_136_;
}
}
v___jp_160_:
{
lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_162_ = lean_array_uget_borrowed(v___y_161_, v_hi_125_);
v___x_163_ = lean_array_uget_borrowed(v___y_161_, v_lo_124_);
v___x_164_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
v___y_155_ = v___y_161_;
goto v___jp_154_;
}
else
{
lean_object* v___x_165_; 
v___x_165_ = lean_array_uswap(v___y_161_, v_lo_124_, v_hi_125_);
v___y_155_ = v___x_165_;
goto v___jp_154_;
}
}
}
v___jp_136_:
{
lean_object* v___x_138_; lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_138_ = lean_array_uget_borrowed(v___y_137_, v_k_127_);
v___x_139_ = lean_array_uget_borrowed(v___y_137_, v_hi_125_);
v___x_140_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_138_, v___x_139_);
if (v___x_140_ == 0)
{
size_t v___x_141_; size_t v___x_142_; 
v___x_141_ = ((size_t)1ULL);
v___x_142_ = lean_usize_add(v_k_127_, v___x_141_);
v_as_123_ = v___y_137_;
v_k_127_ = v___x_142_;
goto _start;
}
else
{
lean_object* v___x_144_; size_t v___x_145_; size_t v___x_146_; size_t v___x_147_; 
v___x_144_ = lean_array_uswap(v___y_137_, v_i_126_, v_k_127_);
v___x_145_ = ((size_t)1ULL);
v___x_146_ = lean_usize_add(v_i_126_, v___x_145_);
v___x_147_ = lean_usize_add(v_k_127_, v___x_145_);
v_as_123_ = v___x_144_;
v_i_126_ = v___x_146_;
v_k_127_ = v___x_147_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg___boxed(lean_object* v_as_170_, lean_object* v_lo_171_, lean_object* v_hi_172_, lean_object* v_i_173_, lean_object* v_k_174_){
_start:
{
size_t v_lo_boxed_175_; size_t v_hi_boxed_176_; size_t v_i_boxed_177_; size_t v_k_boxed_178_; lean_object* v_res_179_; 
v_lo_boxed_175_ = lean_unbox_usize(v_lo_171_);
lean_dec(v_lo_171_);
v_hi_boxed_176_ = lean_unbox_usize(v_hi_172_);
lean_dec(v_hi_172_);
v_i_boxed_177_ = lean_unbox_usize(v_i_173_);
lean_dec(v_i_173_);
v_k_boxed_178_ = lean_unbox_usize(v_k_174_);
lean_dec(v_k_174_);
v_res_179_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_170_, v_lo_boxed_175_, v_hi_boxed_176_, v_i_boxed_177_, v_k_boxed_178_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(lean_object* v_x_180_, lean_object* v_x_181_){
_start:
{
if (!lean_is_scalar(v_x_181_))
{
lean_object* v_key_182_; lean_object* v_value_183_; lean_object* v_tail_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_key_182_ = lean_ctor_get(v_x_181_, 0);
v_value_183_ = lean_ctor_get(v_x_181_, 1);
v_tail_184_ = lean_ctor_get(v_x_181_, 2);
lean_inc(v_value_183_);
lean_inc(v_key_182_);
v___x_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_185_, 0, v_key_182_);
lean_ctor_set(v___x_185_, 1, v_value_183_);
v___x_186_ = lean_array_push(v_x_180_, v___x_185_);
v_x_180_ = v___x_186_;
v_x_181_ = v_tail_184_;
goto _start;
}
else
{
return v_x_180_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2___boxed(lean_object* v_x_188_, lean_object* v_x_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(v_x_188_, v_x_189_);
lean_dec(v_x_189_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(lean_object* v_as_191_, size_t v_i_192_, size_t v_stop_193_, lean_object* v_b_194_){
_start:
{
uint8_t v___x_195_; 
v___x_195_ = lean_usize_dec_eq(v_i_192_, v_stop_193_);
if (v___x_195_ == 0)
{
lean_object* v___x_196_; lean_object* v___x_197_; size_t v___x_198_; size_t v___x_199_; 
v___x_196_ = lean_array_uget_borrowed(v_as_191_, v_i_192_);
v___x_197_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(v_b_194_, v___x_196_);
v___x_198_ = ((size_t)1ULL);
v___x_199_ = lean_usize_add(v_i_192_, v___x_198_);
v_i_192_ = v___x_199_;
v_b_194_ = v___x_197_;
goto _start;
}
else
{
return v_b_194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3___boxed(lean_object* v_as_201_, lean_object* v_i_202_, lean_object* v_stop_203_, lean_object* v_b_204_){
_start:
{
size_t v_i_boxed_205_; size_t v_stop_boxed_206_; lean_object* v_res_207_; 
v_i_boxed_205_ = lean_unbox_usize(v_i_202_);
lean_dec(v_i_202_);
v_stop_boxed_206_ = lean_unbox_usize(v_stop_203_);
lean_dec(v_stop_203_);
v_res_207_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(v_as_201_, v_i_boxed_205_, v_stop_boxed_206_, v_b_204_);
lean_dec_ref(v_as_201_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(size_t v_sz_208_, size_t v_i_209_, lean_object* v_bs_210_){
_start:
{
uint8_t v___x_211_; 
v___x_211_ = lean_usize_dec_lt(v_i_209_, v_sz_208_);
if (v___x_211_ == 0)
{
return v_bs_210_;
}
else
{
lean_object* v_v_212_; lean_object* v_fst_213_; lean_object* v___x_214_; lean_object* v_bs_x27_215_; size_t v___x_216_; size_t v___x_217_; lean_object* v___x_218_; 
v_v_212_ = lean_array_uget_borrowed(v_bs_210_, v_i_209_);
v_fst_213_ = lean_ctor_get(v_v_212_, 0);
lean_inc(v_fst_213_);
v___x_214_ = lean_unsigned_to_nat(0u);
v_bs_x27_215_ = lean_array_uset(v_bs_210_, v_i_209_, v___x_214_);
v___x_216_ = ((size_t)1ULL);
v___x_217_ = lean_usize_add(v_i_209_, v___x_216_);
v___x_218_ = lean_array_uset(v_bs_x27_215_, v_i_209_, v_fst_213_);
v_i_209_ = v___x_217_;
v_bs_210_ = v___x_218_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0___boxed(lean_object* v_sz_220_, lean_object* v_i_221_, lean_object* v_bs_222_){
_start:
{
size_t v_sz_boxed_223_; size_t v_i_boxed_224_; lean_object* v_res_225_; 
v_sz_boxed_223_ = lean_unbox_usize(v_sz_220_);
lean_dec(v_sz_220_);
v_i_boxed_224_ = lean_unbox_usize(v_i_221_);
lean_dec(v_i_221_);
v_res_225_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(v_sz_boxed_223_, v_i_boxed_224_, v_bs_222_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg(lean_object* v_a_227_){
_start:
{
lean_object* v___f_229_; lean_object* v___x_230_; lean_object* v___y_232_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___y_252_; lean_object* v___y_253_; lean_object* v___y_256_; lean_object* v_size_263_; lean_object* v_buckets_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___f_229_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atoms___redArg___closed__0));
v___x_230_ = lean_st_ref_get(v_a_227_);
v_size_263_ = lean_ctor_get(v___x_230_, 0);
lean_inc(v_size_263_);
v_buckets_264_ = lean_ctor_get(v___x_230_, 1);
lean_inc_ref(v_buckets_264_);
lean_dec(v___x_230_);
v___x_265_ = lean_mk_empty_array_with_capacity(v_size_263_);
lean_dec(v_size_263_);
v___x_266_ = lean_unsigned_to_nat(0u);
v___x_267_ = lean_array_get_size(v_buckets_264_);
v___x_268_ = lean_nat_dec_lt(v___x_266_, v___x_267_);
if (v___x_268_ == 0)
{
lean_dec_ref(v_buckets_264_);
v___y_256_ = v___x_265_;
goto v___jp_255_;
}
else
{
size_t v___x_269_; size_t v___x_270_; lean_object* v___x_271_; 
v___x_269_ = ((size_t)0ULL);
v___x_270_ = lean_usize_of_nat(v___x_267_);
v___x_271_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(v_buckets_264_, v___x_269_, v___x_270_, v___x_265_);
lean_dec_ref(v_buckets_264_);
v___y_256_ = v___x_271_;
goto v___jp_255_;
}
v___jp_231_:
{
size_t v_sz_233_; size_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v_sz_233_ = lean_array_size(v___y_232_);
v___x_234_ = ((size_t)0ULL);
v___x_235_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(v_sz_233_, v___x_234_, v___y_232_);
v___x_236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
return v___x_236_;
}
v___jp_237_:
{
size_t v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_242_ = lean_usize_of_nat(v___y_239_);
v___x_243_ = lean_usize_to_nat(v___x_242_);
v___x_244_ = lean_nat_dec_eq(v___x_243_, v___y_239_);
lean_dec(v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
v___x_245_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_229_, v___y_239_, v___y_240_, v___y_238_, v___y_241_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_241_);
lean_dec(v___y_239_);
v___y_232_ = v___x_245_;
goto v___jp_231_;
}
else
{
size_t v_lo_246_; size_t v_hi_247_; lean_object* v___x_248_; 
lean_dec(v___y_239_);
v_lo_246_ = lean_usize_of_nat(v___y_238_);
lean_dec(v___y_238_);
v_hi_247_ = lean_usize_of_nat(v___y_241_);
lean_dec(v___y_241_);
v___x_248_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v___y_240_, v_lo_246_, v_hi_247_, v_lo_246_, v_lo_246_);
v___y_232_ = v___x_248_;
goto v___jp_231_;
}
}
v___jp_249_:
{
uint8_t v___x_254_; 
v___x_254_ = lean_nat_dec_le(v___y_253_, v___y_251_);
if (v___x_254_ == 0)
{
lean_dec(v___y_251_);
lean_inc(v___y_253_);
v___y_238_ = v___y_253_;
v___y_239_ = v___y_250_;
v___y_240_ = v___y_252_;
v___y_241_ = v___y_253_;
goto v___jp_237_;
}
else
{
v___y_238_ = v___y_253_;
v___y_239_ = v___y_250_;
v___y_240_ = v___y_252_;
v___y_241_ = v___y_251_;
goto v___jp_237_;
}
}
v___jp_255_:
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_257_ = lean_array_get_size(v___y_256_);
v___x_258_ = lean_unsigned_to_nat(0u);
v___x_259_ = lean_nat_dec_eq(v___x_257_, v___x_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_nat_sub(v___x_257_, v___x_260_);
v___x_262_ = lean_nat_dec_le(v___x_258_, v___x_261_);
if (v___x_262_ == 0)
{
lean_inc(v___x_261_);
v___y_250_ = v___x_257_;
v___y_251_ = v___x_261_;
v___y_252_ = v___y_256_;
v___y_253_ = v___x_261_;
goto v___jp_249_;
}
else
{
v___y_250_ = v___x_257_;
v___y_251_ = v___x_261_;
v___y_252_ = v___y_256_;
v___y_253_ = v___x_258_;
goto v___jp_249_;
}
}
else
{
v___y_232_ = v___y_256_;
goto v___jp_231_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___boxed(lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v_res_274_; 
v_res_274_ = l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_272_);
lean_dec(v_a_272_);
return v_res_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms(lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, uint8_t v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_276_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___boxed(lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
uint8_t v_a_boxed_296_; lean_object* v_res_297_; 
v_a_boxed_296_ = lean_unbox(v_a_289_);
v_res_297_ = l_Lean_Elab_Tactic_Omega_atoms(v_a_286_, v_a_287_, v_a_288_, v_a_boxed_296_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
lean_dec(v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec(v_a_290_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec(v_a_286_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(lean_object* v_n_298_, lean_object* v_as_299_, size_t v_lo_300_, size_t v_hi_301_, size_t v_i_302_, size_t v_k_303_, lean_object* v_hli_304_, lean_object* v_hik_305_, lean_object* v_hkh_306_, lean_object* v_hhn_307_){
_start:
{
lean_object* v___x_308_; 
v___x_308_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_299_, v_lo_300_, v_hi_301_, v_i_302_, v_k_303_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___boxed(lean_object* v_n_309_, lean_object* v_as_310_, lean_object* v_lo_311_, lean_object* v_hi_312_, lean_object* v_i_313_, lean_object* v_k_314_, lean_object* v_hli_315_, lean_object* v_hik_316_, lean_object* v_hkh_317_, lean_object* v_hhn_318_){
_start:
{
size_t v_lo_boxed_319_; size_t v_hi_boxed_320_; size_t v_i_boxed_321_; size_t v_k_boxed_322_; lean_object* v_res_323_; 
v_lo_boxed_319_ = lean_unbox_usize(v_lo_311_);
lean_dec(v_lo_311_);
v_hi_boxed_320_ = lean_unbox_usize(v_hi_312_);
lean_dec(v_hi_312_);
v_i_boxed_321_ = lean_unbox_usize(v_i_313_);
lean_dec(v_i_313_);
v_k_boxed_322_ = lean_unbox_usize(v_k_314_);
lean_dec(v_k_314_);
v_res_323_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(v_n_309_, v_as_310_, v_lo_boxed_319_, v_hi_boxed_320_, v_i_boxed_321_, v_k_boxed_322_, v_hli_315_, v_hik_316_, v_hkh_317_, v_hhn_318_);
lean_dec(v_n_309_);
return v_res_323_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2(void){
_start:
{
lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_327_ = lean_box(0);
v___x_328_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1));
v___x_329_ = l_Lean_Expr_const___override(v___x_328_, v___x_327_);
return v___x_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg(lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_){
_start:
{
lean_object* v___x_336_; lean_object* v_a_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_336_ = l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_330_);
v_a_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc(v_a_337_);
lean_dec_ref(v___x_336_);
v___x_338_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_339_ = lean_array_to_list(v_a_337_);
v___x_340_ = l_Lean_Meta_mkListLit(v___x_338_, v___x_339_, v_a_331_, v_a_332_, v_a_333_, v_a_334_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___boxed(lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList(lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, uint8_t v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_349_, v_a_353_, v_a_354_, v_a_355_, v_a_356_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___boxed(lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
uint8_t v_a_boxed_369_; lean_object* v_res_370_; 
v_a_boxed_369_ = lean_unbox(v_a_362_);
v_res_370_ = l_Lean_Elab_Tactic_Omega_atomsList(v_a_359_, v_a_360_, v_a_361_, v_a_boxed_369_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_);
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
lean_dec(v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec(v_a_363_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec(v_a_359_);
return v_res_370_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_380_ = lean_box(0);
v___x_381_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4));
v___x_382_ = l_Lean_Expr_const___override(v___x_381_, v___x_380_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_);
if (lean_ptr_tag(v___x_389_) == 0)
{
lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_399_; 
v_a_390_ = lean_ctor_get(v___x_389_, 0);
v_isSharedCheck_399_ = !lean_is_exclusive(v___x_389_);
if (v_isSharedCheck_399_ == 0)
{
v___x_392_ = v___x_389_;
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_dec(v___x_389_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_397_; 
v___x_394_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5, &l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5_once, _init_l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5);
v___x_395_ = l_Lean_Expr_app___override(v___x_394_, v_a_390_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 0, v___x_395_);
v___x_397_ = v___x_392_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_395_);
v___x_397_ = v_reuseFailAlloc_398_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
return v___x_397_;
}
}
}
else
{
return v___x_389_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___boxed(lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
return v_res_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs(lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, uint8_t v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_408_, v_a_412_, v_a_413_, v_a_414_, v_a_415_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___boxed(lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
uint8_t v_a_boxed_428_; lean_object* v_res_429_; 
v_a_boxed_428_ = lean_unbox(v_a_421_);
v_res_429_ = l_Lean_Elab_Tactic_Omega_atomsCoeffs(v_a_418_, v_a_419_, v_a_420_, v_a_boxed_428_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_420_);
lean_dec(v_a_419_);
lean_dec(v_a_418_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg(lean_object* v_t_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, uint8_t v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_441_ = lean_st_ref_get(v_a_432_);
v___x_442_ = lean_st_ref_get(v_a_431_);
v___x_443_ = lean_box(v_a_434_);
lean_inc(v_a_439_);
lean_inc_ref(v_a_438_);
lean_inc(v_a_437_);
lean_inc_ref(v_a_436_);
lean_inc(v_a_435_);
lean_inc_ref(v_a_433_);
lean_inc(v_a_432_);
lean_inc(v_a_431_);
v___x_444_ = lean_apply_10(v_t_430_, v_a_431_, v_a_432_, v_a_433_, v___x_443_, v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_, lean_box(0));
if (lean_ptr_tag(v___x_444_) == 0)
{
lean_object* v_a_445_; lean_object* v___x_447_; uint8_t v_isShared_448_; uint8_t v_isSharedCheck_463_; 
v_a_445_ = lean_ctor_get(v___x_444_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_463_ == 0)
{
v___x_447_ = v___x_444_;
v_isShared_448_ = v_isSharedCheck_463_;
goto v_resetjp_446_;
}
else
{
lean_inc(v_a_445_);
lean_dec(v___x_444_);
v___x_447_ = lean_box(0);
v_isShared_448_ = v_isSharedCheck_463_;
goto v_resetjp_446_;
}
v_resetjp_446_:
{
lean_object* v_snd_449_; uint8_t v___x_450_; 
v_snd_449_ = lean_ctor_get(v_a_445_, 1);
v___x_450_ = lean_unbox(v_snd_449_);
if (v___x_450_ == 0)
{
lean_object* v_fst_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_457_; 
v_fst_451_ = lean_ctor_get(v_a_445_, 0);
lean_inc(v_fst_451_);
lean_dec(v_a_445_);
v___x_452_ = lean_st_ref_take(v_a_432_);
lean_dec(v___x_452_);
v___x_453_ = lean_st_ref_put(v_a_432_, v___x_441_);
v___x_454_ = lean_st_ref_take(v_a_431_);
lean_dec(v___x_454_);
v___x_455_ = lean_st_ref_put(v_a_431_, v___x_442_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v_fst_451_);
v___x_457_ = v___x_447_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_fst_451_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
return v___x_457_;
}
}
else
{
lean_object* v_fst_459_; lean_object* v___x_461_; 
lean_dec(v___x_442_);
lean_dec(v___x_441_);
v_fst_459_ = lean_ctor_get(v_a_445_, 0);
lean_inc(v_fst_459_);
lean_dec(v_a_445_);
if (v_isShared_448_ == 0)
{
lean_ctor_set(v___x_447_, 0, v_fst_459_);
v___x_461_ = v___x_447_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_fst_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
else
{
lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
lean_dec(v___x_442_);
lean_dec(v___x_441_);
v_a_464_ = lean_ctor_get(v___x_444_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_444_);
if (v_isSharedCheck_471_ == 0)
{
v___x_466_ = v___x_444_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_dec(v___x_444_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_464_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg___boxed(lean_object* v_t_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
uint8_t v_a_boxed_483_; lean_object* v_res_484_; 
v_a_boxed_483_ = lean_unbox(v_a_476_);
v_res_484_ = l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v_t_472_, v_a_473_, v_a_474_, v_a_475_, v_a_boxed_483_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_);
lean_dec(v_a_481_);
lean_dec_ref(v_a_480_);
lean_dec(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec_ref(v_a_475_);
lean_dec(v_a_474_);
lean_dec(v_a_473_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen(lean_object* v_00_u03b1_485_, lean_object* v_t_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, uint8_t v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_){
_start:
{
lean_object* v___x_497_; 
v___x_497_ = l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v_t_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_);
return v___x_497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___boxed(lean_object* v_00_u03b1_498_, lean_object* v_t_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_){
_start:
{
uint8_t v_a_boxed_510_; lean_object* v_res_511_; 
v_a_boxed_510_ = lean_unbox(v_a_503_);
v_res_511_ = l_Lean_Elab_Tactic_Omega_commitWhen(v_00_u03b1_498_, v_t_499_, v_a_500_, v_a_501_, v_a_502_, v_a_boxed_510_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec(v_a_500_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(lean_object* v_t_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, uint8_t v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_523_ = lean_box(v___y_516_);
lean_inc(v___y_521_);
lean_inc_ref(v___y_520_);
lean_inc(v___y_519_);
lean_inc_ref(v___y_518_);
lean_inc(v___y_517_);
lean_inc_ref(v___y_515_);
lean_inc(v___y_514_);
lean_inc(v___y_513_);
v___x_524_ = lean_apply_10(v_t_512_, v___y_513_, v___y_514_, v___y_515_, v___x_523_, v___y_517_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, lean_box(0));
if (lean_ptr_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_535_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_535_ == 0)
{
v___x_527_ = v___x_524_;
v_isShared_528_ = v_isSharedCheck_535_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_a_525_);
lean_dec(v___x_524_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_535_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
uint8_t v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_533_; 
v___x_529_ = 0;
v___x_530_ = lean_box(v___x_529_);
v___x_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_531_, 0, v_a_525_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
if (v_isShared_528_ == 0)
{
lean_ctor_set(v___x_527_, 0, v___x_531_);
v___x_533_ = v___x_527_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v___x_531_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
v_a_536_ = lean_ctor_get(v___x_524_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_524_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_524_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
return v___x_541_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed(lean_object* v_t_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_){
_start:
{
uint8_t v___y_462__boxed_555_; lean_object* v_res_556_; 
v___y_462__boxed_555_ = lean_unbox(v___y_548_);
v_res_556_ = l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(v_t_544_, v___y_545_, v___y_546_, v___y_547_, v___y_462__boxed_555_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_547_);
lean_dec(v___y_546_);
lean_dec(v___y_545_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(lean_object* v_t_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, uint8_t v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_, lean_object* v_a_564_, lean_object* v_a_565_, lean_object* v_a_566_){
_start:
{
lean_object* v___f_568_; lean_object* v___x_569_; 
v___f_568_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed), 11, 1);
lean_closure_set(v___f_568_, 0, v_t_557_);
v___x_569_ = l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v___f_568_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_, v_a_564_, v_a_565_, v_a_566_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___boxed(lean_object* v_t_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
uint8_t v_a_boxed_581_; lean_object* v_res_582_; 
v_a_boxed_581_ = lean_unbox(v_a_574_);
v_res_582_ = l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(v_t_570_, v_a_571_, v_a_572_, v_a_573_, v_a_boxed_581_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_);
lean_dec(v_a_579_);
lean_dec_ref(v_a_578_);
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_573_);
lean_dec(v_a_572_);
lean_dec(v_a_571_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState(lean_object* v_00_u03b1_583_, lean_object* v_t_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_, uint8_t v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(v_t_584_, v_a_585_, v_a_586_, v_a_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_, v_a_592_, v_a_593_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___boxed(lean_object* v_00_u03b1_596_, lean_object* v_t_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_){
_start:
{
uint8_t v_a_boxed_608_; lean_object* v_res_609_; 
v_a_boxed_608_ = lean_unbox(v_a_601_);
v_res_609_ = l_Lean_Elab_Tactic_Omega_withoutModifyingState(v_00_u03b1_596_, v_t_597_, v_a_598_, v_a_599_, v_a_600_, v_a_boxed_608_, v_a_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_);
lean_dec(v_a_606_);
lean_dec_ref(v_a_605_);
lean_dec(v_a_604_);
lean_dec_ref(v_a_603_);
lean_dec(v_a_602_);
lean_dec_ref(v_a_600_);
lean_dec(v_a_599_);
lean_dec(v_a_598_);
return v_res_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f(lean_object* v_n_612_){
_start:
{
lean_object* v___x_613_; lean_object* v_fst_614_; 
v___x_613_ = l_Lean_Expr_getAppFnArgs(v_n_612_);
v_fst_614_ = lean_ctor_get(v___x_613_, 0);
lean_inc(v_fst_614_);
if (lean_obj_tag(v_fst_614_) == 1)
{
lean_object* v_pre_615_; 
v_pre_615_ = lean_ctor_get(v_fst_614_, 0);
lean_inc(v_pre_615_);
if (lean_obj_tag(v_pre_615_) == 1)
{
lean_object* v_pre_616_; 
v_pre_616_ = lean_ctor_get(v_pre_615_, 0);
if (lean_obj_tag(v_pre_616_) == 0)
{
lean_object* v_snd_617_; lean_object* v_str_618_; lean_object* v_str_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v_snd_617_ = lean_ctor_get(v___x_613_, 1);
lean_inc(v_snd_617_);
lean_dec_ref(v___x_613_);
v_str_618_ = lean_ctor_get(v_fst_614_, 1);
lean_inc_ref(v_str_618_);
lean_dec_ref_known(v_fst_614_, 2);
v_str_619_ = lean_ctor_get(v_pre_615_, 1);
lean_inc_ref(v_str_619_);
lean_dec_ref_known(v_pre_615_, 2);
v___x_620_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_621_ = lean_string_dec_eq(v_str_619_, v___x_620_);
lean_dec_ref(v_str_619_);
if (v___x_621_ == 0)
{
lean_object* v___x_622_; 
lean_dec_ref(v_str_618_);
lean_dec(v_snd_617_);
v___x_622_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_622_;
}
else
{
lean_object* v___x_623_; uint8_t v___x_624_; 
v___x_623_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_624_ = lean_string_dec_eq(v_str_618_, v___x_623_);
lean_dec_ref(v_str_618_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; 
lean_dec(v_snd_617_);
v___x_625_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_625_;
}
else
{
lean_object* v___x_626_; lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_626_ = lean_array_get_size(v_snd_617_);
v___x_627_ = lean_unsigned_to_nat(3u);
v___x_628_ = lean_nat_dec_eq(v___x_626_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; 
lean_dec(v_snd_617_);
v___x_629_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_629_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_unsigned_to_nat(2u);
v___x_631_ = lean_array_fget(v_snd_617_, v___x_630_);
lean_dec(v_snd_617_);
v___x_632_ = l_Lean_Expr_nat_x3f(v___x_631_);
lean_dec(v___x_631_);
return v___x_632_;
}
}
}
}
else
{
lean_object* v___x_633_; 
lean_dec_ref_known(v_pre_615_, 2);
lean_dec_ref_known(v_fst_614_, 2);
lean_dec_ref(v___x_613_);
v___x_633_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_633_;
}
}
else
{
lean_object* v___x_634_; 
lean_dec_ref_known(v_fst_614_, 2);
lean_dec(v_pre_615_);
lean_dec_ref(v___x_613_);
v___x_634_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_634_;
}
}
else
{
lean_object* v___x_635_; 
lean_dec(v_fst_614_);
lean_dec_ref(v___x_613_);
v___x_635_ = l_Lean_Expr_nat_x3f(v_n_612_);
return v___x_635_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f___boxed(lean_object* v_n_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v_n_636_);
lean_dec_ref(v_n_636_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_Tactic_Omega_intCast_x3f_spec__0(lean_object* v_a_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = lean_nat_to_int(v_a_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f(lean_object* v_n_640_){
_start:
{
lean_object* v___x_641_; lean_object* v_fst_642_; 
v___x_641_ = l_Lean_Expr_getAppFnArgs(v_n_640_);
v_fst_642_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_fst_642_);
if (lean_obj_tag(v_fst_642_) == 1)
{
lean_object* v_pre_643_; 
v_pre_643_ = lean_ctor_get(v_fst_642_, 0);
lean_inc(v_pre_643_);
if (lean_obj_tag(v_pre_643_) == 1)
{
lean_object* v_pre_644_; 
v_pre_644_ = lean_ctor_get(v_pre_643_, 0);
if (lean_obj_tag(v_pre_644_) == 0)
{
lean_object* v_snd_645_; lean_object* v_str_646_; lean_object* v_str_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v_snd_645_ = lean_ctor_get(v___x_641_, 1);
lean_inc(v_snd_645_);
lean_dec_ref(v___x_641_);
v_str_646_ = lean_ctor_get(v_fst_642_, 1);
lean_inc_ref(v_str_646_);
lean_dec_ref_known(v_fst_642_, 2);
v_str_647_ = lean_ctor_get(v_pre_643_, 1);
lean_inc_ref(v_str_647_);
lean_dec_ref_known(v_pre_643_, 2);
v___x_648_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_649_ = lean_string_dec_eq(v_str_647_, v___x_648_);
lean_dec_ref(v_str_647_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; 
lean_dec_ref(v_str_646_);
lean_dec(v_snd_645_);
v___x_650_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_650_;
}
else
{
lean_object* v___x_651_; uint8_t v___x_652_; 
v___x_651_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_652_ = lean_string_dec_eq(v_str_646_, v___x_651_);
lean_dec_ref(v_str_646_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; 
lean_dec(v_snd_645_);
v___x_653_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_653_;
}
else
{
lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v___x_654_ = lean_array_get_size(v_snd_645_);
v___x_655_ = lean_unsigned_to_nat(3u);
v___x_656_ = lean_nat_dec_eq(v___x_654_, v___x_655_);
if (v___x_656_ == 0)
{
lean_object* v___x_657_; 
lean_dec(v_snd_645_);
v___x_657_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_657_;
}
else
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_658_ = lean_unsigned_to_nat(2u);
v___x_659_ = lean_array_fget(v_snd_645_, v___x_658_);
lean_dec(v_snd_645_);
v___x_660_ = l_Lean_Expr_nat_x3f(v___x_659_);
lean_dec(v___x_659_);
if (!lean_is_scalar(v___x_660_))
{
lean_object* v_val_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_670_; 
v_val_662_ = lean_ctor_get(v___x_660_, 0);
v_isSharedCheck_670_ = !lean_is_exclusive(v___x_660_);
if (v_isSharedCheck_670_ == 0)
{
v___x_664_ = v___x_660_;
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_val_662_);
lean_dec(v___x_660_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_670_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_nat_to_int(v_val_662_);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v___x_666_);
v___x_668_ = v___x_664_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_666_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
return v___x_668_;
}
}
}
else
{
lean_object* v___x_661_; 
v___x_661_ = lean_box(0);
return v___x_661_;
}
}
}
}
}
else
{
lean_object* v___x_671_; 
lean_dec_ref_known(v_pre_643_, 2);
lean_dec_ref_known(v_fst_642_, 2);
lean_dec_ref(v___x_641_);
v___x_671_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_671_;
}
}
else
{
lean_object* v___x_672_; 
lean_dec(v_pre_643_);
lean_dec_ref_known(v_fst_642_, 2);
lean_dec_ref(v___x_641_);
v___x_672_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_672_;
}
}
else
{
lean_object* v___x_673_; 
lean_dec(v_fst_642_);
lean_dec_ref(v___x_641_);
v___x_673_ = l_Lean_Expr_int_x3f(v_n_640_);
return v___x_673_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f___boxed(lean_object* v_n_674_){
_start:
{
lean_object* v_res_675_; 
v_res_675_ = l_Lean_Elab_Tactic_Omega_intCast_x3f(v_n_674_);
lean_dec_ref(v_n_674_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f(lean_object* v_e_691_){
_start:
{
lean_object* v___x_692_; lean_object* v_fst_693_; 
v___x_692_ = l_Lean_Expr_getAppFnArgs(v_e_691_);
v_fst_693_ = lean_ctor_get(v___x_692_, 0);
lean_inc(v_fst_693_);
if (lean_obj_tag(v_fst_693_) == 1)
{
lean_object* v_pre_694_; 
v_pre_694_ = lean_ctor_get(v_fst_693_, 0);
lean_inc(v_pre_694_);
if (lean_obj_tag(v_pre_694_) == 1)
{
lean_object* v_pre_695_; 
v_pre_695_ = lean_ctor_get(v_pre_694_, 0);
if (lean_obj_tag(v_pre_695_) == 0)
{
lean_object* v_snd_696_; lean_object* v_str_697_; lean_object* v_str_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v_snd_696_ = lean_ctor_get(v___x_692_, 1);
lean_inc(v_snd_696_);
lean_dec_ref(v___x_692_);
v_str_697_ = lean_ctor_get(v_fst_693_, 1);
lean_inc_ref(v_str_697_);
lean_dec_ref_known(v_fst_693_, 2);
v_str_698_ = lean_ctor_get(v_pre_694_, 1);
lean_inc_ref(v_str_698_);
lean_dec_ref_known(v_pre_694_, 2);
v___x_699_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_700_ = lean_string_dec_eq(v_str_698_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; uint8_t v___x_702_; 
v___x_701_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0));
v___x_702_ = lean_string_dec_eq(v_str_698_, v___x_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_703_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1));
v___x_704_ = lean_string_dec_eq(v_str_698_, v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_705_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_706_ = lean_string_dec_eq(v_str_698_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; uint8_t v___x_708_; 
v___x_707_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_708_ = lean_string_dec_eq(v_str_698_, v___x_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; uint8_t v___x_710_; 
v___x_709_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_710_ = lean_string_dec_eq(v_str_698_, v___x_709_);
lean_dec_ref(v_str_698_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; 
lean_dec_ref(v_str_697_);
lean_dec(v_snd_696_);
v___x_711_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_711_;
}
else
{
lean_object* v___x_712_; uint8_t v___x_713_; 
v___x_712_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_713_ = lean_string_dec_eq(v_str_697_, v___x_712_);
lean_dec_ref(v_str_697_);
if (v___x_713_ == 0)
{
lean_object* v___x_714_; 
lean_dec(v_snd_696_);
v___x_714_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_714_;
}
else
{
lean_object* v___x_715_; lean_object* v___x_716_; uint8_t v___x_717_; 
v___x_715_ = lean_array_get_size(v_snd_696_);
v___x_716_ = lean_unsigned_to_nat(6u);
v___x_717_ = lean_nat_dec_eq(v___x_715_, v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_718_; 
lean_dec(v_snd_696_);
v___x_718_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_718_;
}
else
{
lean_object* v___f_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
lean_dec_ref(v_e_691_);
v___f_719_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__6));
v___x_720_ = lean_unsigned_to_nat(4u);
v___x_721_ = lean_array_fget(v_snd_696_, v___x_720_);
v___x_722_ = lean_unsigned_to_nat(5u);
v___x_723_ = lean_array_fget(v_snd_696_, v___x_722_);
lean_dec(v_snd_696_);
v___x_724_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_719_, v___x_721_, v___x_723_);
return v___x_724_;
}
}
}
}
else
{
lean_object* v___x_725_; uint8_t v___x_726_; 
lean_dec_ref(v_str_698_);
v___x_725_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_726_ = lean_string_dec_eq(v_str_697_, v___x_725_);
lean_dec_ref(v_str_697_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; 
lean_dec(v_snd_696_);
v___x_727_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_728_ = lean_array_get_size(v_snd_696_);
v___x_729_ = lean_unsigned_to_nat(6u);
v___x_730_ = lean_nat_dec_eq(v___x_728_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; 
lean_dec(v_snd_696_);
v___x_731_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_731_;
}
else
{
lean_object* v___f_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
lean_dec_ref(v_e_691_);
v___f_732_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__8));
v___x_733_ = lean_unsigned_to_nat(4u);
v___x_734_ = lean_array_fget(v_snd_696_, v___x_733_);
v___x_735_ = lean_unsigned_to_nat(5u);
v___x_736_ = lean_array_fget(v_snd_696_, v___x_735_);
lean_dec(v_snd_696_);
v___x_737_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_732_, v___x_734_, v___x_736_);
return v___x_737_;
}
}
}
}
else
{
lean_object* v___x_738_; uint8_t v___x_739_; 
lean_dec_ref(v_str_698_);
v___x_738_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_739_ = lean_string_dec_eq(v_str_697_, v___x_738_);
lean_dec_ref(v_str_697_);
if (v___x_739_ == 0)
{
lean_object* v___x_740_; 
lean_dec(v_snd_696_);
v___x_740_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_740_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_742_; uint8_t v___x_743_; 
v___x_741_ = lean_array_get_size(v_snd_696_);
v___x_742_ = lean_unsigned_to_nat(6u);
v___x_743_ = lean_nat_dec_eq(v___x_741_, v___x_742_);
if (v___x_743_ == 0)
{
lean_object* v___x_744_; 
lean_dec(v_snd_696_);
v___x_744_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_744_;
}
else
{
lean_object* v___f_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; 
lean_dec_ref(v_e_691_);
v___f_745_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__10));
v___x_746_ = lean_unsigned_to_nat(4u);
v___x_747_ = lean_array_fget(v_snd_696_, v___x_746_);
v___x_748_ = lean_unsigned_to_nat(5u);
v___x_749_ = lean_array_fget(v_snd_696_, v___x_748_);
lean_dec(v_snd_696_);
v___x_750_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_745_, v___x_747_, v___x_749_);
return v___x_750_;
}
}
}
}
else
{
lean_object* v___x_751_; uint8_t v___x_752_; 
lean_dec_ref(v_str_698_);
v___x_751_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11));
v___x_752_ = lean_string_dec_eq(v_str_697_, v___x_751_);
lean_dec_ref(v_str_697_);
if (v___x_752_ == 0)
{
lean_object* v___x_753_; 
lean_dec(v_snd_696_);
v___x_753_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_753_;
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; uint8_t v___x_756_; 
v___x_754_ = lean_array_get_size(v_snd_696_);
v___x_755_ = lean_unsigned_to_nat(6u);
v___x_756_ = lean_nat_dec_eq(v___x_754_, v___x_755_);
if (v___x_756_ == 0)
{
lean_object* v___x_757_; 
lean_dec(v_snd_696_);
v___x_757_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_757_;
}
else
{
lean_object* v___f_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
lean_dec_ref(v_e_691_);
v___f_758_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__12));
v___x_759_ = lean_unsigned_to_nat(4u);
v___x_760_ = lean_array_fget(v_snd_696_, v___x_759_);
v___x_761_ = lean_unsigned_to_nat(5u);
v___x_762_ = lean_array_fget(v_snd_696_, v___x_761_);
lean_dec(v_snd_696_);
v___x_763_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_758_, v___x_760_, v___x_762_);
return v___x_763_;
}
}
}
}
else
{
lean_object* v___x_764_; uint8_t v___x_765_; 
lean_dec_ref(v_str_698_);
v___x_764_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13));
v___x_765_ = lean_string_dec_eq(v_str_697_, v___x_764_);
lean_dec_ref(v_str_697_);
if (v___x_765_ == 0)
{
lean_object* v___x_766_; 
lean_dec(v_snd_696_);
v___x_766_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_766_;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_767_ = lean_array_get_size(v_snd_696_);
v___x_768_ = lean_unsigned_to_nat(6u);
v___x_769_ = lean_nat_dec_eq(v___x_767_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; 
lean_dec(v_snd_696_);
v___x_770_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_770_;
}
else
{
lean_object* v___f_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
lean_dec_ref(v_e_691_);
v___f_771_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__14));
v___x_772_ = lean_unsigned_to_nat(4u);
v___x_773_ = lean_array_fget(v_snd_696_, v___x_772_);
v___x_774_ = lean_unsigned_to_nat(5u);
v___x_775_ = lean_array_fget(v_snd_696_, v___x_774_);
lean_dec(v_snd_696_);
v___x_776_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_771_, v___x_773_, v___x_775_);
return v___x_776_;
}
}
}
}
else
{
lean_object* v___x_777_; uint8_t v___x_778_; 
lean_dec_ref(v_str_698_);
v___x_777_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_778_ = lean_string_dec_eq(v_str_697_, v___x_777_);
lean_dec_ref(v_str_697_);
if (v___x_778_ == 0)
{
lean_object* v___x_779_; 
lean_dec(v_snd_696_);
v___x_779_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_779_;
}
else
{
lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_780_ = lean_array_get_size(v_snd_696_);
v___x_781_ = lean_unsigned_to_nat(3u);
v___x_782_ = lean_nat_dec_eq(v___x_780_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; 
lean_dec(v_snd_696_);
v___x_783_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_783_;
}
else
{
lean_object* v___x_784_; lean_object* v___x_785_; 
lean_dec_ref(v_e_691_);
v___x_784_ = lean_unsigned_to_nat(2u);
v___x_785_ = lean_array_fget(v_snd_696_, v___x_784_);
lean_dec(v_snd_696_);
v_e_691_ = v___x_785_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_787_; 
lean_dec_ref_known(v_pre_694_, 2);
lean_dec_ref_known(v_fst_693_, 2);
lean_dec_ref(v___x_692_);
v___x_787_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_787_;
}
}
else
{
lean_object* v___x_788_; 
lean_dec(v_pre_694_);
lean_dec_ref_known(v_fst_693_, 2);
lean_dec_ref(v___x_692_);
v___x_788_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_788_;
}
}
else
{
lean_object* v___x_789_; 
lean_dec(v_fst_693_);
lean_dec_ref(v___x_692_);
v___x_789_ = l_Lean_Expr_nat_x3f(v_e_691_);
lean_dec_ref(v_e_691_);
return v___x_789_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(lean_object* v_f_790_, lean_object* v_x_791_, lean_object* v_y_792_){
_start:
{
lean_object* v___x_793_; 
v___x_793_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v_x_791_);
if (lean_obj_tag(v___x_793_) == 1)
{
lean_object* v_val_794_; lean_object* v___x_795_; 
v_val_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_val_794_);
lean_dec_ref_known(v___x_793_, 1);
v___x_795_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v_y_792_);
if (lean_obj_tag(v___x_795_) == 1)
{
lean_object* v_val_796_; lean_object* v___x_798_; uint8_t v_isShared_799_; uint8_t v_isSharedCheck_804_; 
v_val_796_ = lean_ctor_get(v___x_795_, 0);
v_isSharedCheck_804_ = !lean_is_exclusive(v___x_795_);
if (v_isSharedCheck_804_ == 0)
{
v___x_798_ = v___x_795_;
v_isShared_799_ = v_isSharedCheck_804_;
goto v_resetjp_797_;
}
else
{
lean_inc(v_val_796_);
lean_dec(v___x_795_);
v___x_798_ = lean_box(0);
v_isShared_799_ = v_isSharedCheck_804_;
goto v_resetjp_797_;
}
v_resetjp_797_:
{
lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_800_ = lean_apply_2(v_f_790_, v_val_794_, v_val_796_);
if (v_isShared_799_ == 0)
{
lean_ctor_set(v___x_798_, 0, v___x_800_);
v___x_802_ = v___x_798_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_803_; 
v_reuseFailAlloc_803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_803_, 0, v___x_800_);
v___x_802_ = v_reuseFailAlloc_803_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
return v___x_802_;
}
}
}
else
{
lean_object* v___x_805_; 
lean_dec(v___x_795_);
lean_dec(v_val_794_);
lean_dec_ref(v_f_790_);
v___x_805_ = lean_box(0);
return v___x_805_;
}
}
else
{
lean_object* v___x_806_; 
lean_dec(v___x_793_);
lean_dec_ref(v_y_792_);
lean_dec_ref(v_f_790_);
v___x_806_ = lean_box(0);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f(lean_object* v_e_811_){
_start:
{
lean_object* v___x_812_; lean_object* v_fst_813_; 
v___x_812_ = l_Lean_Expr_getAppFnArgs(v_e_811_);
v_fst_813_ = lean_ctor_get(v___x_812_, 0);
lean_inc(v_fst_813_);
if (lean_obj_tag(v_fst_813_) == 1)
{
lean_object* v_pre_814_; 
v_pre_814_ = lean_ctor_get(v_fst_813_, 0);
lean_inc(v_pre_814_);
if (lean_obj_tag(v_pre_814_) == 1)
{
lean_object* v_pre_815_; 
v_pre_815_ = lean_ctor_get(v_pre_814_, 0);
if (lean_obj_tag(v_pre_815_) == 0)
{
lean_object* v_snd_816_; lean_object* v_str_817_; lean_object* v_str_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v_snd_816_ = lean_ctor_get(v___x_812_, 1);
lean_inc(v_snd_816_);
lean_dec_ref(v___x_812_);
v_str_817_ = lean_ctor_get(v_fst_813_, 1);
lean_inc_ref(v_str_817_);
lean_dec_ref_known(v_fst_813_, 2);
v_str_818_ = lean_ctor_get(v_pre_814_, 1);
lean_inc_ref(v_str_818_);
lean_dec_ref_known(v_pre_814_, 2);
v___x_819_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_820_ = lean_string_dec_eq(v_str_818_, v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_821_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0));
v___x_822_ = lean_string_dec_eq(v_str_818_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_823_; uint8_t v___x_824_; 
v___x_823_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1));
v___x_824_ = lean_string_dec_eq(v_str_818_, v___x_823_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; uint8_t v___x_826_; 
v___x_825_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_826_ = lean_string_dec_eq(v_str_818_, v___x_825_);
if (v___x_826_ == 0)
{
lean_object* v___x_827_; uint8_t v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_828_ = lean_string_dec_eq(v_str_818_, v___x_827_);
if (v___x_828_ == 0)
{
lean_object* v___x_829_; uint8_t v___x_830_; 
v___x_829_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_830_ = lean_string_dec_eq(v_str_818_, v___x_829_);
lean_dec_ref(v_str_818_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; 
lean_dec_ref(v_str_817_);
lean_dec(v_snd_816_);
v___x_831_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_831_;
}
else
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_833_ = lean_string_dec_eq(v_str_817_, v___x_832_);
lean_dec_ref(v_str_817_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
lean_dec(v_snd_816_);
v___x_834_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_834_;
}
else
{
lean_object* v___x_835_; lean_object* v___x_836_; uint8_t v___x_837_; 
v___x_835_ = lean_array_get_size(v_snd_816_);
v___x_836_ = lean_unsigned_to_nat(6u);
v___x_837_ = lean_nat_dec_eq(v___x_835_, v___x_836_);
if (v___x_837_ == 0)
{
lean_object* v___x_838_; 
lean_dec(v_snd_816_);
v___x_838_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_838_;
}
else
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_839_ = lean_unsigned_to_nat(4u);
v___x_840_ = lean_array_fget_borrowed(v_snd_816_, v___x_839_);
v___x_841_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v___x_840_);
if (lean_obj_tag(v___x_841_) == 1)
{
lean_object* v_val_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; 
v_val_842_ = lean_ctor_get(v___x_841_, 0);
lean_inc(v_val_842_);
lean_dec_ref_known(v___x_841_, 1);
v___x_843_ = lean_unsigned_to_nat(5u);
v___x_844_ = lean_array_fget(v_snd_816_, v___x_843_);
lean_dec(v_snd_816_);
v___x_845_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v___x_844_);
if (lean_obj_tag(v___x_845_) == 1)
{
lean_object* v_val_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_854_; 
v_val_846_ = lean_ctor_get(v___x_845_, 0);
v_isSharedCheck_854_ = !lean_is_exclusive(v___x_845_);
if (v_isSharedCheck_854_ == 0)
{
v___x_848_ = v___x_845_;
v_isShared_849_ = v_isSharedCheck_854_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_val_846_);
lean_dec(v___x_845_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_854_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___x_850_; lean_object* v___x_852_; 
v___x_850_ = l_Int_pow(v_val_842_, v_val_846_);
lean_dec(v_val_846_);
lean_dec(v_val_842_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 0, v___x_850_);
v___x_852_ = v___x_848_;
goto v_reusejp_851_;
}
else
{
lean_object* v_reuseFailAlloc_853_; 
v_reuseFailAlloc_853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_853_, 0, v___x_850_);
v___x_852_ = v_reuseFailAlloc_853_;
goto v_reusejp_851_;
}
v_reusejp_851_:
{
return v___x_852_;
}
}
}
else
{
lean_object* v___x_855_; 
lean_dec(v___x_845_);
lean_dec(v_val_842_);
v___x_855_ = lean_box(0);
return v___x_855_;
}
}
else
{
lean_object* v___x_856_; 
lean_dec(v___x_841_);
lean_dec(v_snd_816_);
v___x_856_ = lean_box(0);
return v___x_856_;
}
}
}
}
}
else
{
lean_object* v___x_857_; uint8_t v___x_858_; 
lean_dec_ref(v_str_818_);
v___x_857_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_858_ = lean_string_dec_eq(v_str_817_, v___x_857_);
lean_dec_ref(v_str_817_);
if (v___x_858_ == 0)
{
lean_object* v___x_859_; 
lean_dec(v_snd_816_);
v___x_859_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_859_;
}
else
{
lean_object* v___x_860_; lean_object* v___x_861_; uint8_t v___x_862_; 
v___x_860_ = lean_array_get_size(v_snd_816_);
v___x_861_ = lean_unsigned_to_nat(6u);
v___x_862_ = lean_nat_dec_eq(v___x_860_, v___x_861_);
if (v___x_862_ == 0)
{
lean_object* v___x_863_; 
lean_dec(v_snd_816_);
v___x_863_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_863_;
}
else
{
lean_object* v___f_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v___f_864_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__0));
v___x_865_ = lean_unsigned_to_nat(4u);
v___x_866_ = lean_array_fget(v_snd_816_, v___x_865_);
v___x_867_ = lean_unsigned_to_nat(5u);
v___x_868_ = lean_array_fget(v_snd_816_, v___x_867_);
lean_dec(v_snd_816_);
v___x_869_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_864_, v___x_866_, v___x_868_);
lean_dec(v___x_868_);
lean_dec(v___x_866_);
return v___x_869_;
}
}
}
}
else
{
lean_object* v___x_870_; uint8_t v___x_871_; 
lean_dec_ref(v_str_818_);
v___x_870_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_871_ = lean_string_dec_eq(v_str_817_, v___x_870_);
lean_dec_ref(v_str_817_);
if (v___x_871_ == 0)
{
lean_object* v___x_872_; 
lean_dec(v_snd_816_);
v___x_872_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_872_;
}
else
{
lean_object* v___x_873_; lean_object* v___x_874_; uint8_t v___x_875_; 
v___x_873_ = lean_array_get_size(v_snd_816_);
v___x_874_ = lean_unsigned_to_nat(6u);
v___x_875_ = lean_nat_dec_eq(v___x_873_, v___x_874_);
if (v___x_875_ == 0)
{
lean_object* v___x_876_; 
lean_dec(v_snd_816_);
v___x_876_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_876_;
}
else
{
lean_object* v___f_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___f_877_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__1));
v___x_878_ = lean_unsigned_to_nat(4u);
v___x_879_ = lean_array_fget(v_snd_816_, v___x_878_);
v___x_880_ = lean_unsigned_to_nat(5u);
v___x_881_ = lean_array_fget(v_snd_816_, v___x_880_);
lean_dec(v_snd_816_);
v___x_882_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_877_, v___x_879_, v___x_881_);
lean_dec(v___x_881_);
lean_dec(v___x_879_);
return v___x_882_;
}
}
}
}
else
{
lean_object* v___x_883_; uint8_t v___x_884_; 
lean_dec_ref(v_str_818_);
v___x_883_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11));
v___x_884_ = lean_string_dec_eq(v_str_817_, v___x_883_);
lean_dec_ref(v_str_817_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; 
lean_dec(v_snd_816_);
v___x_885_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_885_;
}
else
{
lean_object* v___x_886_; lean_object* v___x_887_; uint8_t v___x_888_; 
v___x_886_ = lean_array_get_size(v_snd_816_);
v___x_887_ = lean_unsigned_to_nat(6u);
v___x_888_ = lean_nat_dec_eq(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
lean_object* v___x_889_; 
lean_dec(v_snd_816_);
v___x_889_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_889_;
}
else
{
lean_object* v___f_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___f_890_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__2));
v___x_891_ = lean_unsigned_to_nat(4u);
v___x_892_ = lean_array_fget(v_snd_816_, v___x_891_);
v___x_893_ = lean_unsigned_to_nat(5u);
v___x_894_ = lean_array_fget(v_snd_816_, v___x_893_);
lean_dec(v_snd_816_);
v___x_895_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_890_, v___x_892_, v___x_894_);
lean_dec(v___x_894_);
lean_dec(v___x_892_);
return v___x_895_;
}
}
}
}
else
{
lean_object* v___x_896_; uint8_t v___x_897_; 
lean_dec_ref(v_str_818_);
v___x_896_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13));
v___x_897_ = lean_string_dec_eq(v_str_817_, v___x_896_);
lean_dec_ref(v_str_817_);
if (v___x_897_ == 0)
{
lean_object* v___x_898_; 
lean_dec(v_snd_816_);
v___x_898_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_898_;
}
else
{
lean_object* v___x_899_; lean_object* v___x_900_; uint8_t v___x_901_; 
v___x_899_ = lean_array_get_size(v_snd_816_);
v___x_900_ = lean_unsigned_to_nat(6u);
v___x_901_ = lean_nat_dec_eq(v___x_899_, v___x_900_);
if (v___x_901_ == 0)
{
lean_object* v___x_902_; 
lean_dec(v_snd_816_);
v___x_902_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_902_;
}
else
{
lean_object* v___f_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
v___f_903_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__3));
v___x_904_ = lean_unsigned_to_nat(4u);
v___x_905_ = lean_array_fget(v_snd_816_, v___x_904_);
v___x_906_ = lean_unsigned_to_nat(5u);
v___x_907_ = lean_array_fget(v_snd_816_, v___x_906_);
lean_dec(v_snd_816_);
v___x_908_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_903_, v___x_905_, v___x_907_);
lean_dec(v___x_907_);
lean_dec(v___x_905_);
return v___x_908_;
}
}
}
}
else
{
lean_object* v___x_909_; uint8_t v___x_910_; 
lean_dec_ref(v_str_818_);
v___x_909_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_910_ = lean_string_dec_eq(v_str_817_, v___x_909_);
lean_dec_ref(v_str_817_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; 
lean_dec(v_snd_816_);
v___x_911_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_911_;
}
else
{
lean_object* v___x_912_; lean_object* v___x_913_; uint8_t v___x_914_; 
v___x_912_ = lean_array_get_size(v_snd_816_);
v___x_913_ = lean_unsigned_to_nat(3u);
v___x_914_ = lean_nat_dec_eq(v___x_912_, v___x_913_);
if (v___x_914_ == 0)
{
lean_object* v___x_915_; 
lean_dec(v_snd_816_);
v___x_915_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_915_;
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_unsigned_to_nat(2u);
v___x_917_ = lean_array_fget(v_snd_816_, v___x_916_);
lean_dec(v_snd_816_);
v___x_918_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v___x_917_);
if (!lean_is_scalar(v___x_918_))
{
lean_object* v_val_920_; lean_object* v___x_922_; uint8_t v_isShared_923_; uint8_t v_isSharedCheck_928_; 
v_val_920_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_928_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_928_ == 0)
{
v___x_922_ = v___x_918_;
v_isShared_923_ = v_isSharedCheck_928_;
goto v_resetjp_921_;
}
else
{
lean_inc(v_val_920_);
lean_dec(v___x_918_);
v___x_922_ = lean_box(0);
v_isShared_923_ = v_isSharedCheck_928_;
goto v_resetjp_921_;
}
v_resetjp_921_:
{
lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_924_ = lean_nat_to_int(v_val_920_);
if (v_isShared_923_ == 0)
{
lean_ctor_set(v___x_922_, 0, v___x_924_);
v___x_926_ = v___x_922_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_924_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
else
{
lean_object* v___x_919_; 
v___x_919_ = lean_box(0);
return v___x_919_;
}
}
}
}
}
else
{
lean_object* v___x_929_; 
lean_dec_ref_known(v_pre_814_, 2);
lean_dec_ref_known(v_fst_813_, 2);
lean_dec_ref(v___x_812_);
v___x_929_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_929_;
}
}
else
{
lean_object* v___x_930_; 
lean_dec(v_pre_814_);
lean_dec_ref_known(v_fst_813_, 2);
lean_dec_ref(v___x_812_);
v___x_930_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_930_;
}
}
else
{
lean_object* v___x_931_; 
lean_dec(v_fst_813_);
lean_dec_ref(v___x_812_);
v___x_931_ = l_Lean_Expr_int_x3f(v_e_811_);
return v___x_931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(lean_object* v_f_932_, lean_object* v_x_933_, lean_object* v_y_934_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_x_933_);
if (lean_obj_tag(v___x_935_) == 1)
{
lean_object* v_val_936_; lean_object* v___x_937_; 
v_val_936_ = lean_ctor_get(v___x_935_, 0);
lean_inc(v_val_936_);
lean_dec_ref_known(v___x_935_, 1);
v___x_937_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_y_934_);
if (lean_obj_tag(v___x_937_) == 1)
{
lean_object* v_val_938_; lean_object* v___x_940_; uint8_t v_isShared_941_; uint8_t v_isSharedCheck_946_; 
v_val_938_ = lean_ctor_get(v___x_937_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_937_);
if (v_isSharedCheck_946_ == 0)
{
v___x_940_ = v___x_937_;
v_isShared_941_ = v_isSharedCheck_946_;
goto v_resetjp_939_;
}
else
{
lean_inc(v_val_938_);
lean_dec(v___x_937_);
v___x_940_ = lean_box(0);
v_isShared_941_ = v_isSharedCheck_946_;
goto v_resetjp_939_;
}
v_resetjp_939_:
{
lean_object* v___x_942_; lean_object* v___x_944_; 
v___x_942_ = lean_apply_2(v_f_932_, v_val_936_, v_val_938_);
if (v_isShared_941_ == 0)
{
lean_ctor_set(v___x_940_, 0, v___x_942_);
v___x_944_ = v___x_940_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v___x_942_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
else
{
lean_object* v___x_947_; 
lean_dec(v___x_937_);
lean_dec(v_val_936_);
lean_dec_ref(v_f_932_);
v___x_947_ = lean_box(0);
return v___x_947_;
}
}
else
{
lean_object* v___x_948_; 
lean_dec(v___x_935_);
lean_dec_ref(v_f_932_);
v___x_948_ = lean_box(0);
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op___boxed(lean_object* v_f_949_, lean_object* v_x_950_, lean_object* v_y_951_){
_start:
{
lean_object* v_res_952_; 
v_res_952_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v_f_949_, v_x_950_, v_y_951_);
lean_dec_ref(v_y_951_);
lean_dec_ref(v_x_950_);
return v_res_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___boxed(lean_object* v_e_953_){
_start:
{
lean_object* v_res_954_; 
v_res_954_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_e_953_);
lean_dec_ref(v_e_953_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object* v_a_955_, lean_object* v_b_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v___x_962_; 
lean_inc_ref(v_a_955_);
v___x_962_ = l_Lean_Meta_mkEqRefl(v_a_955_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
if (lean_ptr_tag(v___x_962_) == 0)
{
lean_object* v_a_963_; lean_object* v___x_964_; 
v_a_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_a_963_);
lean_dec_ref_known(v___x_962_, 1);
v___x_964_ = l_Lean_Meta_mkEq(v_a_955_, v_b_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
if (lean_ptr_tag(v___x_964_) == 0)
{
lean_object* v_a_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_973_; 
v_a_965_ = lean_ctor_get(v___x_964_, 0);
v_isSharedCheck_973_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_973_ == 0)
{
v___x_967_ = v___x_964_;
v_isShared_968_ = v_isSharedCheck_973_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_a_965_);
lean_dec(v___x_964_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_973_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_971_; 
v___x_969_ = l_Lean_Meta_mkExpectedPropHint(v_a_963_, v_a_965_);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 0, v___x_969_);
v___x_971_ = v___x_967_;
goto v_reusejp_970_;
}
else
{
lean_object* v_reuseFailAlloc_972_; 
v_reuseFailAlloc_972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_972_, 0, v___x_969_);
v___x_971_ = v_reuseFailAlloc_972_;
goto v_reusejp_970_;
}
v_reusejp_970_:
{
return v___x_971_;
}
}
}
else
{
lean_dec(v_a_963_);
return v___x_964_;
}
}
else
{
lean_dec_ref(v_b_956_);
lean_dec_ref(v_a_955_);
return v___x_962_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType___boxed(lean_object* v_a_974_, lean_object* v_b_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
lean_object* v_res_981_; 
v_res_981_ = l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(v_a_974_, v_b_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_);
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
return v_res_981_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(lean_object* v_a_982_, lean_object* v_x_983_){
_start:
{
if (!lean_is_scalar(v_x_983_))
{
lean_object* v_head_985_; lean_object* v_tail_986_; uint8_t v___x_987_; 
v_head_985_ = lean_ctor_get(v_x_983_, 0);
v_tail_986_ = lean_ctor_get(v_x_983_, 1);
v___x_987_ = lean_expr_eqv(v_a_982_, v_head_985_);
if (v___x_987_ == 0)
{
v_x_983_ = v_tail_986_;
goto _start;
}
else
{
return v___x_987_;
}
}
else
{
uint8_t v___x_984_; 
v___x_984_ = 0;
return v___x_984_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0___boxed(lean_object* v_a_989_, lean_object* v_x_990_){
_start:
{
uint8_t v_res_991_; lean_object* v_r_992_; 
v_res_991_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v_a_989_, v_x_990_);
lean_dec(v_x_990_);
lean_dec_ref(v_a_989_);
v_r_992_ = lean_box(v_res_991_);
return v_r_992_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6(void){
_start:
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1001_ = lean_box(0);
v___x_1002_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5));
v___x_1003_ = l_Lean_Expr_const___override(v___x_1002_, v___x_1001_);
return v___x_1003_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9(void){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v___x_1008_ = lean_box(0);
v___x_1009_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8));
v___x_1010_ = l_Lean_Expr_const___override(v___x_1009_, v___x_1008_);
return v___x_1010_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13(void){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; 
v___x_1016_ = lean_box(0);
v___x_1017_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12));
v___x_1018_ = l_Lean_Expr_const___override(v___x_1017_, v___x_1016_);
return v___x_1018_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16(void){
_start:
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; 
v___x_1023_ = lean_box(0);
v___x_1024_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15));
v___x_1025_ = l_Lean_Expr_const___override(v___x_1024_, v___x_1023_);
return v___x_1025_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23(void){
_start:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = lean_unsigned_to_nat(0u);
v___x_1039_ = l_Lean_Level_ofNat(v___x_1038_);
return v___x_1039_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27(void){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = lean_unsigned_to_nat(0u);
v___x_1046_ = l_Lean_mkNatLit(v___x_1045_);
return v___x_1046_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38(void){
_start:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = lean_unsigned_to_nat(0u);
v___x_1070_ = lean_nat_to_int(v___x_1069_);
return v___x_1070_;
}
}
static uint8_t _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39(void){
_start:
{
lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1071_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1072_ = lean_int_dec_le(v___x_1071_, v___x_1071_);
return v___x_1072_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1082_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1083_ = lean_int_neg(v___x_1082_);
return v___x_1083_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45);
v___x_1085_ = l_Int_toNat(v___x_1084_);
return v___x_1085_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1086_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46);
v___x_1087_ = l_Lean_instToExprInt_mkNat(v___x_1086_);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1089_ = l_Int_toNat(v___x_1088_);
return v___x_1089_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48);
v___x_1091_ = l_Lean_instToExprInt_mkNat(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1092_ = lean_box(0);
v___x_1093_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23);
v___x_1094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1093_);
lean_ctor_set(v___x_1094_, 1, v___x_1092_);
return v___x_1094_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51(void){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1095_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1096_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22));
v___x_1097_ = l_Lean_Expr_const___override(v___x_1096_, v___x_1095_);
return v___x_1097_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1102_ = lean_box(0);
v___x_1103_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53));
v___x_1104_ = l_Lean_Expr_const___override(v___x_1103_, v___x_1102_);
return v___x_1104_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57(void){
_start:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1111_ = lean_box(0);
v___x_1112_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56));
v___x_1113_ = l_Lean_Expr_const___override(v___x_1112_, v___x_1111_);
return v___x_1113_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1114_ = lean_box(0);
v___x_1115_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33));
v___x_1116_ = l_Lean_Expr_const___override(v___x_1115_, v___x_1114_);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1117_ = lean_box(0);
v___x_1118_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35));
v___x_1119_ = l_Lean_Expr_const___override(v___x_1118_, v___x_1117_);
return v___x_1119_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60(void){
_start:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1120_ = lean_box(0);
v___x_1121_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37));
v___x_1122_ = l_Lean_Expr_const___override(v___x_1121_, v___x_1120_);
return v___x_1122_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61(void){
_start:
{
lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1123_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1124_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42));
v___x_1125_ = l_Lean_Expr_const___override(v___x_1124_, v___x_1123_);
return v___x_1125_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; 
v___x_1126_ = lean_box(0);
v___x_1127_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44));
v___x_1128_ = l_Lean_Expr_const___override(v___x_1127_, v___x_1126_);
return v___x_1128_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1129_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47);
v___x_1130_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62);
v___x_1131_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1132_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61);
v___x_1133_ = l_Lean_mkApp3(v___x_1132_, v___x_1131_, v___x_1130_, v___x_1129_);
return v___x_1133_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66(void){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1137_ = lean_unsigned_to_nat(1u);
v___x_1138_ = l_Lean_Level_ofNat(v___x_1137_);
return v___x_1138_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; 
v___x_1139_ = lean_box(0);
v___x_1140_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66);
v___x_1141_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v___x_1139_);
return v___x_1141_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68(void){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1142_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67);
v___x_1143_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__65));
v___x_1144_ = l_Lean_Expr_const___override(v___x_1143_, v___x_1142_);
return v___x_1144_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71(void){
_start:
{
lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1149_ = lean_box(0);
v___x_1150_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70));
v___x_1151_ = l_Lean_Expr_const___override(v___x_1150_, v___x_1149_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74(void){
_start:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1156_ = lean_box(0);
v___x_1157_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73));
v___x_1158_ = l_Lean_Expr_const___override(v___x_1157_, v___x_1156_);
return v___x_1158_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94(void){
_start:
{
lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; 
v___x_1197_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1198_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93));
v___x_1199_ = l_Lean_Expr_const___override(v___x_1198_, v___x_1197_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(lean_object* v_e_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___x_1225_; lean_object* v_fst_1226_; 
v___x_1225_ = l_Lean_Expr_getAppFnArgs(v_e_1200_);
v_fst_1226_ = lean_ctor_get(v___x_1225_, 0);
lean_inc(v_fst_1226_);
if (lean_obj_tag(v_fst_1226_) == 1)
{
lean_object* v_pre_1227_; 
v_pre_1227_ = lean_ctor_get(v_fst_1226_, 0);
switch(lean_obj_tag(v_pre_1227_))
{
case 1:
{
lean_object* v_pre_1228_; 
lean_inc_ref(v_pre_1227_);
v_pre_1228_ = lean_ctor_get(v_pre_1227_, 0);
if (lean_obj_tag(v_pre_1228_) == 0)
{
lean_object* v_snd_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1726_; 
v_snd_1229_ = lean_ctor_get(v___x_1225_, 1);
v_isSharedCheck_1726_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1726_ == 0)
{
lean_object* v_unused_1727_; 
v_unused_1727_ = lean_ctor_get(v___x_1225_, 0);
lean_dec(v_unused_1727_);
v___x_1231_ = v___x_1225_;
v_isShared_1232_ = v_isSharedCheck_1726_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_snd_1229_);
lean_dec(v___x_1225_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1726_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v_str_1233_; lean_object* v_str_1234_; lean_object* v___x_1235_; uint8_t v___x_1236_; 
v_str_1233_ = lean_ctor_get(v_fst_1226_, 1);
lean_inc_ref(v_str_1233_);
lean_dec_ref_known(v_fst_1226_, 2);
v_str_1234_ = lean_ctor_get(v_pre_1227_, 1);
lean_inc_ref(v_str_1234_);
lean_dec_ref_known(v_pre_1227_, 2);
v___x_1235_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_1236_ = lean_string_dec_eq(v_str_1234_, v___x_1235_);
if (v___x_1236_ == 0)
{
lean_object* v___x_1237_; uint8_t v___x_1238_; 
v___x_1237_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_1238_ = lean_string_dec_eq(v_str_1234_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; uint8_t v___x_1240_; 
v___x_1239_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__0));
v___x_1240_ = lean_string_dec_eq(v_str_1234_, v___x_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; uint8_t v___x_1242_; 
v___x_1241_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__1));
v___x_1242_ = lean_string_dec_eq(v_str_1234_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1243_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__2));
v___x_1244_ = lean_string_dec_eq(v_str_1234_, v___x_1243_);
lean_dec_ref(v_str_1234_);
if (v___x_1244_ == 0)
{
lean_dec_ref(v_str_1233_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1245_; uint8_t v___x_1246_; 
v___x_1245_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__3));
v___x_1246_ = lean_string_dec_eq(v_str_1233_, v___x_1245_);
lean_dec_ref(v_str_1233_);
if (v___x_1246_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1247_; lean_object* v___x_1248_; uint8_t v___x_1249_; 
v___x_1247_ = lean_array_get_size(v_snd_1229_);
v___x_1248_ = lean_unsigned_to_nat(4u);
v___x_1249_ = lean_nat_dec_eq(v___x_1247_, v___x_1248_);
if (v___x_1249_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1260_; 
v___x_1250_ = lean_unsigned_to_nat(2u);
v___x_1251_ = lean_array_fget(v_snd_1229_, v___x_1250_);
v___x_1252_ = lean_unsigned_to_nat(3u);
v___x_1253_ = lean_array_fget(v_snd_1229_, v___x_1252_);
lean_dec(v_snd_1229_);
v___x_1254_ = lean_box(0);
v___x_1255_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6);
lean_inc(v___x_1253_);
lean_inc(v___x_1251_);
v___x_1256_ = l_Lean_mkAppB(v___x_1255_, v___x_1251_, v___x_1253_);
v___x_1257_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9);
v___x_1258_ = l_Lean_mkAppB(v___x_1257_, v___x_1251_, v___x_1253_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___x_1254_);
lean_ctor_set(v___x_1231_, 0, v___x_1258_);
v___x_1260_ = v___x_1231_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v___x_1258_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v___x_1254_);
v___x_1260_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1261_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1256_);
lean_ctor_set(v___x_1261_, 1, v___x_1260_);
v___x_1262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
return v___x_1262_;
}
}
}
}
}
else
{
lean_object* v___x_1264_; uint8_t v___x_1265_; 
lean_dec_ref(v_str_1234_);
v___x_1264_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__10));
v___x_1265_ = lean_string_dec_eq(v_str_1233_, v___x_1264_);
lean_dec_ref(v_str_1233_);
if (v___x_1265_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; uint8_t v___x_1268_; 
v___x_1266_ = lean_array_get_size(v_snd_1229_);
v___x_1267_ = lean_unsigned_to_nat(4u);
v___x_1268_ = lean_nat_dec_eq(v___x_1266_, v___x_1267_);
if (v___x_1268_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1279_; 
v___x_1269_ = lean_unsigned_to_nat(2u);
v___x_1270_ = lean_array_fget(v_snd_1229_, v___x_1269_);
v___x_1271_ = lean_unsigned_to_nat(3u);
v___x_1272_ = lean_array_fget(v_snd_1229_, v___x_1271_);
lean_dec(v_snd_1229_);
v___x_1273_ = lean_box(0);
v___x_1274_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13);
lean_inc(v___x_1272_);
lean_inc(v___x_1270_);
v___x_1275_ = l_Lean_mkAppB(v___x_1274_, v___x_1270_, v___x_1272_);
v___x_1276_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16);
v___x_1277_ = l_Lean_mkAppB(v___x_1276_, v___x_1270_, v___x_1272_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___x_1273_);
lean_ctor_set(v___x_1231_, 0, v___x_1277_);
v___x_1279_ = v___x_1231_;
goto v_reusejp_1278_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v___x_1277_);
lean_ctor_set(v_reuseFailAlloc_1282_, 1, v___x_1273_);
v___x_1279_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1278_;
}
v_reusejp_1278_:
{
lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1280_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1275_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
v___x_1281_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1281_, 0, v___x_1280_);
return v___x_1281_;
}
}
}
}
}
else
{
lean_object* v___x_1283_; uint8_t v___x_1284_; 
lean_dec_ref(v_str_1234_);
v___x_1283_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__17));
v___x_1284_ = lean_string_dec_eq(v_str_1233_, v___x_1283_);
lean_dec_ref(v_str_1233_);
if (v___x_1284_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v___x_1285_ = lean_array_get_size(v_snd_1229_);
v___x_1286_ = lean_unsigned_to_nat(6u);
v___x_1287_ = lean_nat_dec_eq(v___x_1285_, v___x_1286_);
if (v___x_1287_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v_fst_1291_; 
v___x_1288_ = lean_unsigned_to_nat(5u);
v___x_1289_ = lean_array_fget(v_snd_1229_, v___x_1288_);
v___x_1290_ = l_Lean_Expr_getAppFnArgs(v___x_1289_);
v_fst_1291_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_fst_1291_);
if (lean_obj_tag(v_fst_1291_) == 1)
{
lean_object* v_pre_1292_; 
v_pre_1292_ = lean_ctor_get(v_fst_1291_, 0);
lean_inc(v_pre_1292_);
if (lean_obj_tag(v_pre_1292_) == 1)
{
lean_object* v_pre_1293_; 
v_pre_1293_ = lean_ctor_get(v_pre_1292_, 0);
if (lean_obj_tag(v_pre_1293_) == 0)
{
lean_object* v_snd_1294_; lean_object* v___x_1296_; uint8_t v_isShared_1297_; uint8_t v_isSharedCheck_1493_; 
v_snd_1294_ = lean_ctor_get(v___x_1290_, 1);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1290_);
if (v_isSharedCheck_1493_ == 0)
{
lean_object* v_unused_1494_; 
v_unused_1494_ = lean_ctor_get(v___x_1290_, 0);
lean_dec(v_unused_1494_);
v___x_1296_ = v___x_1290_;
v_isShared_1297_ = v_isSharedCheck_1493_;
goto v_resetjp_1295_;
}
else
{
lean_inc(v_snd_1294_);
lean_dec(v___x_1290_);
v___x_1296_ = lean_box(0);
v_isShared_1297_ = v_isSharedCheck_1493_;
goto v_resetjp_1295_;
}
v_resetjp_1295_:
{
lean_object* v_str_1298_; lean_object* v_str_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1339_; uint8_t v___x_1340_; 
v_str_1298_ = lean_ctor_get(v_fst_1291_, 1);
lean_inc_ref(v_str_1298_);
lean_dec_ref_known(v_fst_1291_, 2);
v_str_1299_ = lean_ctor_get(v_pre_1292_, 1);
lean_inc_ref(v_str_1299_);
lean_dec_ref_known(v_pre_1292_, 2);
v___x_1300_ = lean_unsigned_to_nat(4u);
v___x_1301_ = lean_array_fget(v_snd_1229_, v___x_1300_);
lean_dec(v_snd_1229_);
v___x_1339_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_1340_ = lean_string_dec_eq(v_str_1299_, v___x_1339_);
if (v___x_1340_ == 0)
{
uint8_t v___x_1341_; 
v___x_1341_ = lean_string_dec_eq(v_str_1299_, v___x_1235_);
lean_dec_ref(v_str_1299_);
if (v___x_1341_ == 0)
{
lean_dec(v___x_1301_);
lean_dec_ref(v_str_1298_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1343_ = lean_string_dec_eq(v_str_1298_, v___x_1342_);
lean_dec_ref(v_str_1298_);
if (v___x_1343_ == 0)
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
lean_object* v___x_1344_; lean_object* v___x_1345_; uint8_t v___x_1346_; 
v___x_1344_ = lean_array_get_size(v_snd_1294_);
v___x_1345_ = lean_unsigned_to_nat(3u);
v___x_1346_ = lean_nat_dec_eq(v___x_1344_, v___x_1345_);
if (v___x_1346_ == 0)
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1347_ = lean_unsigned_to_nat(0u);
v___x_1348_ = lean_array_fget_borrowed(v_snd_1294_, v___x_1347_);
if (lean_obj_tag(v___x_1348_) == 4)
{
lean_object* v_declName_1349_; 
v_declName_1349_ = lean_ctor_get(v___x_1348_, 0);
if (lean_obj_tag(v_declName_1349_) == 1)
{
lean_object* v_pre_1350_; 
v_pre_1350_ = lean_ctor_get(v_declName_1349_, 0);
if (lean_obj_tag(v_pre_1350_) == 0)
{
lean_object* v_us_1351_; lean_object* v_str_1352_; lean_object* v___x_1353_; uint8_t v___x_1354_; 
v_us_1351_ = lean_ctor_get(v___x_1348_, 1);
lean_inc(v_us_1351_);
v_str_1352_ = lean_ctor_get(v_declName_1349_, 1);
v___x_1353_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1354_ = lean_string_dec_eq(v_str_1352_, v___x_1353_);
if (v___x_1354_ == 0)
{
lean_dec(v_us_1351_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
if (lean_obj_tag(v_us_1351_) == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v_fst_1358_; 
v___x_1355_ = lean_unsigned_to_nat(2u);
v___x_1356_ = lean_array_fget(v_snd_1294_, v___x_1355_);
lean_dec(v_snd_1294_);
v___x_1357_ = l_Lean_Expr_getAppFnArgs(v___x_1356_);
v_fst_1358_ = lean_ctor_get(v___x_1357_, 0);
lean_inc(v_fst_1358_);
if (lean_obj_tag(v_fst_1358_) == 1)
{
lean_object* v_pre_1359_; 
v_pre_1359_ = lean_ctor_get(v_fst_1358_, 0);
lean_inc(v_pre_1359_);
if (lean_obj_tag(v_pre_1359_) == 1)
{
lean_object* v_pre_1360_; 
v_pre_1360_ = lean_ctor_get(v_pre_1359_, 0);
if (lean_obj_tag(v_pre_1360_) == 0)
{
lean_object* v_snd_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1440_; 
v_snd_1361_ = lean_ctor_get(v___x_1357_, 1);
v_isSharedCheck_1440_ = !lean_is_exclusive(v___x_1357_);
if (v_isSharedCheck_1440_ == 0)
{
lean_object* v_unused_1441_; 
v_unused_1441_ = lean_ctor_get(v___x_1357_, 0);
lean_dec(v_unused_1441_);
v___x_1363_ = v___x_1357_;
v_isShared_1364_ = v_isSharedCheck_1440_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_snd_1361_);
lean_dec(v___x_1357_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1440_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v_str_1365_; lean_object* v_str_1366_; uint8_t v___x_1367_; 
v_str_1365_ = lean_ctor_get(v_fst_1358_, 1);
lean_inc_ref(v_str_1365_);
lean_dec_ref_known(v_fst_1358_, 2);
v_str_1366_ = lean_ctor_get(v_pre_1359_, 1);
lean_inc_ref(v_str_1366_);
lean_dec_ref_known(v_pre_1359_, 2);
v___x_1367_ = lean_string_dec_eq(v_str_1366_, v___x_1339_);
lean_dec_ref(v_str_1366_);
if (v___x_1367_ == 0)
{
lean_dec_ref(v_str_1365_);
lean_del_object(v___x_1363_);
lean_dec(v_snd_1361_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
else
{
lean_object* v___x_1368_; uint8_t v___x_1369_; 
v___x_1368_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_1369_ = lean_string_dec_eq(v_str_1365_, v___x_1368_);
lean_dec_ref(v_str_1365_);
if (v___x_1369_ == 0)
{
lean_del_object(v___x_1363_);
lean_dec(v_snd_1361_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
else
{
lean_object* v___x_1370_; uint8_t v___x_1371_; 
v___x_1370_ = lean_array_get_size(v_snd_1361_);
v___x_1371_ = lean_nat_dec_eq(v___x_1370_, v___x_1286_);
if (v___x_1371_ == 0)
{
lean_del_object(v___x_1363_);
lean_dec(v_snd_1361_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1372_ = lean_array_fget(v_snd_1361_, v___x_1300_);
v___x_1373_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1372_);
if (!lean_is_scalar(v___x_1373_))
{
lean_object* v_val_1374_; uint8_t v___x_1375_; 
v_val_1374_ = lean_ctor_get(v___x_1373_, 0);
lean_inc(v_val_1374_);
lean_dec_ref_known(v___x_1373_, 1);
v___x_1375_ = lean_nat_dec_eq(v_val_1374_, v___x_1347_);
lean_dec(v_val_1374_);
if (v___x_1375_ == 0)
{
lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1380_; 
v___x_1376_ = lean_array_fget(v_snd_1361_, v___x_1288_);
lean_dec(v_snd_1361_);
v___x_1377_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22));
v___x_1378_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23);
if (v_isShared_1364_ == 0)
{
lean_ctor_set_tag(v___x_1363_, 1);
lean_ctor_set(v___x_1363_, 1, v_us_1351_);
lean_ctor_set(v___x_1363_, 0, v___x_1378_);
v___x_1380_ = v___x_1363_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v___x_1378_);
lean_ctor_set(v_reuseFailAlloc_1439_, 1, v_us_1351_);
v___x_1380_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v_b__pos_1387_; lean_object* v___x_1388_; 
lean_inc_ref(v___x_1380_);
v___x_1381_ = l_Lean_Expr_const___override(v___x_1377_, v___x_1380_);
v___x_1382_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__24));
v___x_1383_ = l_Lean_Expr_const___override(v___x_1382_, v_us_1351_);
v___x_1384_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__26));
v___x_1385_ = l_Lean_Expr_const___override(v___x_1384_, v_us_1351_);
v___x_1386_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27);
lean_inc(v___x_1372_);
v_b__pos_1387_ = l_Lean_mkApp4(v___x_1381_, v___x_1383_, v___x_1385_, v___x_1386_, v___x_1372_);
v___x_1388_ = l_Lean_Meta_mkDecideProof(v_b__pos_1387_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_ptr_tag(v___x_1388_) == 0)
{
lean_object* v_a_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1430_; 
v_a_1389_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1430_ == 0)
{
v___x_1391_ = v___x_1388_;
v_isShared_1392_ = v_isSharedCheck_1430_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_a_1389_);
lean_dec(v___x_1388_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1430_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___y_1404_; uint8_t v___x_1420_; 
v___x_1393_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29));
v___x_1394_ = l_Lean_Expr_const___override(v___x_1393_, v_us_1351_);
v___x_1395_ = l_Lean_mkApp3(v___x_1394_, v___x_1372_, v___x_1376_, v_a_1389_);
v___x_1396_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31));
v___x_1397_ = l_Lean_Expr_const___override(v___x_1396_, v_us_1351_);
v___x_1398_ = l_Lean_mkAppB(v___x_1397_, v___x_1356_, v___x_1395_);
v___x_1399_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33));
v___x_1400_ = l_Lean_Expr_const___override(v___x_1399_, v_us_1351_);
v___x_1401_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35));
v___x_1402_ = l_Lean_Expr_const___override(v___x_1401_, v_us_1351_);
v___x_1420_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1421_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42));
v___x_1422_ = l_Lean_Expr_const___override(v___x_1421_, v___x_1380_);
v___x_1423_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1));
v___x_1424_ = l_Lean_Expr_const___override(v___x_1423_, v_us_1351_);
v___x_1425_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44));
v___x_1426_ = l_Lean_Expr_const___override(v___x_1425_, v_us_1351_);
v___x_1427_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47);
v___x_1428_ = l_Lean_mkApp3(v___x_1422_, v___x_1424_, v___x_1426_, v___x_1427_);
v___y_1404_ = v___x_1428_;
goto v___jp_1403_;
}
else
{
lean_object* v___x_1429_; 
lean_dec_ref(v___x_1380_);
v___x_1429_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1404_ = v___x_1429_;
goto v___jp_1403_;
}
v___jp_1403_:
{
lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1412_; 
lean_inc_ref(v___x_1398_);
lean_inc_n(v___x_1289_, 2);
v___x_1405_ = l_Lean_mkApp3(v___x_1402_, v___x_1289_, v___y_1404_, v___x_1398_);
lean_inc(v___x_1301_);
v___x_1406_ = l_Lean_mkApp3(v___x_1400_, v___x_1301_, v___x_1289_, v___x_1405_);
v___x_1407_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37));
v___x_1408_ = l_Lean_Expr_const___override(v___x_1407_, v_us_1351_);
v___x_1409_ = l_Lean_mkApp3(v___x_1408_, v___x_1301_, v___x_1289_, v___x_1398_);
v___x_1410_ = lean_box(0);
if (v_isShared_1297_ == 0)
{
lean_ctor_set_tag(v___x_1296_, 1);
lean_ctor_set(v___x_1296_, 1, v___x_1410_);
lean_ctor_set(v___x_1296_, 0, v___x_1409_);
v___x_1412_ = v___x_1296_;
goto v_reusejp_1411_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v___x_1410_);
v___x_1412_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1411_;
}
v_reusejp_1411_:
{
lean_object* v___x_1414_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___x_1412_);
lean_ctor_set(v___x_1231_, 0, v___x_1406_);
v___x_1414_ = v___x_1231_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v___x_1406_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___x_1416_; 
if (v_isShared_1392_ == 0)
{
lean_ctor_set(v___x_1391_, 0, v___x_1414_);
v___x_1416_ = v___x_1391_;
goto v_reusejp_1415_;
}
else
{
lean_object* v_reuseFailAlloc_1417_; 
v_reuseFailAlloc_1417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1417_, 0, v___x_1414_);
v___x_1416_ = v_reuseFailAlloc_1417_;
goto v_reusejp_1415_;
}
v_reusejp_1415_:
{
return v___x_1416_;
}
}
}
}
}
}
else
{
lean_object* v_a_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1438_; 
lean_dec_ref(v___x_1380_);
lean_dec(v___x_1376_);
lean_dec(v___x_1372_);
lean_dec(v___x_1356_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
v_a_1431_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1433_ = v___x_1388_;
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_a_1431_);
lean_dec(v___x_1388_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1436_; 
if (v_isShared_1434_ == 0)
{
v___x_1436_ = v___x_1433_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_a_1431_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
}
}
}
else
{
lean_dec(v___x_1372_);
lean_del_object(v___x_1363_);
lean_dec(v_snd_1361_);
lean_dec(v___x_1356_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1222_;
}
}
else
{
lean_dec(v___x_1372_);
lean_del_object(v___x_1363_);
lean_dec(v_snd_1361_);
lean_dec(v___x_1356_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1222_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1359_, 2);
lean_dec_ref_known(v_fst_1358_, 2);
lean_dec_ref(v___x_1357_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
}
else
{
lean_dec_ref_known(v_fst_1358_, 2);
lean_dec(v_pre_1359_);
lean_dec_ref(v___x_1357_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
}
else
{
lean_dec(v_fst_1358_);
lean_dec_ref(v___x_1357_);
lean_dec(v___x_1356_);
lean_del_object(v___x_1296_);
lean_del_object(v___x_1231_);
goto v___jp_1302_;
}
}
else
{
lean_dec(v_us_1351_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
}
}
else
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
}
else
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
}
else
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
}
}
}
}
else
{
lean_object* v___x_1442_; uint8_t v___x_1443_; 
lean_dec_ref(v_str_1299_);
v___x_1442_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_1443_ = lean_string_dec_eq(v_str_1298_, v___x_1442_);
lean_dec_ref(v_str_1298_);
if (v___x_1443_ == 0)
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
lean_object* v___x_1444_; uint8_t v___x_1445_; 
v___x_1444_ = lean_array_get_size(v_snd_1294_);
v___x_1445_ = lean_nat_dec_eq(v___x_1444_, v___x_1286_);
if (v___x_1445_ == 0)
{
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1216_;
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1446_ = lean_array_fget(v_snd_1294_, v___x_1300_);
v___x_1447_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1446_);
if (!lean_is_scalar(v___x_1447_))
{
lean_object* v_val_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; 
v_val_1448_ = lean_ctor_get(v___x_1447_, 0);
lean_inc(v_val_1448_);
lean_dec_ref_known(v___x_1447_, 1);
v___x_1449_ = lean_unsigned_to_nat(0u);
v___x_1450_ = lean_nat_dec_eq(v_val_1448_, v___x_1449_);
lean_dec(v_val_1448_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___y_1457_; uint8_t v___x_1490_; 
v___x_1451_ = lean_array_fget(v_snd_1294_, v___x_1288_);
lean_dec(v_snd_1294_);
v___x_1452_ = lean_box(0);
v___x_1453_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51);
v___x_1454_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1455_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54);
v___x_1490_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1490_ == 0)
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63);
v___y_1457_ = v___x_1491_;
goto v___jp_1456_;
}
else
{
lean_object* v___x_1492_; 
v___x_1492_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1457_ = v___x_1492_;
goto v___jp_1456_;
}
v___jp_1456_:
{
lean_object* v_b__pos_1458_; lean_object* v___x_1459_; 
lean_inc(v___x_1446_);
lean_inc_ref(v___y_1457_);
v_b__pos_1458_ = l_Lean_mkApp4(v___x_1453_, v___x_1454_, v___x_1455_, v___y_1457_, v___x_1446_);
v___x_1459_ = l_Lean_Meta_mkDecideProof(v_b__pos_1458_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_ptr_tag(v___x_1459_) == 0)
{
lean_object* v_a_1460_; lean_object* v___x_1462_; uint8_t v_isShared_1463_; uint8_t v_isSharedCheck_1481_; 
v_a_1460_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1481_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1462_ = v___x_1459_;
v_isShared_1463_ = v_isSharedCheck_1481_;
goto v_resetjp_1461_;
}
else
{
lean_inc(v_a_1460_);
lean_dec(v___x_1459_);
v___x_1462_ = lean_box(0);
v_isShared_1463_ = v_isSharedCheck_1481_;
goto v_resetjp_1461_;
}
v_resetjp_1461_:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1464_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57);
v___x_1465_ = l_Lean_mkApp3(v___x_1464_, v___x_1446_, v___x_1451_, v_a_1460_);
v___x_1466_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58);
v___x_1467_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59);
lean_inc_ref(v___x_1465_);
lean_inc_ref(v___y_1457_);
lean_inc_n(v___x_1289_, 2);
v___x_1468_ = l_Lean_mkApp3(v___x_1467_, v___x_1289_, v___y_1457_, v___x_1465_);
lean_inc(v___x_1301_);
v___x_1469_ = l_Lean_mkApp3(v___x_1466_, v___x_1301_, v___x_1289_, v___x_1468_);
v___x_1470_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60);
v___x_1471_ = l_Lean_mkApp3(v___x_1470_, v___x_1301_, v___x_1289_, v___x_1465_);
if (v_isShared_1297_ == 0)
{
lean_ctor_set_tag(v___x_1296_, 1);
lean_ctor_set(v___x_1296_, 1, v___x_1452_);
lean_ctor_set(v___x_1296_, 0, v___x_1471_);
v___x_1473_ = v___x_1296_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v___x_1452_);
v___x_1473_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1475_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___x_1473_);
lean_ctor_set(v___x_1231_, 0, v___x_1469_);
v___x_1475_ = v___x_1231_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v___x_1469_);
lean_ctor_set(v_reuseFailAlloc_1479_, 1, v___x_1473_);
v___x_1475_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
lean_object* v___x_1477_; 
if (v_isShared_1463_ == 0)
{
lean_ctor_set(v___x_1462_, 0, v___x_1475_);
v___x_1477_ = v___x_1462_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v___x_1475_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
}
}
}
else
{
lean_object* v_a_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1489_; 
lean_dec(v___x_1451_);
lean_dec(v___x_1446_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
v_a_1482_ = lean_ctor_get(v___x_1459_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1459_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1484_ = v___x_1459_;
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_a_1482_);
lean_dec(v___x_1459_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
if (v_isShared_1485_ == 0)
{
v___x_1487_ = v___x_1484_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1482_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
else
{
lean_dec(v___x_1446_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1210_;
}
}
else
{
lean_dec(v___x_1446_);
lean_dec(v___x_1301_);
lean_del_object(v___x_1296_);
lean_dec(v_snd_1294_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
goto v___jp_1210_;
}
}
}
}
v___jp_1302_:
{
lean_object* v___x_1303_; lean_object* v_fst_1304_; 
v___x_1303_ = l_Lean_Expr_getAppFnArgs(v___x_1301_);
lean_dec(v___x_1301_);
v_fst_1304_ = lean_ctor_get(v___x_1303_, 0);
lean_inc(v_fst_1304_);
if (lean_obj_tag(v_fst_1304_) == 1)
{
lean_object* v_pre_1305_; 
v_pre_1305_ = lean_ctor_get(v_fst_1304_, 0);
lean_inc(v_pre_1305_);
if (lean_obj_tag(v_pre_1305_) == 1)
{
lean_object* v_pre_1306_; 
v_pre_1306_ = lean_ctor_get(v_pre_1305_, 0);
if (lean_obj_tag(v_pre_1306_) == 0)
{
lean_object* v_snd_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1337_; 
v_snd_1307_ = lean_ctor_get(v___x_1303_, 1);
v_isSharedCheck_1337_ = !lean_is_exclusive(v___x_1303_);
if (v_isSharedCheck_1337_ == 0)
{
lean_object* v_unused_1338_; 
v_unused_1338_ = lean_ctor_get(v___x_1303_, 0);
lean_dec(v_unused_1338_);
v___x_1309_ = v___x_1303_;
v_isShared_1310_ = v_isSharedCheck_1337_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_snd_1307_);
lean_dec(v___x_1303_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1337_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v_str_1311_; lean_object* v_str_1312_; uint8_t v___x_1313_; 
v_str_1311_ = lean_ctor_get(v_fst_1304_, 1);
lean_inc_ref(v_str_1311_);
lean_dec_ref_known(v_fst_1304_, 2);
v_str_1312_ = lean_ctor_get(v_pre_1305_, 1);
lean_inc_ref(v_str_1312_);
lean_dec_ref_known(v_pre_1305_, 2);
v___x_1313_ = lean_string_dec_eq(v_str_1312_, v___x_1235_);
lean_dec_ref(v_str_1312_);
if (v___x_1313_ == 0)
{
lean_dec_ref(v_str_1311_);
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
else
{
lean_object* v___x_1314_; uint8_t v___x_1315_; 
v___x_1314_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1315_ = lean_string_dec_eq(v_str_1311_, v___x_1314_);
lean_dec_ref(v_str_1311_);
if (v___x_1315_ == 0)
{
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
else
{
lean_object* v___x_1316_; lean_object* v___x_1317_; uint8_t v___x_1318_; 
v___x_1316_ = lean_array_get_size(v_snd_1307_);
v___x_1317_ = lean_unsigned_to_nat(3u);
v___x_1318_ = lean_nat_dec_eq(v___x_1316_, v___x_1317_);
if (v___x_1318_ == 0)
{
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
else
{
lean_object* v___x_1319_; lean_object* v___x_1320_; 
v___x_1319_ = lean_unsigned_to_nat(0u);
v___x_1320_ = lean_array_fget_borrowed(v_snd_1307_, v___x_1319_);
if (lean_obj_tag(v___x_1320_) == 4)
{
lean_object* v_declName_1321_; 
v_declName_1321_ = lean_ctor_get(v___x_1320_, 0);
if (lean_obj_tag(v_declName_1321_) == 1)
{
lean_object* v_pre_1322_; 
v_pre_1322_ = lean_ctor_get(v_declName_1321_, 0);
if (lean_obj_tag(v_pre_1322_) == 0)
{
lean_object* v_us_1323_; lean_object* v_str_1324_; lean_object* v___x_1325_; uint8_t v___x_1326_; 
v_us_1323_ = lean_ctor_get(v___x_1320_, 1);
lean_inc(v_us_1323_);
v_str_1324_ = lean_ctor_get(v_declName_1321_, 1);
v___x_1325_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1326_ = lean_string_dec_eq(v_str_1324_, v___x_1325_);
if (v___x_1326_ == 0)
{
lean_dec(v_us_1323_);
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
else
{
if (lean_obj_tag(v_us_1323_) == 0)
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1334_; 
v___x_1327_ = lean_unsigned_to_nat(2u);
v___x_1328_ = lean_array_fget(v_snd_1307_, v___x_1327_);
lean_dec(v_snd_1307_);
v___x_1329_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19));
v___x_1330_ = l_Lean_Expr_const___override(v___x_1329_, v_us_1323_);
v___x_1331_ = l_Lean_mkAppB(v___x_1330_, v___x_1328_, v___x_1289_);
v___x_1332_ = lean_box(0);
if (v_isShared_1310_ == 0)
{
lean_ctor_set_tag(v___x_1309_, 1);
lean_ctor_set(v___x_1309_, 1, v___x_1332_);
lean_ctor_set(v___x_1309_, 0, v___x_1331_);
v___x_1334_ = v___x_1309_;
goto v_reusejp_1333_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1331_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v___x_1332_);
v___x_1334_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1333_;
}
v_reusejp_1333_:
{
lean_object* v___x_1335_; 
v___x_1335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
return v___x_1335_;
}
}
else
{
lean_dec(v_us_1323_);
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
}
else
{
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
else
{
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
else
{
lean_del_object(v___x_1309_);
lean_dec(v_snd_1307_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1305_, 2);
lean_dec_ref_known(v_fst_1304_, 2);
lean_dec_ref(v___x_1303_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
else
{
lean_dec_ref_known(v_fst_1304_, 2);
lean_dec(v_pre_1305_);
lean_dec_ref(v___x_1303_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
else
{
lean_dec(v_fst_1304_);
lean_dec_ref(v___x_1303_);
lean_dec(v___x_1289_);
goto v___jp_1219_;
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1292_, 2);
lean_dec_ref_known(v_fst_1291_, 2);
lean_dec_ref(v___x_1290_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1216_;
}
}
else
{
lean_dec_ref_known(v_fst_1291_, 2);
lean_dec(v_pre_1292_);
lean_dec_ref(v___x_1290_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1216_;
}
}
else
{
lean_dec(v_fst_1291_);
lean_dec_ref(v___x_1290_);
lean_dec(v___x_1289_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1216_;
}
}
}
}
}
else
{
lean_object* v___x_1495_; uint8_t v___x_1496_; 
lean_dec_ref(v_str_1234_);
v___x_1495_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_1496_ = lean_string_dec_eq(v_str_1233_, v___x_1495_);
lean_dec_ref(v_str_1233_);
if (v___x_1496_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1497_; lean_object* v___x_1498_; uint8_t v___x_1499_; 
v___x_1497_ = lean_array_get_size(v_snd_1229_);
v___x_1498_ = lean_unsigned_to_nat(6u);
v___x_1499_ = lean_nat_dec_eq(v___x_1497_, v___x_1498_);
if (v___x_1499_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1500_ = lean_unsigned_to_nat(5u);
v___x_1501_ = lean_array_fget(v_snd_1229_, v___x_1500_);
v___x_1502_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1501_);
if (!lean_is_scalar(v___x_1502_))
{
lean_object* v_val_1503_; lean_object* v___x_1504_; uint8_t v___x_1505_; 
v_val_1503_ = lean_ctor_get(v___x_1502_, 0);
lean_inc(v_val_1503_);
lean_dec_ref_known(v___x_1502_, 1);
v___x_1504_ = lean_unsigned_to_nat(0u);
v___x_1505_ = lean_nat_dec_eq(v_val_1503_, v___x_1504_);
lean_dec(v_val_1503_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___y_1512_; uint8_t v___x_1552_; 
v___x_1506_ = lean_unsigned_to_nat(4u);
v___x_1507_ = lean_array_fget(v_snd_1229_, v___x_1506_);
lean_dec(v_snd_1229_);
v___x_1508_ = lean_box(0);
v___x_1509_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68);
v___x_1510_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1552_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1552_ == 0)
{
lean_object* v___x_1553_; 
v___x_1553_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63);
v___y_1512_ = v___x_1553_;
goto v___jp_1511_;
}
else
{
lean_object* v___x_1554_; 
v___x_1554_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1512_ = v___x_1554_;
goto v___jp_1511_;
}
v___jp_1511_:
{
lean_object* v_ne__zero_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v_pos_1516_; lean_object* v___x_1517_; 
lean_inc_ref_n(v___y_1512_, 2);
lean_inc_n(v___x_1501_, 2);
v_ne__zero_1513_ = l_Lean_mkApp3(v___x_1509_, v___x_1510_, v___x_1501_, v___y_1512_);
v___x_1514_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51);
v___x_1515_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54);
v_pos_1516_ = l_Lean_mkApp4(v___x_1514_, v___x_1510_, v___x_1515_, v___y_1512_, v___x_1501_);
v___x_1517_ = l_Lean_Meta_mkDecideProof(v_ne__zero_1513_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_ptr_tag(v___x_1517_) == 0)
{
lean_object* v_a_1518_; lean_object* v___x_1519_; 
v_a_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_a_1518_);
lean_dec_ref_known(v___x_1517_, 1);
v___x_1519_ = l_Lean_Meta_mkDecideProof(v_pos_1516_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_ptr_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1535_; 
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
v_isSharedCheck_1535_ = !lean_is_exclusive(v___x_1519_);
if (v_isSharedCheck_1535_ == 0)
{
v___x_1522_ = v___x_1519_;
v_isShared_1523_ = v_isSharedCheck_1535_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_a_1520_);
lean_dec(v___x_1519_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1535_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
v___x_1524_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71);
lean_inc(v___x_1501_);
lean_inc(v___x_1507_);
v___x_1525_ = l_Lean_mkApp3(v___x_1524_, v___x_1507_, v___x_1501_, v_a_1518_);
v___x_1526_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74);
v___x_1527_ = l_Lean_mkApp3(v___x_1526_, v___x_1507_, v___x_1501_, v_a_1520_);
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___x_1508_);
lean_ctor_set(v___x_1231_, 0, v___x_1527_);
v___x_1529_ = v___x_1231_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1534_; 
v_reuseFailAlloc_1534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1534_, 0, v___x_1527_);
lean_ctor_set(v_reuseFailAlloc_1534_, 1, v___x_1508_);
v___x_1529_ = v_reuseFailAlloc_1534_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
lean_object* v___x_1530_; lean_object* v___x_1532_; 
v___x_1530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1525_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 0, v___x_1530_);
v___x_1532_ = v___x_1522_;
goto v_reusejp_1531_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1530_);
v___x_1532_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1531_;
}
v_reusejp_1531_:
{
return v___x_1532_;
}
}
}
}
else
{
lean_object* v_a_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1543_; 
lean_dec(v_a_1518_);
lean_dec(v___x_1507_);
lean_dec(v___x_1501_);
lean_del_object(v___x_1231_);
v_a_1536_ = lean_ctor_get(v___x_1519_, 0);
v_isSharedCheck_1543_ = !lean_is_exclusive(v___x_1519_);
if (v_isSharedCheck_1543_ == 0)
{
v___x_1538_ = v___x_1519_;
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_a_1536_);
lean_dec(v___x_1519_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1543_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1541_; 
if (v_isShared_1539_ == 0)
{
v___x_1541_ = v___x_1538_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v_a_1536_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
}
}
else
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1551_; 
lean_dec_ref(v_pos_1516_);
lean_dec(v___x_1507_);
lean_dec(v___x_1501_);
lean_del_object(v___x_1231_);
v_a_1544_ = lean_ctor_get(v___x_1517_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1517_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1546_ = v___x_1517_;
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1517_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1544_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
else
{
lean_dec(v___x_1501_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1207_;
}
}
else
{
lean_dec(v___x_1501_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1207_;
}
}
}
}
}
else
{
lean_object* v___x_1555_; uint8_t v___x_1556_; 
lean_dec_ref(v_str_1234_);
v___x_1555_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1556_ = lean_string_dec_eq(v_str_1233_, v___x_1555_);
lean_dec_ref(v_str_1233_);
if (v___x_1556_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1557_ = lean_array_get_size(v_snd_1229_);
v___x_1558_ = lean_unsigned_to_nat(3u);
v___x_1559_ = lean_nat_dec_eq(v___x_1557_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1560_; lean_object* v___x_1561_; 
v___x_1560_ = lean_unsigned_to_nat(0u);
v___x_1561_ = lean_array_fget_borrowed(v_snd_1229_, v___x_1560_);
if (lean_obj_tag(v___x_1561_) == 4)
{
lean_object* v_declName_1562_; 
v_declName_1562_ = lean_ctor_get(v___x_1561_, 0);
if (lean_obj_tag(v_declName_1562_) == 1)
{
lean_object* v_pre_1563_; 
v_pre_1563_ = lean_ctor_get(v_declName_1562_, 0);
if (lean_obj_tag(v_pre_1563_) == 0)
{
lean_object* v_us_1564_; lean_object* v_str_1565_; lean_object* v___x_1566_; lean_object* v___y_1568_; lean_object* v___y_1569_; uint8_t v___x_1579_; 
v_us_1564_ = lean_ctor_get(v___x_1561_, 1);
lean_inc(v_us_1564_);
v_str_1565_ = lean_ctor_get(v_declName_1562_, 1);
v___x_1566_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1579_ = lean_string_dec_eq(v_str_1565_, v___x_1566_);
if (v___x_1579_ == 0)
{
lean_dec(v_us_1564_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
else
{
if (lean_obj_tag(v_us_1564_) == 0)
{
uint8_t v_splitNatSub_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v_r_1587_; lean_object* v_n_1589_; lean_object* v_x_1590_; lean_object* v_n_1599_; lean_object* v_i_1600_; lean_object* v_x_1609_; 
v_splitNatSub_1580_ = lean_ctor_get_uint8(v_a_1201_, 1);
v___x_1581_ = lean_unsigned_to_nat(2u);
v___x_1582_ = lean_array_fget(v_snd_1229_, v___x_1581_);
lean_dec(v_snd_1229_);
v___x_1583_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78));
v___x_1584_ = l_Lean_Expr_const___override(v___x_1583_, v_us_1564_);
lean_inc(v___x_1582_);
v___x_1585_ = l_Lean_Expr_app___override(v___x_1584_, v___x_1582_);
v___x_1586_ = lean_box(0);
v_r_1587_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_r_1587_, 0, v___x_1585_);
lean_ctor_set(v_r_1587_, 1, v___x_1586_);
if (v_splitNatSub_1580_ == 1)
{
lean_object* v___x_1615_; lean_object* v_fst_1616_; 
v___x_1615_ = l_Lean_Expr_getAppFnArgs(v___x_1582_);
lean_dec(v___x_1582_);
v_fst_1616_ = lean_ctor_get(v___x_1615_, 0);
lean_inc(v_fst_1616_);
if (lean_obj_tag(v_fst_1616_) == 1)
{
lean_object* v_pre_1617_; 
v_pre_1617_ = lean_ctor_get(v_fst_1616_, 0);
lean_inc(v_pre_1617_);
if (lean_obj_tag(v_pre_1617_) == 1)
{
lean_object* v_pre_1618_; 
v_pre_1618_ = lean_ctor_get(v_pre_1617_, 0);
if (lean_obj_tag(v_pre_1618_) == 0)
{
lean_object* v_snd_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1679_; 
v_snd_1619_ = lean_ctor_get(v___x_1615_, 1);
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1615_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; 
v_unused_1680_ = lean_ctor_get(v___x_1615_, 0);
lean_dec(v_unused_1680_);
v___x_1621_ = v___x_1615_;
v_isShared_1622_ = v_isSharedCheck_1679_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_snd_1619_);
lean_dec(v___x_1615_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1679_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v_str_1623_; lean_object* v_str_1624_; lean_object* v___x_1625_; uint8_t v___x_1626_; 
v_str_1623_ = lean_ctor_get(v_fst_1616_, 1);
lean_inc_ref(v_str_1623_);
lean_dec_ref_known(v_fst_1616_, 2);
v_str_1624_ = lean_ctor_get(v_pre_1617_, 1);
lean_inc_ref(v_str_1624_);
lean_dec_ref_known(v_pre_1617_, 2);
v___x_1625_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_1626_ = lean_string_dec_eq(v_str_1624_, v___x_1625_);
if (v___x_1626_ == 0)
{
uint8_t v___x_1627_; 
lean_del_object(v___x_1621_);
v___x_1627_ = lean_string_dec_eq(v_str_1624_, v___x_1566_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
lean_del_object(v___x_1231_);
v___x_1628_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82));
v___x_1629_ = lean_string_dec_eq(v_str_1624_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79));
v___x_1631_ = lean_string_dec_eq(v_str_1624_, v___x_1630_);
lean_dec_ref(v_str_1624_);
if (v___x_1631_ == 0)
{
lean_object* v___x_1632_; 
lean_dec_ref(v_str_1623_);
lean_dec(v_snd_1619_);
v___x_1632_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1632_, 0, v_r_1587_);
return v___x_1632_;
}
else
{
lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1633_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86));
v___x_1634_ = lean_string_dec_eq(v_str_1623_, v___x_1633_);
lean_dec_ref(v_str_1623_);
if (v___x_1634_ == 0)
{
lean_object* v___x_1635_; 
lean_dec(v_snd_1619_);
v___x_1635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1635_, 0, v_r_1587_);
return v___x_1635_;
}
else
{
lean_object* v___x_1636_; uint8_t v___x_1637_; 
v___x_1636_ = lean_array_get_size(v_snd_1619_);
v___x_1637_ = lean_nat_dec_eq(v___x_1636_, v___x_1581_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; 
lean_dec(v_snd_1619_);
v___x_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1638_, 0, v_r_1587_);
return v___x_1638_;
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v___x_1639_ = lean_array_fget(v_snd_1619_, v___x_1560_);
v___x_1640_ = lean_unsigned_to_nat(1u);
v___x_1641_ = lean_array_fget(v_snd_1619_, v___x_1640_);
lean_dec(v_snd_1619_);
v_n_1589_ = v___x_1639_;
v_x_1590_ = v___x_1641_;
goto v___jp_1588_;
}
}
}
}
else
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
lean_dec_ref(v_str_1624_);
v___x_1642_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87));
v___x_1643_ = lean_string_dec_eq(v_str_1623_, v___x_1642_);
lean_dec_ref(v_str_1623_);
if (v___x_1643_ == 0)
{
lean_object* v___x_1644_; 
lean_dec(v_snd_1619_);
v___x_1644_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1644_, 0, v_r_1587_);
return v___x_1644_;
}
else
{
lean_object* v___x_1645_; uint8_t v___x_1646_; 
v___x_1645_ = lean_array_get_size(v_snd_1619_);
v___x_1646_ = lean_nat_dec_eq(v___x_1645_, v___x_1581_);
if (v___x_1646_ == 0)
{
lean_object* v___x_1647_; 
lean_dec(v_snd_1619_);
v___x_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1647_, 0, v_r_1587_);
return v___x_1647_;
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1648_ = lean_array_fget(v_snd_1619_, v___x_1560_);
v___x_1649_ = lean_unsigned_to_nat(1u);
v___x_1650_ = lean_array_fget(v_snd_1619_, v___x_1649_);
lean_dec(v_snd_1619_);
v_n_1599_ = v___x_1648_;
v_i_1600_ = v___x_1650_;
goto v___jp_1598_;
}
}
}
}
else
{
lean_object* v___x_1651_; uint8_t v___x_1652_; 
lean_dec_ref(v_str_1624_);
v___x_1651_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88));
v___x_1652_ = lean_string_dec_eq(v_str_1623_, v___x_1651_);
lean_dec_ref(v_str_1623_);
if (v___x_1652_ == 0)
{
lean_object* v___x_1653_; 
lean_dec(v_snd_1619_);
lean_del_object(v___x_1231_);
v___x_1653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1653_, 0, v_r_1587_);
return v___x_1653_;
}
else
{
lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; 
v___x_1654_ = lean_array_get_size(v_snd_1619_);
v___x_1655_ = lean_unsigned_to_nat(1u);
v___x_1656_ = lean_nat_dec_eq(v___x_1654_, v___x_1655_);
if (v___x_1656_ == 0)
{
lean_object* v___x_1657_; 
lean_dec(v_snd_1619_);
lean_del_object(v___x_1231_);
v___x_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1657_, 0, v_r_1587_);
return v___x_1657_;
}
else
{
lean_object* v___x_1658_; 
v___x_1658_ = lean_array_fget(v_snd_1619_, v___x_1560_);
lean_dec(v_snd_1619_);
v_x_1609_ = v___x_1658_;
goto v___jp_1608_;
}
}
}
}
else
{
lean_object* v___x_1659_; uint8_t v___x_1660_; 
lean_dec_ref(v_str_1624_);
lean_del_object(v___x_1231_);
v___x_1659_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_1660_ = lean_string_dec_eq(v_str_1623_, v___x_1659_);
lean_dec_ref(v_str_1623_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; 
lean_del_object(v___x_1621_);
lean_dec(v_snd_1619_);
v___x_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1661_, 0, v_r_1587_);
return v___x_1661_;
}
else
{
lean_object* v___x_1662_; lean_object* v___x_1663_; uint8_t v___x_1664_; 
v___x_1662_ = lean_array_get_size(v_snd_1619_);
v___x_1663_ = lean_unsigned_to_nat(6u);
v___x_1664_ = lean_nat_dec_eq(v___x_1662_, v___x_1663_);
if (v___x_1664_ == 0)
{
lean_object* v___x_1665_; 
lean_del_object(v___x_1621_);
lean_dec(v_snd_1619_);
v___x_1665_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1665_, 0, v_r_1587_);
return v___x_1665_;
}
else
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1666_ = lean_unsigned_to_nat(4u);
v___x_1667_ = lean_array_fget(v_snd_1619_, v___x_1666_);
v___x_1668_ = lean_unsigned_to_nat(5u);
v___x_1669_ = lean_array_fget(v_snd_1619_, v___x_1668_);
lean_dec(v_snd_1619_);
v___x_1670_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90));
v___x_1671_ = l_Lean_Expr_const___override(v___x_1670_, v_us_1564_);
v___x_1672_ = l_Lean_mkAppB(v___x_1671_, v___x_1667_, v___x_1669_);
v___x_1673_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1672_, v_r_1587_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1675_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set_tag(v___x_1621_, 1);
lean_ctor_set(v___x_1621_, 1, v_r_1587_);
lean_ctor_set(v___x_1621_, 0, v___x_1672_);
v___x_1675_ = v___x_1621_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1677_; 
v_reuseFailAlloc_1677_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1677_, 0, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1677_, 1, v_r_1587_);
v___x_1675_ = v_reuseFailAlloc_1677_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
lean_object* v___x_1676_; 
v___x_1676_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1676_, 0, v___x_1675_);
return v___x_1676_;
}
}
else
{
lean_object* v___x_1678_; 
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1621_);
v___x_1678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1678_, 0, v_r_1587_);
return v___x_1678_;
}
}
}
}
}
}
else
{
lean_object* v___x_1681_; 
lean_dec_ref_known(v_pre_1617_, 2);
lean_dec_ref_known(v_fst_1616_, 2);
lean_dec_ref(v___x_1615_);
lean_del_object(v___x_1231_);
v___x_1681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1681_, 0, v_r_1587_);
return v___x_1681_;
}
}
else
{
lean_object* v___x_1682_; 
lean_dec(v_pre_1617_);
lean_dec_ref_known(v_fst_1616_, 2);
lean_dec_ref(v___x_1615_);
lean_del_object(v___x_1231_);
v___x_1682_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1682_, 0, v_r_1587_);
return v___x_1682_;
}
}
else
{
lean_object* v___x_1683_; 
lean_dec(v_fst_1616_);
lean_dec_ref(v___x_1615_);
lean_del_object(v___x_1231_);
v___x_1683_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1683_, 0, v_r_1587_);
return v___x_1683_;
}
}
else
{
lean_object* v___x_1684_; lean_object* v_fst_1685_; 
v___x_1684_ = l_Lean_Expr_getAppFnArgs(v___x_1582_);
lean_dec(v___x_1582_);
v_fst_1685_ = lean_ctor_get(v___x_1684_, 0);
lean_inc(v_fst_1685_);
if (lean_obj_tag(v_fst_1685_) == 1)
{
lean_object* v_pre_1686_; 
v_pre_1686_ = lean_ctor_get(v_fst_1685_, 0);
lean_inc(v_pre_1686_);
if (lean_obj_tag(v_pre_1686_) == 1)
{
lean_object* v_pre_1687_; 
v_pre_1687_ = lean_ctor_get(v_pre_1686_, 0);
if (lean_obj_tag(v_pre_1687_) == 0)
{
lean_object* v_snd_1688_; lean_object* v_str_1689_; lean_object* v_str_1690_; uint8_t v___x_1691_; 
v_snd_1688_ = lean_ctor_get(v___x_1684_, 1);
lean_inc(v_snd_1688_);
lean_dec_ref(v___x_1684_);
v_str_1689_ = lean_ctor_get(v_fst_1685_, 1);
lean_inc_ref(v_str_1689_);
lean_dec_ref_known(v_fst_1685_, 2);
v_str_1690_ = lean_ctor_get(v_pre_1686_, 1);
lean_inc_ref(v_str_1690_);
lean_dec_ref_known(v_pre_1686_, 2);
v___x_1691_ = lean_string_dec_eq(v_str_1690_, v___x_1566_);
if (v___x_1691_ == 0)
{
lean_object* v___x_1692_; uint8_t v___x_1693_; 
lean_del_object(v___x_1231_);
v___x_1692_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82));
v___x_1693_ = lean_string_dec_eq(v_str_1690_, v___x_1692_);
if (v___x_1693_ == 0)
{
lean_object* v___x_1694_; uint8_t v___x_1695_; 
v___x_1694_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79));
v___x_1695_ = lean_string_dec_eq(v_str_1690_, v___x_1694_);
lean_dec_ref(v_str_1690_);
if (v___x_1695_ == 0)
{
lean_object* v___x_1696_; 
lean_dec_ref(v_str_1689_);
lean_dec(v_snd_1688_);
v___x_1696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1696_, 0, v_r_1587_);
return v___x_1696_;
}
else
{
lean_object* v___x_1697_; uint8_t v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86));
v___x_1698_ = lean_string_dec_eq(v_str_1689_, v___x_1697_);
lean_dec_ref(v_str_1689_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; 
lean_dec(v_snd_1688_);
v___x_1699_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1699_, 0, v_r_1587_);
return v___x_1699_;
}
else
{
lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1700_ = lean_array_get_size(v_snd_1688_);
v___x_1701_ = lean_nat_dec_eq(v___x_1700_, v___x_1581_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; 
lean_dec(v_snd_1688_);
v___x_1702_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1702_, 0, v_r_1587_);
return v___x_1702_;
}
else
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1703_ = lean_array_fget(v_snd_1688_, v___x_1560_);
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_array_fget(v_snd_1688_, v___x_1704_);
lean_dec(v_snd_1688_);
v_n_1589_ = v___x_1703_;
v_x_1590_ = v___x_1705_;
goto v___jp_1588_;
}
}
}
}
else
{
lean_object* v___x_1706_; uint8_t v___x_1707_; 
lean_dec_ref(v_str_1690_);
v___x_1706_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87));
v___x_1707_ = lean_string_dec_eq(v_str_1689_, v___x_1706_);
lean_dec_ref(v_str_1689_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; 
lean_dec(v_snd_1688_);
v___x_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1708_, 0, v_r_1587_);
return v___x_1708_;
}
else
{
lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1709_ = lean_array_get_size(v_snd_1688_);
v___x_1710_ = lean_nat_dec_eq(v___x_1709_, v___x_1581_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; 
lean_dec(v_snd_1688_);
v___x_1711_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1711_, 0, v_r_1587_);
return v___x_1711_;
}
else
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; 
v___x_1712_ = lean_array_fget(v_snd_1688_, v___x_1560_);
v___x_1713_ = lean_unsigned_to_nat(1u);
v___x_1714_ = lean_array_fget(v_snd_1688_, v___x_1713_);
lean_dec(v_snd_1688_);
v_n_1599_ = v___x_1712_;
v_i_1600_ = v___x_1714_;
goto v___jp_1598_;
}
}
}
}
else
{
lean_object* v___x_1715_; uint8_t v___x_1716_; 
lean_dec_ref(v_str_1690_);
v___x_1715_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88));
v___x_1716_ = lean_string_dec_eq(v_str_1689_, v___x_1715_);
lean_dec_ref(v_str_1689_);
if (v___x_1716_ == 0)
{
lean_object* v___x_1717_; 
lean_dec(v_snd_1688_);
lean_del_object(v___x_1231_);
v___x_1717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1717_, 0, v_r_1587_);
return v___x_1717_;
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v___x_1720_; 
v___x_1718_ = lean_array_get_size(v_snd_1688_);
v___x_1719_ = lean_unsigned_to_nat(1u);
v___x_1720_ = lean_nat_dec_eq(v___x_1718_, v___x_1719_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; 
lean_dec(v_snd_1688_);
lean_del_object(v___x_1231_);
v___x_1721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1721_, 0, v_r_1587_);
return v___x_1721_;
}
else
{
lean_object* v___x_1722_; 
v___x_1722_ = lean_array_fget(v_snd_1688_, v___x_1560_);
lean_dec(v_snd_1688_);
v_x_1609_ = v___x_1722_;
goto v___jp_1608_;
}
}
}
}
else
{
lean_object* v___x_1723_; 
lean_dec_ref_known(v_pre_1686_, 2);
lean_dec_ref_known(v_fst_1685_, 2);
lean_dec_ref(v___x_1684_);
lean_del_object(v___x_1231_);
v___x_1723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1723_, 0, v_r_1587_);
return v___x_1723_;
}
}
else
{
lean_object* v___x_1724_; 
lean_dec_ref_known(v_fst_1685_, 2);
lean_dec(v_pre_1686_);
lean_dec_ref(v___x_1684_);
lean_del_object(v___x_1231_);
v___x_1724_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1724_, 0, v_r_1587_);
return v___x_1724_;
}
}
else
{
lean_object* v___x_1725_; 
lean_dec(v_fst_1685_);
lean_dec_ref(v___x_1684_);
lean_del_object(v___x_1231_);
v___x_1725_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_r_1587_);
return v___x_1725_;
}
}
v___jp_1588_:
{
lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; 
v___x_1591_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81));
v___x_1592_ = l_Lean_Expr_const___override(v___x_1591_, v_us_1564_);
v___x_1593_ = l_Lean_mkAppB(v___x_1592_, v_n_1589_, v_x_1590_);
v___x_1594_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1593_, v_r_1587_);
if (v___x_1594_ == 0)
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1593_);
lean_ctor_set(v___x_1595_, 1, v_r_1587_);
v___x_1596_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
return v___x_1596_;
}
else
{
lean_object* v___x_1597_; 
lean_dec_ref(v___x_1593_);
v___x_1597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1597_, 0, v_r_1587_);
return v___x_1597_;
}
}
v___jp_1598_:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; 
v___x_1601_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83));
v___x_1602_ = l_Lean_Expr_const___override(v___x_1601_, v_us_1564_);
v___x_1603_ = l_Lean_mkAppB(v___x_1602_, v_n_1599_, v_i_1600_);
v___x_1604_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1603_, v_r_1587_);
if (v___x_1604_ == 0)
{
lean_object* v___x_1605_; lean_object* v___x_1606_; 
v___x_1605_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1603_);
lean_ctor_set(v___x_1605_, 1, v_r_1587_);
v___x_1606_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
return v___x_1606_;
}
else
{
lean_object* v___x_1607_; 
lean_dec_ref(v___x_1603_);
v___x_1607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1607_, 0, v_r_1587_);
return v___x_1607_;
}
}
v___jp_1608_:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; uint8_t v___x_1613_; 
v___x_1610_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85));
v___x_1611_ = l_Lean_Expr_const___override(v___x_1610_, v_us_1564_);
lean_inc_ref(v_x_1609_);
v___x_1612_ = l_Lean_Expr_app___override(v___x_1611_, v_x_1609_);
v___x_1613_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1612_, v_r_1587_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; 
v___x_1614_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1614_, 0, v___x_1612_);
lean_ctor_set(v___x_1614_, 1, v_r_1587_);
v___y_1568_ = v_x_1609_;
v___y_1569_ = v___x_1614_;
goto v___jp_1567_;
}
else
{
lean_dec_ref(v___x_1612_);
v___y_1568_ = v_x_1609_;
v___y_1569_ = v_r_1587_;
goto v___jp_1567_;
}
}
}
else
{
lean_dec(v_us_1564_);
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
}
v___jp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; uint8_t v___x_1573_; 
v___x_1570_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76));
v___x_1571_ = l_Lean_Expr_const___override(v___x_1570_, v_us_1564_);
v___x_1572_ = l_Lean_Expr_app___override(v___x_1571_, v___y_1568_);
v___x_1573_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1572_, v___y_1569_);
if (v___x_1573_ == 0)
{
lean_object* v___x_1575_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set_tag(v___x_1231_, 1);
lean_ctor_set(v___x_1231_, 1, v___y_1569_);
lean_ctor_set(v___x_1231_, 0, v___x_1572_);
v___x_1575_ = v___x_1231_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v___y_1569_);
v___x_1575_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_object* v___x_1576_; 
v___x_1576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1576_, 0, v___x_1575_);
return v___x_1576_;
}
}
else
{
lean_object* v___x_1578_; 
lean_dec_ref(v___x_1572_);
lean_del_object(v___x_1231_);
v___x_1578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1578_, 0, v___y_1569_);
return v___x_1578_;
}
}
}
else
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
}
else
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
}
else
{
lean_del_object(v___x_1231_);
lean_dec(v_snd_1229_);
goto v___jp_1213_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1227_, 2);
lean_dec_ref_known(v_fst_1226_, 2);
lean_dec_ref(v___x_1225_);
goto v___jp_1213_;
}
}
case 0:
{
lean_object* v_snd_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1758_; 
v_snd_1728_ = lean_ctor_get(v___x_1225_, 1);
v_isSharedCheck_1758_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1758_ == 0)
{
lean_object* v_unused_1759_; 
v_unused_1759_ = lean_ctor_get(v___x_1225_, 0);
lean_dec(v_unused_1759_);
v___x_1730_ = v___x_1225_;
v_isShared_1731_ = v_isSharedCheck_1758_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_snd_1728_);
lean_dec(v___x_1225_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1758_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v_str_1732_; lean_object* v___x_1733_; uint8_t v___x_1734_; 
v_str_1732_ = lean_ctor_get(v_fst_1226_, 1);
lean_inc_ref(v_str_1732_);
lean_dec_ref_known(v_fst_1226_, 2);
v___x_1733_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__91));
v___x_1734_ = lean_string_dec_eq(v_str_1732_, v___x_1733_);
lean_dec_ref(v_str_1732_);
if (v___x_1734_ == 0)
{
lean_del_object(v___x_1730_);
lean_dec(v_snd_1728_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1735_ = lean_array_get_size(v_snd_1728_);
v___x_1736_ = lean_unsigned_to_nat(5u);
v___x_1737_ = lean_nat_dec_eq(v___x_1735_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_del_object(v___x_1730_);
lean_dec(v_snd_1728_);
goto v___jp_1213_;
}
else
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; uint8_t v___x_1742_; 
v___x_1738_ = lean_unsigned_to_nat(0u);
v___x_1739_ = lean_array_fget(v_snd_1728_, v___x_1738_);
v___x_1740_ = lean_box(0);
v___x_1741_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1742_ = lean_expr_eqv(v___x_1739_, v___x_1741_);
if (v___x_1742_ == 0)
{
lean_object* v___x_1743_; 
lean_dec(v___x_1739_);
lean_del_object(v___x_1730_);
lean_dec(v_snd_1728_);
v___x_1743_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1743_, 0, v___x_1740_);
return v___x_1743_;
}
else
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1744_ = lean_unsigned_to_nat(1u);
v___x_1745_ = lean_array_fget(v_snd_1728_, v___x_1744_);
v___x_1746_ = lean_unsigned_to_nat(2u);
v___x_1747_ = lean_array_fget(v_snd_1728_, v___x_1746_);
v___x_1748_ = lean_unsigned_to_nat(3u);
v___x_1749_ = lean_array_fget(v_snd_1728_, v___x_1748_);
v___x_1750_ = lean_unsigned_to_nat(4u);
v___x_1751_ = lean_array_fget(v_snd_1728_, v___x_1750_);
lean_dec(v_snd_1728_);
v___x_1752_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94);
v___x_1753_ = l_Lean_mkApp5(v___x_1752_, v___x_1739_, v___x_1745_, v___x_1747_, v___x_1749_, v___x_1751_);
if (v_isShared_1731_ == 0)
{
lean_ctor_set_tag(v___x_1730_, 1);
lean_ctor_set(v___x_1730_, 1, v___x_1740_);
lean_ctor_set(v___x_1730_, 0, v___x_1753_);
v___x_1755_ = v___x_1730_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v___x_1740_);
v___x_1755_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; 
v___x_1756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1755_);
return v___x_1756_;
}
}
}
}
}
}
default: 
{
lean_dec_ref_known(v_fst_1226_, 2);
lean_dec_ref(v___x_1225_);
goto v___jp_1213_;
}
}
}
else
{
lean_dec(v_fst_1226_);
lean_dec_ref(v___x_1225_);
goto v___jp_1213_;
}
v___jp_1207_:
{
lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1208_ = lean_box(0);
v___x_1209_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1209_, 0, v___x_1208_);
return v___x_1209_;
}
v___jp_1210_:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = lean_box(0);
v___x_1212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1212_, 0, v___x_1211_);
return v___x_1212_;
}
v___jp_1213_:
{
lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
return v___x_1215_;
}
v___jp_1216_:
{
lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1217_ = lean_box(0);
v___x_1218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1218_, 0, v___x_1217_);
return v___x_1218_;
}
v___jp_1219_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; 
v___x_1220_ = lean_box(0);
v___x_1221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1220_);
return v___x_1221_;
}
v___jp_1222_:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = lean_box(0);
v___x_1224_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1224_, 0, v___x_1223_);
return v___x_1224_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___boxed(lean_object* v_e_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_){
_start:
{
lean_object* v_res_1767_; 
v_res_1767_ = l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v_e_1760_, v_a_1761_, v_a_1762_, v_a_1763_, v_a_1764_, v_a_1765_);
lean_dec(v_a_1765_);
lean_dec_ref(v_a_1764_);
lean_dec(v_a_1763_);
lean_dec_ref(v_a_1762_);
lean_dec_ref(v_a_1761_);
lean_dec_ref(v_e_1760_);
return v_res_1767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom(lean_object* v_e_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, uint8_t v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_){
_start:
{
lean_object* v___x_1779_; 
v___x_1779_ = l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v_e_1768_, v_a_1771_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
return v___x_1779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___boxed(lean_object* v_e_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_){
_start:
{
uint8_t v_a_boxed_1791_; lean_object* v_res_1792_; 
v_a_boxed_1791_ = lean_unbox(v_a_1784_);
v_res_1792_ = l_Lean_Elab_Tactic_Omega_analyzeAtom(v_e_1780_, v_a_1781_, v_a_1782_, v_a_1783_, v_a_boxed_1791_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_);
lean_dec(v_a_1789_);
lean_dec_ref(v_a_1788_);
lean_dec(v_a_1787_);
lean_dec_ref(v_a_1786_);
lean_dec(v_a_1785_);
lean_dec_ref(v_a_1783_);
lean_dec(v_a_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_e_1780_);
return v_res_1792_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(lean_object* v_a_1793_, lean_object* v_x_1794_){
_start:
{
if (!lean_is_scalar(v_x_1794_))
{
lean_object* v_key_1796_; lean_object* v_value_1797_; lean_object* v_tail_1798_; uint8_t v___x_1799_; 
v_key_1796_ = lean_ctor_get(v_x_1794_, 0);
v_value_1797_ = lean_ctor_get(v_x_1794_, 1);
v_tail_1798_ = lean_ctor_get(v_x_1794_, 2);
v___x_1799_ = lean_expr_eqv(v_key_1796_, v_a_1793_);
if (v___x_1799_ == 0)
{
v_x_1794_ = v_tail_1798_;
goto _start;
}
else
{
lean_object* v___x_1801_; 
lean_inc(v_value_1797_);
v___x_1801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1801_, 0, v_value_1797_);
return v___x_1801_;
}
}
else
{
lean_object* v___x_1795_; 
v___x_1795_ = lean_box(0);
return v___x_1795_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg___boxed(lean_object* v_a_1802_, lean_object* v_x_1803_){
_start:
{
lean_object* v_res_1804_; 
v_res_1804_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_1802_, v_x_1803_);
lean_dec(v_x_1803_);
lean_dec_ref(v_a_1802_);
return v_res_1804_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(lean_object* v_m_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_buckets_1807_; lean_object* v___x_1808_; uint64_t v___x_1809_; uint64_t v___x_1810_; uint64_t v___x_1811_; uint64_t v_fold_1812_; uint64_t v___x_1813_; uint64_t v___x_1814_; uint64_t v___x_1815_; size_t v___x_1816_; size_t v___x_1817_; size_t v___x_1818_; size_t v___x_1819_; size_t v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v_buckets_1807_ = lean_ctor_get(v_m_1805_, 1);
v___x_1808_ = lean_array_get_size(v_buckets_1807_);
v___x_1809_ = l_Lean_Expr_hash(v_a_1806_);
v___x_1810_ = 32ULL;
v___x_1811_ = lean_uint64_shift_right(v___x_1809_, v___x_1810_);
v_fold_1812_ = lean_uint64_xor(v___x_1809_, v___x_1811_);
v___x_1813_ = 16ULL;
v___x_1814_ = lean_uint64_shift_right(v_fold_1812_, v___x_1813_);
v___x_1815_ = lean_uint64_xor(v_fold_1812_, v___x_1814_);
v___x_1816_ = lean_uint64_to_usize(v___x_1815_);
v___x_1817_ = lean_usize_of_nat(v___x_1808_);
v___x_1818_ = ((size_t)1ULL);
v___x_1819_ = lean_usize_sub(v___x_1817_, v___x_1818_);
v___x_1820_ = lean_usize_land(v___x_1816_, v___x_1819_);
v___x_1821_ = lean_array_uget_borrowed(v_buckets_1807_, v___x_1820_);
v___x_1822_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_1806_, v___x_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg___boxed(lean_object* v_m_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v_m_1823_, v_a_1824_);
lean_dec_ref(v_a_1824_);
lean_dec_ref(v_m_1823_);
return v_res_1825_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(lean_object* v_a_1826_, lean_object* v_x_1827_){
_start:
{
if (!lean_is_scalar(v_x_1827_))
{
lean_object* v_key_1829_; lean_object* v_tail_1830_; uint8_t v___x_1831_; 
v_key_1829_ = lean_ctor_get(v_x_1827_, 0);
v_tail_1830_ = lean_ctor_get(v_x_1827_, 2);
v___x_1831_ = lean_expr_eqv(v_key_1829_, v_a_1826_);
if (v___x_1831_ == 0)
{
v_x_1827_ = v_tail_1830_;
goto _start;
}
else
{
return v___x_1831_;
}
}
else
{
uint8_t v___x_1828_; 
v___x_1828_ = 0;
return v___x_1828_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg___boxed(lean_object* v_a_1833_, lean_object* v_x_1834_){
_start:
{
uint8_t v_res_1835_; lean_object* v_r_1836_; 
v_res_1835_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_1833_, v_x_1834_);
lean_dec(v_x_1834_);
lean_dec_ref(v_a_1833_);
v_r_1836_ = lean_box(v_res_1835_);
return v_r_1836_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(lean_object* v_x_1837_, lean_object* v_x_1838_){
_start:
{
if (!lean_is_scalar(v_x_1838_))
{
lean_object* v_key_1839_; lean_object* v_value_1840_; lean_object* v_tail_1841_; lean_object* v___x_1843_; uint8_t v_isShared_1844_; uint8_t v_isSharedCheck_1864_; 
v_key_1839_ = lean_ctor_get(v_x_1838_, 0);
v_value_1840_ = lean_ctor_get(v_x_1838_, 1);
v_tail_1841_ = lean_ctor_get(v_x_1838_, 2);
v_isSharedCheck_1864_ = !lean_is_exclusive(v_x_1838_);
if (v_isSharedCheck_1864_ == 0)
{
v___x_1843_ = v_x_1838_;
v_isShared_1844_ = v_isSharedCheck_1864_;
goto v_resetjp_1842_;
}
else
{
lean_inc(v_tail_1841_);
lean_inc(v_value_1840_);
lean_inc(v_key_1839_);
lean_dec(v_x_1838_);
v___x_1843_ = lean_box(0);
v_isShared_1844_ = v_isSharedCheck_1864_;
goto v_resetjp_1842_;
}
v_resetjp_1842_:
{
lean_object* v___x_1845_; uint64_t v___x_1846_; uint64_t v___x_1847_; uint64_t v___x_1848_; uint64_t v_fold_1849_; uint64_t v___x_1850_; uint64_t v___x_1851_; uint64_t v___x_1852_; size_t v___x_1853_; size_t v___x_1854_; size_t v___x_1855_; size_t v___x_1856_; size_t v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1860_; 
v___x_1845_ = lean_array_get_size(v_x_1837_);
v___x_1846_ = l_Lean_Expr_hash(v_key_1839_);
v___x_1847_ = 32ULL;
v___x_1848_ = lean_uint64_shift_right(v___x_1846_, v___x_1847_);
v_fold_1849_ = lean_uint64_xor(v___x_1846_, v___x_1848_);
v___x_1850_ = 16ULL;
v___x_1851_ = lean_uint64_shift_right(v_fold_1849_, v___x_1850_);
v___x_1852_ = lean_uint64_xor(v_fold_1849_, v___x_1851_);
v___x_1853_ = lean_uint64_to_usize(v___x_1852_);
v___x_1854_ = lean_usize_of_nat(v___x_1845_);
v___x_1855_ = ((size_t)1ULL);
v___x_1856_ = lean_usize_sub(v___x_1854_, v___x_1855_);
v___x_1857_ = lean_usize_land(v___x_1853_, v___x_1856_);
v___x_1858_ = lean_array_uget_borrowed(v_x_1837_, v___x_1857_);
lean_inc(v___x_1858_);
if (v_isShared_1844_ == 0)
{
lean_ctor_set(v___x_1843_, 2, v___x_1858_);
v___x_1860_ = v___x_1843_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1863_; 
v_reuseFailAlloc_1863_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1863_, 0, v_key_1839_);
lean_ctor_set(v_reuseFailAlloc_1863_, 1, v_value_1840_);
lean_ctor_set(v_reuseFailAlloc_1863_, 2, v___x_1858_);
v___x_1860_ = v_reuseFailAlloc_1863_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
lean_object* v___x_1861_; 
v___x_1861_ = lean_array_uset(v_x_1837_, v___x_1857_, v___x_1860_);
v_x_1837_ = v___x_1861_;
v_x_1838_ = v_tail_1841_;
goto _start;
}
}
}
else
{
return v_x_1837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1865_, lean_object* v_source_1866_, lean_object* v_target_1867_){
_start:
{
lean_object* v___x_1868_; uint8_t v___x_1869_; 
v___x_1868_ = lean_array_get_size(v_source_1866_);
v___x_1869_ = lean_nat_dec_lt(v_i_1865_, v___x_1868_);
if (v___x_1869_ == 0)
{
lean_dec_ref(v_source_1866_);
lean_dec(v_i_1865_);
return v_target_1867_;
}
else
{
lean_object* v_xs_1870_; lean_object* v_es_1871_; lean_object* v___x_1872_; lean_object* v_source_1873_; lean_object* v_target_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v_xs_1870_ = lean_ensure_exclusive_array(v_source_1866_);
v_es_1871_ = lean_array_fget_borrowed(v_xs_1870_, v_i_1865_);
v___x_1872_ = lean_box(0);
v_source_1873_ = lean_array_fset_exclusive_no_dec(v_xs_1870_, v_i_1865_, v___x_1872_);
v_target_1874_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(v_target_1867_, v_es_1871_);
v___x_1875_ = lean_unsigned_to_nat(1u);
v___x_1876_ = lean_nat_add(v_i_1865_, v___x_1875_);
lean_dec(v_i_1865_);
v_i_1865_ = v___x_1876_;
v_source_1866_ = v_source_1873_;
v_target_1867_ = v_target_1874_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(lean_object* v_data_1878_){
_start:
{
lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v_nbuckets_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1879_ = lean_array_get_size(v_data_1878_);
v___x_1880_ = lean_unsigned_to_nat(2u);
v_nbuckets_1881_ = lean_nat_mul(v___x_1879_, v___x_1880_);
v___x_1882_ = lean_unsigned_to_nat(0u);
v___x_1883_ = lean_box(0);
v___x_1884_ = lean_mk_array(v_nbuckets_1881_, v___x_1883_);
v___x_1885_ = lean_array_propagate_mark(v_data_1878_, v___x_1884_);
v___x_1886_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(v___x_1882_, v_data_1878_, v___x_1885_);
return v___x_1886_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(lean_object* v_a_1887_, lean_object* v_b_1888_, lean_object* v_x_1889_){
_start:
{
if (!lean_is_scalar(v_x_1889_))
{
lean_object* v_key_1890_; lean_object* v_value_1891_; lean_object* v_tail_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1904_; 
v_key_1890_ = lean_ctor_get(v_x_1889_, 0);
v_value_1891_ = lean_ctor_get(v_x_1889_, 1);
v_tail_1892_ = lean_ctor_get(v_x_1889_, 2);
v_isSharedCheck_1904_ = !lean_is_exclusive(v_x_1889_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1894_ = v_x_1889_;
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_tail_1892_);
lean_inc(v_value_1891_);
lean_inc(v_key_1890_);
lean_dec(v_x_1889_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1904_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
uint8_t v___x_1896_; 
v___x_1896_ = lean_expr_eqv(v_key_1890_, v_a_1887_);
if (v___x_1896_ == 0)
{
lean_object* v___x_1897_; lean_object* v___x_1899_; 
v___x_1897_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_1887_, v_b_1888_, v_tail_1892_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 2, v___x_1897_);
v___x_1899_ = v___x_1894_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v_key_1890_);
lean_ctor_set(v_reuseFailAlloc_1900_, 1, v_value_1891_);
lean_ctor_set(v_reuseFailAlloc_1900_, 2, v___x_1897_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
return v___x_1899_;
}
}
else
{
lean_object* v___x_1902_; 
lean_dec(v_value_1891_);
lean_dec(v_key_1890_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 1, v_b_1888_);
lean_ctor_set(v___x_1894_, 0, v_a_1887_);
v___x_1902_ = v___x_1894_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_a_1887_);
lean_ctor_set(v_reuseFailAlloc_1903_, 1, v_b_1888_);
lean_ctor_set(v_reuseFailAlloc_1903_, 2, v_tail_1892_);
v___x_1902_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
return v___x_1902_;
}
}
}
}
else
{
lean_dec(v_b_1888_);
lean_dec_ref(v_a_1887_);
return v_x_1889_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(lean_object* v_m_1905_, lean_object* v_a_1906_, lean_object* v_b_1907_){
_start:
{
lean_object* v_size_1908_; lean_object* v_buckets_1909_; lean_object* v___x_1911_; uint8_t v_isShared_1912_; uint8_t v_isSharedCheck_1952_; 
v_size_1908_ = lean_ctor_get(v_m_1905_, 0);
v_buckets_1909_ = lean_ctor_get(v_m_1905_, 1);
v_isSharedCheck_1952_ = !lean_is_exclusive(v_m_1905_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1911_ = v_m_1905_;
v_isShared_1912_ = v_isSharedCheck_1952_;
goto v_resetjp_1910_;
}
else
{
lean_inc(v_buckets_1909_);
lean_inc(v_size_1908_);
lean_dec(v_m_1905_);
v___x_1911_ = lean_box(0);
v_isShared_1912_ = v_isSharedCheck_1952_;
goto v_resetjp_1910_;
}
v_resetjp_1910_:
{
lean_object* v___x_1913_; uint64_t v___x_1914_; uint64_t v___x_1915_; uint64_t v___x_1916_; uint64_t v_fold_1917_; uint64_t v___x_1918_; uint64_t v___x_1919_; uint64_t v___x_1920_; size_t v___x_1921_; size_t v___x_1922_; size_t v___x_1923_; size_t v___x_1924_; size_t v___x_1925_; lean_object* v_bkt_1926_; uint8_t v___x_1927_; 
v___x_1913_ = lean_array_get_size(v_buckets_1909_);
v___x_1914_ = l_Lean_Expr_hash(v_a_1906_);
v___x_1915_ = 32ULL;
v___x_1916_ = lean_uint64_shift_right(v___x_1914_, v___x_1915_);
v_fold_1917_ = lean_uint64_xor(v___x_1914_, v___x_1916_);
v___x_1918_ = 16ULL;
v___x_1919_ = lean_uint64_shift_right(v_fold_1917_, v___x_1918_);
v___x_1920_ = lean_uint64_xor(v_fold_1917_, v___x_1919_);
v___x_1921_ = lean_uint64_to_usize(v___x_1920_);
v___x_1922_ = lean_usize_of_nat(v___x_1913_);
v___x_1923_ = ((size_t)1ULL);
v___x_1924_ = lean_usize_sub(v___x_1922_, v___x_1923_);
v___x_1925_ = lean_usize_land(v___x_1921_, v___x_1924_);
v_bkt_1926_ = lean_array_uget_borrowed(v_buckets_1909_, v___x_1925_);
v___x_1927_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_1906_, v_bkt_1926_);
if (v___x_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v_size_x27_1929_; lean_object* v___x_1930_; lean_object* v_buckets_x27_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; 
v___x_1928_ = lean_unsigned_to_nat(1u);
v_size_x27_1929_ = lean_nat_add(v_size_1908_, v___x_1928_);
lean_dec(v_size_1908_);
lean_inc(v_bkt_1926_);
v___x_1930_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1930_, 0, v_a_1906_);
lean_ctor_set(v___x_1930_, 1, v_b_1907_);
lean_ctor_set(v___x_1930_, 2, v_bkt_1926_);
v_buckets_x27_1931_ = lean_array_uset(v_buckets_1909_, v___x_1925_, v___x_1930_);
v___x_1932_ = lean_unsigned_to_nat(4u);
v___x_1933_ = lean_nat_mul(v_size_x27_1929_, v___x_1932_);
v___x_1934_ = lean_unsigned_to_nat(3u);
v___x_1935_ = lean_nat_div(v___x_1933_, v___x_1934_);
lean_dec(v___x_1933_);
v___x_1936_ = lean_array_get_size(v_buckets_x27_1931_);
v___x_1937_ = lean_nat_dec_le(v___x_1935_, v___x_1936_);
lean_dec(v___x_1935_);
if (v___x_1937_ == 0)
{
lean_object* v_val_1938_; lean_object* v___x_1940_; 
v_val_1938_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(v_buckets_x27_1931_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v_val_1938_);
lean_ctor_set(v___x_1911_, 0, v_size_x27_1929_);
v___x_1940_ = v___x_1911_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v_size_x27_1929_);
lean_ctor_set(v_reuseFailAlloc_1941_, 1, v_val_1938_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
else
{
lean_object* v___x_1943_; 
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v_buckets_x27_1931_);
lean_ctor_set(v___x_1911_, 0, v_size_x27_1929_);
v___x_1943_ = v___x_1911_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v_size_x27_1929_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v_buckets_x27_1931_);
v___x_1943_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
return v___x_1943_;
}
}
}
else
{
lean_object* v___x_1945_; lean_object* v_buckets_x27_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1950_; 
lean_inc(v_bkt_1926_);
v___x_1945_ = lean_box(0);
v_buckets_x27_1946_ = lean_array_uset(v_buckets_1909_, v___x_1925_, v___x_1945_);
v___x_1947_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_1906_, v_b_1907_, v_bkt_1926_);
v___x_1948_ = lean_array_uset(v_buckets_x27_1946_, v___x_1925_, v___x_1947_);
if (v_isShared_1912_ == 0)
{
lean_ctor_set(v___x_1911_, 1, v___x_1948_);
v___x_1950_ = v___x_1911_;
goto v_reusejp_1949_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v_size_1908_);
lean_ctor_set(v_reuseFailAlloc_1951_, 1, v___x_1948_);
v___x_1950_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1949_;
}
v_reusejp_1949_:
{
return v___x_1950_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(lean_object* v_msgData_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v___x_1959_; lean_object* v_env_1960_; uint8_t v___x_1961_; lean_object* v_env_1962_; lean_object* v___x_1963_; lean_object* v_toCold_1964_; lean_object* v_mctx_1965_; lean_object* v_lctx_1966_; lean_object* v_options_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1959_ = lean_st_ref_get(v___y_1957_);
v_env_1960_ = lean_ctor_get(v___x_1959_, 0);
lean_inc_ref(v_env_1960_);
lean_dec(v___x_1959_);
v___x_1961_ = 0;
v_env_1962_ = l_Lean_Environment_setRecordingDeps(v_env_1960_, v___x_1961_);
v___x_1963_ = lean_st_ref_get(v___y_1955_);
v_toCold_1964_ = lean_ctor_get(v___y_1956_, 0);
v_mctx_1965_ = lean_ctor_get(v___x_1963_, 0);
lean_inc_ref(v_mctx_1965_);
lean_dec(v___x_1963_);
v_lctx_1966_ = lean_ctor_get(v___y_1954_, 2);
v_options_1967_ = lean_ctor_get(v_toCold_1964_, 2);
lean_inc_ref(v_options_1967_);
lean_inc_ref(v_lctx_1966_);
v___x_1968_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1968_, 0, v_env_1962_);
lean_ctor_set(v___x_1968_, 1, v_mctx_1965_);
lean_ctor_set(v___x_1968_, 2, v_lctx_1966_);
lean_ctor_set(v___x_1968_, 3, v_options_1967_);
v___x_1969_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1969_, 0, v___x_1968_);
lean_ctor_set(v___x_1969_, 1, v_msgData_1953_);
v___x_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
return v___x_1970_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8___boxed(lean_object* v_msgData_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v_res_1977_; 
v_res_1977_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(v_msgData_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(lean_object* v_cls_1981_, lean_object* v_msg_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v_ref_1988_; lean_object* v___x_1989_; lean_object* v_a_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_2035_; 
v_ref_1988_ = lean_ctor_get(v___y_1985_, 2);
v___x_1989_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(v_msg_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_);
v_a_1990_ = lean_ctor_get(v___x_1989_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v___x_1989_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_1992_ = v___x_1989_;
v_isShared_1993_ = v_isSharedCheck_2035_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_a_1990_);
lean_dec(v___x_1989_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_2035_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
lean_object* v___x_1994_; lean_object* v_traceState_1995_; lean_object* v_env_1996_; lean_object* v_nextMacroScope_1997_; lean_object* v_ngen_1998_; lean_object* v_auxDeclNGen_1999_; lean_object* v_cache_2000_; lean_object* v_recordedDeps_2001_; lean_object* v_messages_2002_; lean_object* v_infoState_2003_; lean_object* v_snapshotTasks_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2034_; 
v___x_1994_ = lean_st_ref_take(v___y_1986_);
v_traceState_1995_ = lean_ctor_get(v___x_1994_, 4);
v_env_1996_ = lean_ctor_get(v___x_1994_, 0);
v_nextMacroScope_1997_ = lean_ctor_get(v___x_1994_, 1);
v_ngen_1998_ = lean_ctor_get(v___x_1994_, 2);
v_auxDeclNGen_1999_ = lean_ctor_get(v___x_1994_, 3);
v_cache_2000_ = lean_ctor_get(v___x_1994_, 5);
v_recordedDeps_2001_ = lean_ctor_get(v___x_1994_, 6);
v_messages_2002_ = lean_ctor_get(v___x_1994_, 7);
v_infoState_2003_ = lean_ctor_get(v___x_1994_, 8);
v_snapshotTasks_2004_ = lean_ctor_get(v___x_1994_, 9);
v_isSharedCheck_2034_ = !lean_is_exclusive(v___x_1994_);
if (v_isSharedCheck_2034_ == 0)
{
v___x_2006_ = v___x_1994_;
v_isShared_2007_ = v_isSharedCheck_2034_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_snapshotTasks_2004_);
lean_inc(v_infoState_2003_);
lean_inc(v_messages_2002_);
lean_inc(v_recordedDeps_2001_);
lean_inc(v_cache_2000_);
lean_inc(v_traceState_1995_);
lean_inc(v_auxDeclNGen_1999_);
lean_inc(v_ngen_1998_);
lean_inc(v_nextMacroScope_1997_);
lean_inc(v_env_1996_);
lean_dec(v___x_1994_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2034_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
uint64_t v_tid_2008_; lean_object* v_traces_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2033_; 
v_tid_2008_ = lean_ctor_get_uint64(v_traceState_1995_, sizeof(void*)*1);
v_traces_2009_ = lean_ctor_get(v_traceState_1995_, 0);
v_isSharedCheck_2033_ = !lean_is_exclusive(v_traceState_1995_);
if (v_isSharedCheck_2033_ == 0)
{
v___x_2011_ = v_traceState_1995_;
v_isShared_2012_ = v_isSharedCheck_2033_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_traces_2009_);
lean_dec(v_traceState_1995_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2033_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; double v___x_2015_; uint8_t v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2024_; 
v___x_2013_ = lean_box(0);
v___x_2014_ = lean_box(0);
v___x_2015_ = lean_float_of_bits(0ULL);
v___x_2016_ = 0;
v___x_2017_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0));
v___x_2018_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_2018_, 0, v_cls_1981_);
lean_ctor_set(v___x_2018_, 1, v___x_2014_);
lean_ctor_set(v___x_2018_, 2, v___x_2017_);
lean_ctor_set_float(v___x_2018_, sizeof(void*)*3, v___x_2015_);
lean_ctor_set_float(v___x_2018_, sizeof(void*)*3 + 8, v___x_2015_);
lean_ctor_set_uint8(v___x_2018_, sizeof(void*)*3 + 16, v___x_2016_);
v___x_2019_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1));
v___x_2020_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2018_);
lean_ctor_set(v___x_2020_, 1, v_a_1990_);
lean_ctor_set(v___x_2020_, 2, v___x_2019_);
lean_inc(v_ref_1988_);
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v_ref_1988_);
lean_ctor_set(v___x_2021_, 1, v___x_2020_);
v___x_2022_ = l_Lean_PersistentArray_push___redArg(v_traces_2009_, v___x_2021_);
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 0, v___x_2022_);
v___x_2024_ = v___x_2011_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_2032_, 0, v___x_2022_);
lean_ctor_set_uint64(v_reuseFailAlloc_2032_, sizeof(void*)*1, v_tid_2008_);
v___x_2024_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2026_; 
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 4, v___x_2024_);
v___x_2026_ = v___x_2006_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_env_1996_);
lean_ctor_set(v_reuseFailAlloc_2031_, 1, v_nextMacroScope_1997_);
lean_ctor_set(v_reuseFailAlloc_2031_, 2, v_ngen_1998_);
lean_ctor_set(v_reuseFailAlloc_2031_, 3, v_auxDeclNGen_1999_);
lean_ctor_set(v_reuseFailAlloc_2031_, 4, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2031_, 5, v_cache_2000_);
lean_ctor_set(v_reuseFailAlloc_2031_, 6, v_recordedDeps_2001_);
lean_ctor_set(v_reuseFailAlloc_2031_, 7, v_messages_2002_);
lean_ctor_set(v_reuseFailAlloc_2031_, 8, v_infoState_2003_);
lean_ctor_set(v_reuseFailAlloc_2031_, 9, v_snapshotTasks_2004_);
v___x_2026_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; lean_object* v___x_2029_; 
v___x_2027_ = lean_st_ref_put(v___y_1986_, v___x_2026_);
if (v_isShared_1993_ == 0)
{
lean_ctor_set(v___x_1992_, 0, v___x_2013_);
v___x_2029_ = v___x_1992_;
goto v_reusejp_2028_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v___x_2013_);
v___x_2029_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2028_;
}
v_reusejp_2028_:
{
return v___x_2029_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___boxed(lean_object* v_cls_2036_, lean_object* v_msg_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_){
_start:
{
lean_object* v_res_2043_; 
v_res_2043_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v_cls_2036_, v_msg_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
lean_dec(v___y_2041_);
lean_dec_ref(v___y_2040_);
lean_dec(v___y_2039_);
lean_dec_ref(v___y_2038_);
return v_res_2043_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(lean_object* v_x_2044_, lean_object* v_x_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_){
_start:
{
if (!lean_is_scalar(v_x_2044_))
{
lean_object* v_head_2053_; lean_object* v_tail_2054_; lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2072_; 
v_head_2053_ = lean_ctor_get(v_x_2044_, 0);
v_tail_2054_ = lean_ctor_get(v_x_2044_, 1);
v_isSharedCheck_2072_ = !lean_is_exclusive(v_x_2044_);
if (v_isSharedCheck_2072_ == 0)
{
v___x_2056_ = v_x_2044_;
v_isShared_2057_ = v_isSharedCheck_2072_;
goto v_resetjp_2055_;
}
else
{
lean_inc(v_tail_2054_);
lean_inc(v_head_2053_);
lean_dec(v_x_2044_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2072_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v___x_2058_; 
v___x_2058_ = lean_infer_type(v_head_2053_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_);
if (lean_ptr_tag(v___x_2058_) == 0)
{
lean_object* v_a_2059_; lean_object* v___x_2061_; 
v_a_2059_ = lean_ctor_get(v___x_2058_, 0);
lean_inc(v_a_2059_);
lean_dec_ref_known(v___x_2058_, 1);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 1, v_x_2045_);
lean_ctor_set(v___x_2056_, 0, v_a_2059_);
v___x_2061_ = v___x_2056_;
goto v_reusejp_2060_;
}
else
{
lean_object* v_reuseFailAlloc_2063_; 
v_reuseFailAlloc_2063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2063_, 0, v_a_2059_);
lean_ctor_set(v_reuseFailAlloc_2063_, 1, v_x_2045_);
v___x_2061_ = v_reuseFailAlloc_2063_;
goto v_reusejp_2060_;
}
v_reusejp_2060_:
{
v_x_2044_ = v_tail_2054_;
v_x_2045_ = v___x_2061_;
goto _start;
}
}
else
{
lean_object* v_a_2064_; lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2071_; 
lean_del_object(v___x_2056_);
lean_dec(v_tail_2054_);
lean_dec(v_x_2045_);
v_a_2064_ = lean_ctor_get(v___x_2058_, 0);
v_isSharedCheck_2071_ = !lean_is_exclusive(v___x_2058_);
if (v_isSharedCheck_2071_ == 0)
{
v___x_2066_ = v___x_2058_;
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
else
{
lean_inc(v_a_2064_);
lean_dec(v___x_2058_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2071_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v___x_2069_; 
if (v_isShared_2067_ == 0)
{
v___x_2069_ = v___x_2066_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_a_2064_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
}
else
{
lean_object* v___x_2051_; lean_object* v___x_2052_; 
v___x_2051_ = l_List_reverse___redArg(v_x_2045_);
v___x_2052_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2051_);
return v___x_2052_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg___boxed(lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_){
_start:
{
lean_object* v_res_2080_; 
v_res_2080_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v_x_2073_, v_x_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__3(lean_object* v_a_2081_, lean_object* v_a_2082_){
_start:
{
if (!lean_is_scalar(v_a_2081_))
{
lean_object* v_head_2084_; lean_object* v_tail_2085_; lean_object* v___x_2087_; uint8_t v_isShared_2088_; uint8_t v_isSharedCheck_2094_; 
v_head_2084_ = lean_ctor_get(v_a_2081_, 0);
v_tail_2085_ = lean_ctor_get(v_a_2081_, 1);
v_isSharedCheck_2094_ = !lean_is_exclusive(v_a_2081_);
if (v_isSharedCheck_2094_ == 0)
{
v___x_2087_ = v_a_2081_;
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
else
{
lean_inc(v_tail_2085_);
lean_inc(v_head_2084_);
lean_dec(v_a_2081_);
v___x_2087_ = lean_box(0);
v_isShared_2088_ = v_isSharedCheck_2094_;
goto v_resetjp_2086_;
}
v_resetjp_2086_:
{
lean_object* v___x_2089_; lean_object* v___x_2091_; 
v___x_2089_ = l_Lean_MessageData_ofExpr(v_head_2084_);
if (v_isShared_2088_ == 0)
{
lean_ctor_set(v___x_2087_, 1, v_a_2082_);
lean_ctor_set(v___x_2087_, 0, v___x_2089_);
v___x_2091_ = v___x_2087_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2093_; 
v_reuseFailAlloc_2093_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2093_, 0, v___x_2089_);
lean_ctor_set(v_reuseFailAlloc_2093_, 1, v_a_2082_);
v___x_2091_ = v_reuseFailAlloc_2093_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
v_a_2081_ = v_tail_2085_;
v_a_2082_ = v___x_2091_;
goto _start;
}
}
}
else
{
lean_object* v___x_2083_; 
v___x_2083_ = l_List_reverse___redArg(v_a_2082_);
return v___x_2083_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4(void){
_start:
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; 
v___x_2101_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__1));
v___x_2102_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__3));
v___x_2103_ = l_Lean_Name_append(v___x_2102_, v___x_2101_);
return v___x_2103_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__6(void){
_start:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; 
v___x_2105_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__5));
v___x_2106_ = l_Lean_stringToMessageData(v___x_2105_);
return v___x_2106_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__8(void){
_start:
{
lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2108_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__7));
v___x_2109_ = l_Lean_stringToMessageData(v___x_2108_);
return v___x_2109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup(lean_object* v_e_2110_, lean_object* v_a_2111_, lean_object* v_a_2112_, lean_object* v_a_2113_, uint8_t v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; 
v___x_2121_ = lean_st_ref_get(v_a_2112_);
v___x_2122_ = l_Lean_Meta_Canonicalizer_canon(v_e_2110_, v_a_2114_, v_a_2115_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_);
if (lean_ptr_tag(v___x_2122_) == 0)
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2221_; 
v_a_2123_ = lean_ctor_get(v___x_2122_, 0);
v_isSharedCheck_2221_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2221_ == 0)
{
v___x_2125_ = v___x_2122_;
v_isShared_2126_ = v_isSharedCheck_2221_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2122_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2221_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___x_2139_; 
v___x_2139_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v___x_2121_, v_a_2123_);
lean_dec(v___x_2121_);
if (!lean_is_scalar(v___x_2139_))
{
lean_object* v_val_2211_; lean_object* v___x_2213_; uint8_t v_isShared_2214_; uint8_t v_isSharedCheck_2220_; 
lean_del_object(v___x_2125_);
lean_dec(v_a_2123_);
v_val_2211_ = lean_ctor_get(v___x_2139_, 0);
v_isSharedCheck_2220_ = !lean_is_exclusive(v___x_2139_);
if (v_isSharedCheck_2220_ == 0)
{
v___x_2213_ = v___x_2139_;
v_isShared_2214_ = v_isSharedCheck_2220_;
goto v_resetjp_2212_;
}
else
{
lean_inc(v_val_2211_);
lean_dec(v___x_2139_);
v___x_2213_ = lean_box(0);
v_isShared_2214_ = v_isSharedCheck_2220_;
goto v_resetjp_2212_;
}
v_resetjp_2212_:
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2218_; 
v___x_2215_ = lean_box(0);
v___x_2216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2216_, 0, v_val_2211_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
if (v_isShared_2214_ == 0)
{
lean_ctor_set_tag(v___x_2213_, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2216_);
v___x_2218_ = v___x_2213_;
goto v_reusejp_2217_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v___x_2216_);
v___x_2218_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2217_;
}
v_reusejp_2217_:
{
return v___x_2218_;
}
}
}
else
{
lean_object* v_toCold_2140_; lean_object* v_options_2141_; lean_object* v_inheritedTraceOptions_2142_; uint8_t v_hasTrace_2143_; lean_object* v___x_2144_; lean_object* v___y_2146_; lean_object* v___y_2147_; lean_object* v___y_2148_; uint8_t v___y_2149_; lean_object* v___y_2150_; lean_object* v___y_2151_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___y_2154_; 
v_toCold_2140_ = lean_ctor_get(v_a_2118_, 0);
v_options_2141_ = lean_ctor_get(v_toCold_2140_, 2);
v_inheritedTraceOptions_2142_ = lean_ctor_get(v_toCold_2140_, 11);
v_hasTrace_2143_ = lean_ctor_get_uint8(v_options_2141_, sizeof(void*)*1);
v___x_2144_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__1));
if (v_hasTrace_2143_ == 0)
{
v___y_2146_ = v_a_2111_;
v___y_2147_ = v_a_2112_;
v___y_2148_ = v_a_2113_;
v___y_2149_ = v_a_2114_;
v___y_2150_ = v_a_2115_;
v___y_2151_ = v_a_2116_;
v___y_2152_ = v_a_2117_;
v___y_2153_ = v_a_2118_;
v___y_2154_ = v_a_2119_;
goto v___jp_2145_;
}
else
{
lean_object* v___x_2197_; uint8_t v___x_2198_; 
v___x_2197_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__4, &l_Lean_Elab_Tactic_Omega_lookup___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4);
v___x_2198_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2142_, v_options_2141_, v___x_2197_);
if (v___x_2198_ == 0)
{
v___y_2146_ = v_a_2111_;
v___y_2147_ = v_a_2112_;
v___y_2148_ = v_a_2113_;
v___y_2149_ = v_a_2114_;
v___y_2150_ = v_a_2115_;
v___y_2151_ = v_a_2116_;
v___y_2152_ = v_a_2117_;
v___y_2153_ = v_a_2118_;
v___y_2154_ = v_a_2119_;
goto v___jp_2145_;
}
else
{
lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; 
v___x_2199_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__8, &l_Lean_Elab_Tactic_Omega_lookup___closed__8_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__8);
lean_inc(v_a_2123_);
v___x_2200_ = l_Lean_MessageData_ofExpr(v_a_2123_);
v___x_2201_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2201_, 0, v___x_2199_);
lean_ctor_set(v___x_2201_, 1, v___x_2200_);
v___x_2202_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v___x_2144_, v___x_2201_, v_a_2116_, v_a_2117_, v_a_2118_, v_a_2119_);
if (lean_ptr_tag(v___x_2202_) == 0)
{
lean_dec_ref_known(v___x_2202_, 1);
v___y_2146_ = v_a_2111_;
v___y_2147_ = v_a_2112_;
v___y_2148_ = v_a_2113_;
v___y_2149_ = v_a_2114_;
v___y_2150_ = v_a_2115_;
v___y_2151_ = v_a_2116_;
v___y_2152_ = v_a_2117_;
v___y_2153_ = v_a_2118_;
v___y_2154_ = v_a_2119_;
goto v___jp_2145_;
}
else
{
lean_object* v_a_2203_; lean_object* v___x_2205_; uint8_t v_isShared_2206_; uint8_t v_isSharedCheck_2210_; 
lean_del_object(v___x_2125_);
lean_dec(v_a_2123_);
v_a_2203_ = lean_ctor_get(v___x_2202_, 0);
v_isSharedCheck_2210_ = !lean_is_exclusive(v___x_2202_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2205_ = v___x_2202_;
v_isShared_2206_ = v_isSharedCheck_2210_;
goto v_resetjp_2204_;
}
else
{
lean_inc(v_a_2203_);
lean_dec(v___x_2202_);
v___x_2205_ = lean_box(0);
v_isShared_2206_ = v_isSharedCheck_2210_;
goto v_resetjp_2204_;
}
v_resetjp_2204_:
{
lean_object* v___x_2208_; 
if (v_isShared_2206_ == 0)
{
v___x_2208_ = v___x_2205_;
goto v_reusejp_2207_;
}
else
{
lean_object* v_reuseFailAlloc_2209_; 
v_reuseFailAlloc_2209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2209_, 0, v_a_2203_);
v___x_2208_ = v_reuseFailAlloc_2209_;
goto v_reusejp_2207_;
}
v_reusejp_2207_:
{
return v___x_2208_;
}
}
}
}
}
v___jp_2145_:
{
lean_object* v___x_2155_; 
v___x_2155_ = l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v_a_2123_, v___y_2148_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
if (lean_ptr_tag(v___x_2155_) == 0)
{
lean_object* v_toCold_2156_; lean_object* v_options_2157_; uint8_t v_hasTrace_2158_; 
v_toCold_2156_ = lean_ctor_get(v___y_2153_, 0);
v_options_2157_ = lean_ctor_get(v_toCold_2156_, 2);
v_hasTrace_2158_ = lean_ctor_get_uint8(v_options_2157_, sizeof(void*)*1);
if (v_hasTrace_2158_ == 0)
{
lean_object* v_a_2159_; 
v_a_2159_ = lean_ctor_get(v___x_2155_, 0);
lean_inc(v_a_2159_);
lean_dec_ref_known(v___x_2155_, 1);
v___y_2128_ = v_a_2159_;
v___y_2129_ = v___y_2147_;
goto v___jp_2127_;
}
else
{
lean_object* v_a_2160_; lean_object* v_inheritedTraceOptions_2161_; lean_object* v___x_2162_; uint8_t v___x_2163_; 
v_a_2160_ = lean_ctor_get(v___x_2155_, 0);
lean_inc(v_a_2160_);
lean_dec_ref_known(v___x_2155_, 1);
v_inheritedTraceOptions_2161_ = lean_ctor_get(v_toCold_2156_, 11);
v___x_2162_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__4, &l_Lean_Elab_Tactic_Omega_lookup___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4);
v___x_2163_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2161_, v_options_2157_, v___x_2162_);
if (v___x_2163_ == 0)
{
v___y_2128_ = v_a_2160_;
v___y_2129_ = v___y_2147_;
goto v___jp_2127_;
}
else
{
uint8_t v___x_2164_; 
v___x_2164_ = l_List_isEmpty___redArg(v_a_2160_);
if (v___x_2164_ == 0)
{
lean_object* v___x_2165_; lean_object* v___x_2166_; 
v___x_2165_ = lean_box(0);
lean_inc(v_a_2160_);
v___x_2166_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v_a_2160_, v___x_2165_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
if (lean_ptr_tag(v___x_2166_) == 0)
{
lean_object* v_a_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
v_a_2167_ = lean_ctor_get(v___x_2166_, 0);
lean_inc(v_a_2167_);
lean_dec_ref_known(v___x_2166_, 1);
v___x_2168_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__6, &l_Lean_Elab_Tactic_Omega_lookup___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__6);
v___x_2169_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__3(v_a_2167_, v___x_2165_);
v___x_2170_ = l_Lean_MessageData_ofList(v___x_2169_);
v___x_2171_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2168_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
v___x_2172_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v___x_2144_, v___x_2171_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_);
if (lean_ptr_tag(v___x_2172_) == 0)
{
lean_dec_ref_known(v___x_2172_, 1);
v___y_2128_ = v_a_2160_;
v___y_2129_ = v___y_2147_;
goto v___jp_2127_;
}
else
{
lean_object* v_a_2173_; lean_object* v___x_2175_; uint8_t v_isShared_2176_; uint8_t v_isSharedCheck_2180_; 
lean_dec(v_a_2160_);
lean_del_object(v___x_2125_);
lean_dec(v_a_2123_);
v_a_2173_ = lean_ctor_get(v___x_2172_, 0);
v_isSharedCheck_2180_ = !lean_is_exclusive(v___x_2172_);
if (v_isSharedCheck_2180_ == 0)
{
v___x_2175_ = v___x_2172_;
v_isShared_2176_ = v_isSharedCheck_2180_;
goto v_resetjp_2174_;
}
else
{
lean_inc(v_a_2173_);
lean_dec(v___x_2172_);
v___x_2175_ = lean_box(0);
v_isShared_2176_ = v_isSharedCheck_2180_;
goto v_resetjp_2174_;
}
v_resetjp_2174_:
{
lean_object* v___x_2178_; 
if (v_isShared_2176_ == 0)
{
v___x_2178_ = v___x_2175_;
goto v_reusejp_2177_;
}
else
{
lean_object* v_reuseFailAlloc_2179_; 
v_reuseFailAlloc_2179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2179_, 0, v_a_2173_);
v___x_2178_ = v_reuseFailAlloc_2179_;
goto v_reusejp_2177_;
}
v_reusejp_2177_:
{
return v___x_2178_;
}
}
}
}
else
{
lean_object* v_a_2181_; lean_object* v___x_2183_; uint8_t v_isShared_2184_; uint8_t v_isSharedCheck_2188_; 
lean_dec(v_a_2160_);
lean_del_object(v___x_2125_);
lean_dec(v_a_2123_);
v_a_2181_ = lean_ctor_get(v___x_2166_, 0);
v_isSharedCheck_2188_ = !lean_is_exclusive(v___x_2166_);
if (v_isSharedCheck_2188_ == 0)
{
v___x_2183_ = v___x_2166_;
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
else
{
lean_inc(v_a_2181_);
lean_dec(v___x_2166_);
v___x_2183_ = lean_box(0);
v_isShared_2184_ = v_isSharedCheck_2188_;
goto v_resetjp_2182_;
}
v_resetjp_2182_:
{
lean_object* v___x_2186_; 
if (v_isShared_2184_ == 0)
{
v___x_2186_ = v___x_2183_;
goto v_reusejp_2185_;
}
else
{
lean_object* v_reuseFailAlloc_2187_; 
v_reuseFailAlloc_2187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2187_, 0, v_a_2181_);
v___x_2186_ = v_reuseFailAlloc_2187_;
goto v_reusejp_2185_;
}
v_reusejp_2185_:
{
return v___x_2186_;
}
}
}
}
else
{
v___y_2128_ = v_a_2160_;
v___y_2129_ = v___y_2147_;
goto v___jp_2127_;
}
}
}
}
else
{
lean_object* v_a_2189_; lean_object* v___x_2191_; uint8_t v_isShared_2192_; uint8_t v_isSharedCheck_2196_; 
lean_del_object(v___x_2125_);
lean_dec(v_a_2123_);
v_a_2189_ = lean_ctor_get(v___x_2155_, 0);
v_isSharedCheck_2196_ = !lean_is_exclusive(v___x_2155_);
if (v_isSharedCheck_2196_ == 0)
{
v___x_2191_ = v___x_2155_;
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
else
{
lean_inc(v_a_2189_);
lean_dec(v___x_2155_);
v___x_2191_ = lean_box(0);
v_isShared_2192_ = v_isSharedCheck_2196_;
goto v_resetjp_2190_;
}
v_resetjp_2190_:
{
lean_object* v___x_2194_; 
if (v_isShared_2192_ == 0)
{
v___x_2194_ = v___x_2191_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2195_; 
v_reuseFailAlloc_2195_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2195_, 0, v_a_2189_);
v___x_2194_ = v_reuseFailAlloc_2195_;
goto v_reusejp_2193_;
}
v_reusejp_2193_:
{
return v___x_2194_;
}
}
}
}
}
v___jp_2127_:
{
lean_object* v___x_2130_; lean_object* v_size_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2137_; 
v___x_2130_ = lean_st_ref_take(v___y_2129_);
v_size_2131_ = lean_ctor_get(v___x_2130_, 0);
lean_inc_n(v_size_2131_, 2);
v___x_2132_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(v___x_2130_, v_a_2123_, v_size_2131_);
v___x_2133_ = lean_st_ref_put(v___y_2129_, v___x_2132_);
v___x_2134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2134_, 0, v___y_2128_);
v___x_2135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2135_, 0, v_size_2131_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v___x_2135_);
v___x_2137_ = v___x_2125_;
goto v_reusejp_2136_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v___x_2135_);
v___x_2137_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2136_;
}
v_reusejp_2136_:
{
return v___x_2137_;
}
}
}
}
else
{
lean_object* v_a_2222_; lean_object* v___x_2224_; uint8_t v_isShared_2225_; uint8_t v_isSharedCheck_2229_; 
lean_dec(v___x_2121_);
v_a_2222_ = lean_ctor_get(v___x_2122_, 0);
v_isSharedCheck_2229_ = !lean_is_exclusive(v___x_2122_);
if (v_isSharedCheck_2229_ == 0)
{
v___x_2224_ = v___x_2122_;
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
else
{
lean_inc(v_a_2222_);
lean_dec(v___x_2122_);
v___x_2224_ = lean_box(0);
v_isShared_2225_ = v_isSharedCheck_2229_;
goto v_resetjp_2223_;
}
v_resetjp_2223_:
{
lean_object* v___x_2227_; 
if (v_isShared_2225_ == 0)
{
v___x_2227_ = v___x_2224_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v_a_2222_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup___boxed(lean_object* v_e_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_){
_start:
{
uint8_t v_a_boxed_2241_; lean_object* v_res_2242_; 
v_a_boxed_2241_ = lean_unbox(v_a_2234_);
v_res_2242_ = l_Lean_Elab_Tactic_Omega_lookup(v_e_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_boxed_2241_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
lean_dec(v_a_2239_);
lean_dec_ref(v_a_2238_);
lean_dec(v_a_2237_);
lean_dec_ref(v_a_2236_);
lean_dec(v_a_2235_);
lean_dec_ref(v_a_2233_);
lean_dec(v_a_2232_);
lean_dec(v_a_2231_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(lean_object* v_00_u03b2_2243_, lean_object* v_m_2244_, lean_object* v_a_2245_){
_start:
{
lean_object* v___x_2246_; 
v___x_2246_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v_m_2244_, v_a_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___boxed(lean_object* v_00_u03b2_2247_, lean_object* v_m_2248_, lean_object* v_a_2249_){
_start:
{
lean_object* v_res_2250_; 
v_res_2250_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(v_00_u03b2_2247_, v_m_2248_, v_a_2249_);
lean_dec_ref(v_a_2249_);
lean_dec_ref(v_m_2248_);
return v_res_2250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1(lean_object* v_00_u03b2_2251_, lean_object* v_m_2252_, lean_object* v_a_2253_, lean_object* v_b_2254_){
_start:
{
lean_object* v___x_2255_; 
v___x_2255_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(v_m_2252_, v_a_2253_, v_b_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(lean_object* v_x_2256_, lean_object* v_x_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, uint8_t v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_){
_start:
{
lean_object* v___x_2268_; 
v___x_2268_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v_x_2256_, v_x_2257_, v___y_2263_, v___y_2264_, v___y_2265_, v___y_2266_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___boxed(lean_object* v_x_2269_, lean_object* v_x_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
uint8_t v___y_31421__boxed_2281_; lean_object* v_res_2282_; 
v___y_31421__boxed_2281_ = lean_unbox(v___y_2274_);
v_res_2282_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(v_x_2269_, v_x_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_31421__boxed_2281_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2273_);
lean_dec(v___y_2272_);
lean_dec(v___y_2271_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(lean_object* v_cls_2283_, lean_object* v_msg_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, uint8_t v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v___x_2295_; 
v___x_2295_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v_cls_2283_, v_msg_2284_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___boxed(lean_object* v_cls_2296_, lean_object* v_msg_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_){
_start:
{
uint8_t v___y_31457__boxed_2308_; lean_object* v_res_2309_; 
v___y_31457__boxed_2308_ = lean_unbox(v___y_2301_);
v_res_2309_ = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(v_cls_2296_, v_msg_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_31457__boxed_2308_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2306_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2300_);
lean_dec(v___y_2299_);
lean_dec(v___y_2298_);
return v_res_2309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(lean_object* v_00_u03b2_2310_, lean_object* v_a_2311_, lean_object* v_x_2312_){
_start:
{
lean_object* v___x_2313_; 
v___x_2313_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_2311_, v_x_2312_);
return v___x_2313_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2314_, lean_object* v_a_2315_, lean_object* v_x_2316_){
_start:
{
lean_object* v_res_2317_; 
v_res_2317_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(v_00_u03b2_2314_, v_a_2315_, v_x_2316_);
lean_dec(v_x_2316_);
lean_dec_ref(v_a_2315_);
return v_res_2317_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(lean_object* v_00_u03b2_2318_, lean_object* v_a_2319_, lean_object* v_x_2320_){
_start:
{
uint8_t v___x_2321_; 
v___x_2321_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_2319_, v_x_2320_);
return v___x_2321_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2322_, lean_object* v_a_2323_, lean_object* v_x_2324_){
_start:
{
uint8_t v_res_2325_; lean_object* v_r_2326_; 
v_res_2325_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(v_00_u03b2_2322_, v_a_2323_, v_x_2324_);
lean_dec(v_x_2324_);
lean_dec_ref(v_a_2323_);
v_r_2326_ = lean_box(v_res_2325_);
return v_r_2326_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3(lean_object* v_00_u03b2_2327_, lean_object* v_data_2328_){
_start:
{
lean_object* v___x_2329_; 
v___x_2329_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(v_data_2328_);
return v___x_2329_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4(lean_object* v_00_u03b2_2330_, lean_object* v_a_2331_, lean_object* v_b_2332_, lean_object* v_x_2333_){
_start:
{
lean_object* v___x_2334_; 
v___x_2334_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_2331_, v_b_2332_, v_x_2333_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2335_, lean_object* v_i_2336_, lean_object* v_source_2337_, lean_object* v_target_2338_){
_start:
{
lean_object* v___x_2339_; 
v___x_2339_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(v_i_2336_, v_source_2337_, v_target_2338_);
return v___x_2339_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9(lean_object* v_00_u03b2_2340_, lean_object* v_x_2341_, lean_object* v_x_2342_){
_start:
{
lean_object* v___x_2343_; 
v___x_2343_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(v_x_2341_, v_x_2342_);
return v___x_2343_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Canonicalizer(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Omega_OmegaM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Canonicalizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Omega_OmegaM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Canonicalizer(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Omega_OmegaM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Canonicalizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Omega_OmegaM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Omega_OmegaM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Omega_OmegaM(builtin);
}
#ifdef __cplusplus
}
#endif
