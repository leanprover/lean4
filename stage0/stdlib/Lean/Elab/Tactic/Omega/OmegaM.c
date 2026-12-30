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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Canonicalizer_canon(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_cfg___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_cfg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atoms___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atoms(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsList___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsList(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsCoeffs(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_commitWhen___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_commitWhen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_analyzeAtom(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_lookup(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(lean_object* v___x_1_, lean_object* v___x_2_, lean_object* v_m_3_, lean_object* v_cfg_4_, uint8_t v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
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
lean_object* v_a_16_; lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v_tag_19_; 
v_a_16_ = lean_ctor_get(v___x_15_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_15_, 1);
v___x_17_ = lean_st_ref_get(v___x_13_);
lean_dec(v___x_13_);
lean_dec(v___x_17_);
v___x_18_ = lean_st_ref_get(v___x_12_);
lean_dec(v___x_12_);
lean_dec(v___x_18_);
v_tag_19_ = 0;
struct lean_results_1 _res = {v_a_16_, v_tag_19_};
return _res;
}
else
{
lean_dec(v___x_13_);
lean_dec(v___x_12_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_15_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_15_);
lean_dec_ref(v___x_15_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed(lean_object* v___x_20_, lean_object* v___x_21_, lean_object* v_m_22_, lean_object* v_cfg_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
uint8_t v___y_4080__boxed_31_; lean_object* v_res_32_; 
v___y_4080__boxed_31_ = lean_unbox(v___y_24_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0(v___x_20_, v___x_21_, v_m_22_, v_cfg_23_, v___y_4080__boxed_31_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
return v_res_32_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_33_ = lean_box(0);
v___x_34_ = lean_unsigned_to_nat(16u);
v___x_35_ = lean_mk_array(v___x_34_, v___x_33_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_36_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__0);
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
lean_ctor_set(v___x_38_, 1, v___x_36_);
return v___x_38_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1);
v___x_40_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_40_, 0, v___x_39_);
lean_ctor_set(v___x_40_, 1, v___x_39_);
return v___x_40_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(lean_object* v_m_41_, lean_object* v_cfg_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v___x_48_; lean_object* v___f_49_; uint8_t v___x_50_; lean_object* v___x_51_; 
v___x_48_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__1);
v___f_49_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_49_, 0, v___x_48_);
lean_closure_set(v___f_49_, 1, v___x_48_);
lean_closure_set(v___f_49_, 2, v_m_41_);
lean_closure_set(v___f_49_, 3, v_cfg_42_);
v___x_50_ = 3;
v___x_51_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___closed__2);
return l_Lean_Meta_Canonicalizer_CanonM_run_x27___redArg(v___f_49_, v___x_50_, v___x_51_, v_a_43_, v_a_44_, v_a_45_, v_a_46_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg___boxed(lean_object* v_m_54_, lean_object* v_cfg_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(v_m_54_, v_cfg_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
return v_res_61_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_OmegaM_run(lean_object* v_00_u03b1_62_, lean_object* v_m_63_, lean_object* v_cfg_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
return l_Lean_Elab_Tactic_Omega_OmegaM_run___redArg(v_m_63_, v_cfg_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_OmegaM_run___boxed(lean_object* v_00_u03b1_72_, lean_object* v_m_73_, lean_object* v_cfg_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_OmegaM_run(v_00_u03b1_72_, v_m_73_, v_cfg_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v_a_78_);
lean_dec_ref(v_a_77_);
lean_dec(v_a_76_);
lean_dec_ref(v_a_75_);
return v_res_80_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_cfg___redArg(lean_object* v_a_81_){
_start:
{
uint8_t v_tag_83_; 
v_tag_83_ = 0;
lean_inc_ref(v_a_81_);
struct lean_results_1 _res = {v_a_81_, v_tag_83_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___redArg___boxed(lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_cfg___redArg(v_a_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec_ref(v_a_84_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_cfg(lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, uint8_t v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
uint8_t v_tag_97_; 
v_tag_97_ = 0;
lean_inc_ref(v_a_89_);
struct lean_results_1 _res = {v_a_89_, v_tag_97_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_cfg___boxed(lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
uint8_t v_a_boxed_108_; lean_object* v_res_109_; 
v_a_boxed_108_ = lean_unbox(v_a_101_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_cfg(v_a_98_, v_a_99_, v_a_100_, v_a_boxed_108_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec(v_a_98_);
return v_res_109_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(lean_object* v_x1_110_, lean_object* v_x2_111_){
_start:
{
lean_object* v_snd_112_; lean_object* v_snd_113_; uint8_t v___x_114_; 
v_snd_112_ = lean_ctor_get(v_x1_110_, 1);
v_snd_113_ = lean_ctor_get(v_x2_111_, 1);
v___x_114_ = lean_nat_dec_lt(v_snd_112_, v_snd_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0___boxed(lean_object* v_x1_115_, lean_object* v_x2_116_){
_start:
{
uint8_t v_res_117_; lean_object* v_r_118_; 
v_res_117_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v_x1_115_, v_x2_116_);
lean_dec_ref(v_x2_116_);
lean_dec_ref(v_x1_115_);
v_r_118_ = lean_box(v_res_117_);
return v_r_118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(lean_object* v_as_119_, size_t v_lo_120_, size_t v_hi_121_, size_t v_i_122_, size_t v_k_123_){
_start:
{
uint8_t v___x_124_; 
v___x_124_ = lean_usize_dec_lt(v_k_123_, v_hi_121_);
if (v___x_124_ == 0)
{
uint8_t v___x_125_; 
v___x_125_ = lean_usize_dec_eq(v_lo_120_, v_hi_121_);
if (v___x_125_ == 0)
{
lean_object* v_as_126_; uint8_t v___x_127_; 
v_as_126_ = lean_array_uswap(v_as_119_, v_i_122_, v_hi_121_);
v___x_127_ = lean_usize_dec_le(v_hi_121_, v_i_122_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; size_t v___x_129_; size_t v___x_130_; 
v___x_128_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_126_, v_lo_120_, v_i_122_, v_lo_120_, v_lo_120_);
v___x_129_ = ((size_t)1ULL);
v___x_130_ = lean_usize_add(v_i_122_, v___x_129_);
v_as_119_ = v___x_128_;
v_lo_120_ = v___x_130_;
v_i_122_ = v___x_130_;
v_k_123_ = v___x_130_;
goto _start;
}
else
{
return v_as_126_;
}
}
else
{
return v_as_119_;
}
}
else
{
lean_object* v___y_133_; uint8_t v___x_145_; 
v___x_145_ = lean_usize_dec_eq(v_k_123_, v_lo_120_);
if (v___x_145_ == 0)
{
v___y_133_ = v_as_119_;
goto v___jp_132_;
}
else
{
size_t v___x_146_; size_t v___x_147_; size_t v___x_148_; size_t v_mid_149_; lean_object* v___y_151_; lean_object* v___y_157_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_146_ = lean_usize_sub(v_hi_121_, v_lo_120_);
v___x_147_ = ((size_t)1ULL);
v___x_148_ = lean_usize_shift_right(v___x_146_, v___x_147_);
v_mid_149_ = lean_usize_add(v_lo_120_, v___x_148_);
v___x_162_ = lean_array_uget_borrowed(v_as_119_, v_mid_149_);
v___x_163_ = lean_array_uget_borrowed(v_as_119_, v_lo_120_);
v___x_164_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
v___y_157_ = v_as_119_;
goto v___jp_156_;
}
else
{
lean_object* v___x_165_; 
v___x_165_ = lean_array_uswap(v_as_119_, v_lo_120_, v_mid_149_);
v___y_157_ = v___x_165_;
goto v___jp_156_;
}
v___jp_150_:
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v___x_154_; 
v___x_152_ = lean_array_uget_borrowed(v___y_151_, v_mid_149_);
v___x_153_ = lean_array_uget_borrowed(v___y_151_, v_hi_121_);
v___x_154_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_152_, v___x_153_);
if (v___x_154_ == 0)
{
v___y_133_ = v___y_151_;
goto v___jp_132_;
}
else
{
lean_object* v___x_155_; 
v___x_155_ = lean_array_uswap(v___y_151_, v_mid_149_, v_hi_121_);
v___y_133_ = v___x_155_;
goto v___jp_132_;
}
}
v___jp_156_:
{
lean_object* v___x_158_; lean_object* v___x_159_; uint8_t v___x_160_; 
v___x_158_ = lean_array_uget_borrowed(v___y_157_, v_hi_121_);
v___x_159_ = lean_array_uget_borrowed(v___y_157_, v_lo_120_);
v___x_160_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_158_, v___x_159_);
if (v___x_160_ == 0)
{
v___y_151_ = v___y_157_;
goto v___jp_150_;
}
else
{
lean_object* v___x_161_; 
v___x_161_ = lean_array_uswap(v___y_157_, v_lo_120_, v_hi_121_);
v___y_151_ = v___x_161_;
goto v___jp_150_;
}
}
}
v___jp_132_:
{
lean_object* v___x_134_; lean_object* v___x_135_; uint8_t v___x_136_; 
v___x_134_ = lean_array_uget_borrowed(v___y_133_, v_k_123_);
v___x_135_ = lean_array_uget_borrowed(v___y_133_, v_hi_121_);
v___x_136_ = l_Lean_Elab_Tactic_Omega_atoms___redArg___lam__0(v___x_134_, v___x_135_);
if (v___x_136_ == 0)
{
size_t v___x_137_; size_t v___x_138_; 
v___x_137_ = ((size_t)1ULL);
v___x_138_ = lean_usize_add(v_k_123_, v___x_137_);
v_as_119_ = v___y_133_;
v_k_123_ = v___x_138_;
goto _start;
}
else
{
lean_object* v___x_140_; size_t v___x_141_; size_t v___x_142_; size_t v___x_143_; 
v___x_140_ = lean_array_uswap(v___y_133_, v_i_122_, v_k_123_);
v___x_141_ = ((size_t)1ULL);
v___x_142_ = lean_usize_add(v_i_122_, v___x_141_);
v___x_143_ = lean_usize_add(v_k_123_, v___x_141_);
v_as_119_ = v___x_140_;
v_i_122_ = v___x_142_;
v_k_123_ = v___x_143_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg___boxed(lean_object* v_as_166_, lean_object* v_lo_167_, lean_object* v_hi_168_, lean_object* v_i_169_, lean_object* v_k_170_){
_start:
{
size_t v_lo_boxed_171_; size_t v_hi_boxed_172_; size_t v_i_boxed_173_; size_t v_k_boxed_174_; lean_object* v_res_175_; 
v_lo_boxed_171_ = lean_unbox_usize(v_lo_167_);
lean_dec(v_lo_167_);
v_hi_boxed_172_ = lean_unbox_usize(v_hi_168_);
lean_dec(v_hi_168_);
v_i_boxed_173_ = lean_unbox_usize(v_i_169_);
lean_dec(v_i_169_);
v_k_boxed_174_ = lean_unbox_usize(v_k_170_);
lean_dec(v_k_170_);
v_res_175_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_166_, v_lo_boxed_171_, v_hi_boxed_172_, v_i_boxed_173_, v_k_boxed_174_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(lean_object* v_x_176_, lean_object* v_x_177_){
_start:
{
if (!lean_is_scalar(v_x_177_))
{
lean_object* v_key_178_; lean_object* v_value_179_; lean_object* v_tail_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v_key_178_ = lean_ctor_get(v_x_177_, 0);
v_value_179_ = lean_ctor_get(v_x_177_, 1);
v_tail_180_ = lean_ctor_get(v_x_177_, 2);
lean_inc(v_value_179_);
lean_inc(v_key_178_);
v___x_181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_181_, 0, v_key_178_);
lean_ctor_set(v___x_181_, 1, v_value_179_);
v___x_182_ = lean_array_push(v_x_176_, v___x_181_);
v_x_176_ = v___x_182_;
v_x_177_ = v_tail_180_;
goto _start;
}
else
{
return v_x_176_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2___boxed(lean_object* v_x_184_, lean_object* v_x_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(v_x_184_, v_x_185_);
lean_dec(v_x_185_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(lean_object* v_as_187_, size_t v_i_188_, size_t v_stop_189_, lean_object* v_b_190_){
_start:
{
uint8_t v___x_191_; 
v___x_191_ = lean_usize_dec_eq(v_i_188_, v_stop_189_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; lean_object* v___x_193_; size_t v___x_194_; size_t v___x_195_; 
v___x_192_ = lean_array_uget_borrowed(v_as_187_, v_i_188_);
v___x_193_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_Elab_Tactic_Omega_atoms_spec__2(v_b_190_, v___x_192_);
v___x_194_ = ((size_t)1ULL);
v___x_195_ = lean_usize_add(v_i_188_, v___x_194_);
v_i_188_ = v___x_195_;
v_b_190_ = v___x_193_;
goto _start;
}
else
{
return v_b_190_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3___boxed(lean_object* v_as_197_, lean_object* v_i_198_, lean_object* v_stop_199_, lean_object* v_b_200_){
_start:
{
size_t v_i_boxed_201_; size_t v_stop_boxed_202_; lean_object* v_res_203_; 
v_i_boxed_201_ = lean_unbox_usize(v_i_198_);
lean_dec(v_i_198_);
v_stop_boxed_202_ = lean_unbox_usize(v_stop_199_);
lean_dec(v_stop_199_);
v_res_203_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(v_as_197_, v_i_boxed_201_, v_stop_boxed_202_, v_b_200_);
lean_dec_ref(v_as_197_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(size_t v_sz_204_, size_t v_i_205_, lean_object* v_bs_206_){
_start:
{
uint8_t v___x_207_; 
v___x_207_ = lean_usize_dec_lt(v_i_205_, v_sz_204_);
if (v___x_207_ == 0)
{
return v_bs_206_;
}
else
{
lean_object* v_v_208_; lean_object* v_fst_209_; lean_object* v___x_210_; lean_object* v_bs_x27_211_; size_t v___x_212_; size_t v___x_213_; lean_object* v___x_214_; 
v_v_208_ = lean_array_uget_borrowed(v_bs_206_, v_i_205_);
v_fst_209_ = lean_ctor_get(v_v_208_, 0);
lean_inc(v_fst_209_);
v___x_210_ = lean_unsigned_to_nat(0u);
v_bs_x27_211_ = lean_array_uset(v_bs_206_, v_i_205_, v___x_210_);
v___x_212_ = ((size_t)1ULL);
v___x_213_ = lean_usize_add(v_i_205_, v___x_212_);
v___x_214_ = lean_array_uset(v_bs_x27_211_, v_i_205_, v_fst_209_);
v_i_205_ = v___x_213_;
v_bs_206_ = v___x_214_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0___boxed(lean_object* v_sz_216_, lean_object* v_i_217_, lean_object* v_bs_218_){
_start:
{
size_t v_sz_boxed_219_; size_t v_i_boxed_220_; lean_object* v_res_221_; 
v_sz_boxed_219_ = lean_unbox_usize(v_sz_216_);
lean_dec(v_sz_216_);
v_i_boxed_220_ = lean_unbox_usize(v_i_217_);
lean_dec(v_i_217_);
v_res_221_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(v_sz_boxed_219_, v_i_boxed_220_, v_bs_218_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atoms___redArg(lean_object* v_a_223_){
_start:
{
lean_object* v___f_225_; lean_object* v___x_226_; lean_object* v___y_228_; lean_object* v___y_234_; lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_252_; lean_object* v_size_259_; lean_object* v_buckets_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___f_225_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atoms___redArg___closed__0));
v___x_226_ = lean_st_ref_get(v_a_223_);
v_size_259_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_size_259_);
v_buckets_260_ = lean_ctor_get(v___x_226_, 1);
lean_inc_ref(v_buckets_260_);
lean_dec(v___x_226_);
v___x_261_ = lean_mk_empty_array_with_capacity(v_size_259_);
lean_dec(v_size_259_);
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = lean_array_get_size(v_buckets_260_);
v___x_264_ = lean_nat_dec_lt(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
lean_dec_ref(v_buckets_260_);
v___y_252_ = v___x_261_;
goto v___jp_251_;
}
else
{
size_t v___x_265_; size_t v___x_266_; lean_object* v___x_267_; 
v___x_265_ = ((size_t)0ULL);
v___x_266_ = lean_usize_of_nat(v___x_263_);
v___x_267_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_Omega_atoms_spec__3(v_buckets_260_, v___x_265_, v___x_266_, v___x_261_);
lean_dec_ref(v_buckets_260_);
v___y_252_ = v___x_267_;
goto v___jp_251_;
}
v___jp_227_:
{
size_t v_sz_229_; size_t v___x_230_; lean_object* v___x_231_; uint8_t v_tag_232_; 
v_sz_229_ = lean_array_size(v___y_228_);
v___x_230_ = ((size_t)0ULL);
v___x_231_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Tactic_Omega_atoms_spec__0(v_sz_229_, v___x_230_, v___y_228_);
v_tag_232_ = 0;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
v___jp_233_:
{
size_t v___x_238_; lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_238_ = lean_usize_of_nat(v___y_235_);
v___x_239_ = lean_usize_to_nat(v___x_238_);
v___x_240_ = lean_nat_dec_eq(v___x_239_, v___y_235_);
lean_dec(v___x_239_);
if (v___x_240_ == 0)
{
lean_object* v___x_241_; 
v___x_241_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_225_, v___y_235_, v___y_236_, v___y_234_, v___y_237_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_237_);
lean_dec(v___y_235_);
v___y_228_ = v___x_241_;
goto v___jp_227_;
}
else
{
size_t v_lo_242_; size_t v_hi_243_; lean_object* v___x_244_; 
lean_dec(v___y_235_);
v_lo_242_ = lean_usize_of_nat(v___y_234_);
lean_dec(v___y_234_);
v_hi_243_ = lean_usize_of_nat(v___y_237_);
lean_dec(v___y_237_);
v___x_244_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v___y_236_, v_lo_242_, v_hi_243_, v_lo_242_, v_lo_242_);
v___y_228_ = v___x_244_;
goto v___jp_227_;
}
}
v___jp_245_:
{
uint8_t v___x_250_; 
v___x_250_ = lean_nat_dec_le(v___y_249_, v___y_247_);
if (v___x_250_ == 0)
{
lean_dec(v___y_247_);
lean_inc(v___y_249_);
v___y_234_ = v___y_249_;
v___y_235_ = v___y_246_;
v___y_236_ = v___y_248_;
v___y_237_ = v___y_249_;
goto v___jp_233_;
}
else
{
v___y_234_ = v___y_249_;
v___y_235_ = v___y_246_;
v___y_236_ = v___y_248_;
v___y_237_ = v___y_247_;
goto v___jp_233_;
}
}
v___jp_251_:
{
lean_object* v___x_253_; lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_253_ = lean_array_get_size(v___y_252_);
v___x_254_ = lean_unsigned_to_nat(0u);
v___x_255_ = lean_nat_dec_eq(v___x_253_, v___x_254_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_256_ = lean_unsigned_to_nat(1u);
v___x_257_ = lean_nat_sub(v___x_253_, v___x_256_);
v___x_258_ = lean_nat_dec_le(v___x_254_, v___x_257_);
if (v___x_258_ == 0)
{
lean_inc(v___x_257_);
v___y_246_ = v___x_253_;
v___y_247_ = v___x_257_;
v___y_248_ = v___y_252_;
v___y_249_ = v___x_257_;
goto v___jp_245_;
}
else
{
v___y_246_ = v___x_253_;
v___y_247_ = v___x_257_;
v___y_248_ = v___y_252_;
v___y_249_ = v___x_254_;
goto v___jp_245_;
}
}
else
{
v___y_228_ = v___y_252_;
goto v___jp_227_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___redArg___boxed(lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atoms(lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, uint8_t v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
return l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_272_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atoms___boxed(lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
uint8_t v_a_boxed_293_; lean_object* v_res_294_; 
v_a_boxed_293_ = lean_unbox(v_a_286_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atoms(v_a_283_, v_a_284_, v_a_285_, v_a_boxed_293_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
v_res_294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_294_, 0, _res.v0);
}
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_285_);
lean_dec(v_a_284_);
lean_dec(v_a_283_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(lean_object* v_n_295_, lean_object* v_as_296_, size_t v_lo_297_, size_t v_hi_298_, size_t v_i_299_, size_t v_k_300_, lean_object* v_hli_301_, lean_object* v_hik_302_, lean_object* v_hkh_303_, lean_object* v_hhn_304_){
_start:
{
lean_object* v___x_305_; 
v___x_305_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___redArg(v_as_296_, v_lo_297_, v_hi_298_, v_i_299_, v_k_300_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1___boxed(lean_object* v_n_306_, lean_object* v_as_307_, lean_object* v_lo_308_, lean_object* v_hi_309_, lean_object* v_i_310_, lean_object* v_k_311_, lean_object* v_hli_312_, lean_object* v_hik_313_, lean_object* v_hkh_314_, lean_object* v_hhn_315_){
_start:
{
size_t v_lo_boxed_316_; size_t v_hi_boxed_317_; size_t v_i_boxed_318_; size_t v_k_boxed_319_; lean_object* v_res_320_; 
v_lo_boxed_316_ = lean_unbox_usize(v_lo_308_);
lean_dec(v_lo_308_);
v_hi_boxed_317_ = lean_unbox_usize(v_hi_309_);
lean_dec(v_hi_309_);
v_i_boxed_318_ = lean_unbox_usize(v_i_310_);
lean_dec(v_i_310_);
v_k_boxed_319_ = lean_unbox_usize(v_k_311_);
lean_dec(v_k_311_);
v_res_320_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lean_Elab_Tactic_Omega_atoms_spec__1(v_n_306_, v_as_307_, v_lo_boxed_316_, v_hi_boxed_317_, v_i_boxed_318_, v_k_boxed_319_, v_hli_312_, v_hik_313_, v_hkh_314_, v_hhn_315_);
lean_dec(v_n_306_);
return v_res_320_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_324_ = lean_box(0);
v___x_325_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1));
v___x_326_ = l_Lean_Expr_const___override(v___x_325_, v___x_324_);
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsList___redArg(lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
lean_object* v___y_333_; uint8_t v___y_334_; lean_object* v___x_335_; lean_object* v___x_336_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atoms___redArg(v_a_327_);
v___y_333_ = _res.v0;
v___y_334_ = _res.v1;
}
v___x_335_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_336_ = lean_array_to_list(v___y_333_);
return l_Lean_Meta_mkListLit(v___x_335_, v___x_336_, v_a_328_, v_a_329_, v_a_330_, v_a_331_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___redArg___boxed(lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
v_res_345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_345_, 0, _res.v0);
}
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsList(lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, uint8_t v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_){
_start:
{
return l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_347_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsList___boxed(lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
uint8_t v_a_boxed_368_; lean_object* v_res_369_; 
v_a_boxed_368_ = lean_unbox(v_a_361_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsList(v_a_358_, v_a_359_, v_a_360_, v_a_boxed_368_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec(v_a_358_);
return v_res_369_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_box(0);
v___x_380_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__4));
v___x_381_ = l_Lean_Expr_const___override(v___x_380_, v___x_379_);
return v___x_381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_){
_start:
{
lean_object* v___y_388_; uint8_t v___y_389_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsList___redArg(v_a_382_, v_a_383_, v_a_384_, v_a_385_, v_a_386_);
v___y_388_ = _res.v0;
v___y_389_ = _res.v1;
}
if (v___y_389_ == 0)
{
lean_object* v___x_390_; lean_object* v___x_391_; uint8_t v_tag_392_; 
v___x_390_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5, &l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5_once, _init_l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___closed__5);
v___x_391_ = l_Lean_Expr_app___override(v___x_390_, v___y_388_);
v_tag_392_ = 0;
struct lean_results_1 _res = {v___x_391_, v_tag_392_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_388_, v___y_389_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg___boxed(lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_res_399_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_393_, v_a_394_, v_a_395_, v_a_396_, v_a_397_);
v_res_399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_399_, 0, _res.v0);
}
lean_dec(v_a_397_);
lean_dec_ref(v_a_396_);
lean_dec(v_a_395_);
lean_dec_ref(v_a_394_);
lean_dec(v_a_393_);
return v_res_399_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_atomsCoeffs(lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, uint8_t v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
return l_Lean_Elab_Tactic_Omega_atomsCoeffs___redArg(v_a_401_, v_a_405_, v_a_406_, v_a_407_, v_a_408_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_atomsCoeffs___boxed(lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_){
_start:
{
uint8_t v_a_boxed_422_; lean_object* v_res_423_; 
v_a_boxed_422_ = lean_unbox(v_a_415_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_atomsCoeffs(v_a_412_, v_a_413_, v_a_414_, v_a_boxed_422_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
lean_dec(v_a_416_);
lean_dec_ref(v_a_414_);
lean_dec(v_a_413_);
lean_dec(v_a_412_);
return v_res_423_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_commitWhen___redArg(lean_object* v_t_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, uint8_t v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_){
_start:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_435_ = lean_st_ref_get(v_a_426_);
v___x_436_ = lean_st_ref_get(v_a_425_);
v___x_437_ = lean_box(v_a_428_);
lean_inc(v_a_433_);
lean_inc_ref(v_a_432_);
lean_inc(v_a_431_);
lean_inc_ref(v_a_430_);
lean_inc(v_a_429_);
lean_inc_ref(v_a_427_);
lean_inc(v_a_426_);
lean_inc(v_a_425_);
v___x_438_ = lean_apply_10(v_t_424_, v_a_425_, v_a_426_, v_a_427_, v___x_437_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, lean_box(0));
if (lean_ptr_tag(v___x_438_) == 0)
{
lean_object* v_a_439_; lean_object* v_snd_440_; uint8_t v___x_441_; 
v_a_439_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_439_);
lean_dec_ref_known(v___x_438_, 1);
v_snd_440_ = lean_ctor_get(v_a_439_, 1);
v___x_441_ = lean_unbox(v_snd_440_);
if (v___x_441_ == 0)
{
lean_object* v_fst_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v_tag_447_; 
v_fst_442_ = lean_ctor_get(v_a_439_, 0);
lean_inc(v_fst_442_);
lean_dec(v_a_439_);
v___x_443_ = lean_st_ref_take(v_a_426_);
lean_dec(v___x_443_);
v___x_444_ = lean_st_ref_put(v_a_426_, v___x_435_);
v___x_445_ = lean_st_ref_take(v_a_425_);
lean_dec(v___x_445_);
v___x_446_ = lean_st_ref_put(v_a_425_, v___x_436_);
v_tag_447_ = 0;
struct lean_results_1 _res = {v_fst_442_, v_tag_447_};
return _res;
}
else
{
lean_object* v_fst_448_; uint8_t v_tag_449_; 
lean_dec(v___x_436_);
lean_dec(v___x_435_);
v_fst_448_ = lean_ctor_get(v_a_439_, 0);
lean_inc(v_fst_448_);
lean_dec(v_a_439_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v_fst_448_, v_tag_449_};
return _res;
}
}
else
{
lean_object* v_a_450_; uint8_t v_tag_451_; 
lean_dec(v___x_436_);
lean_dec(v___x_435_);
v_a_450_ = lean_ctor_get(v___x_438_, 0);
lean_inc(v_a_450_);
lean_dec_ref_known(v___x_438_, 1);
v_tag_451_ = 1;
struct lean_results_1 _res = {v_a_450_, v_tag_451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___redArg___boxed(lean_object* v_t_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
uint8_t v_a_boxed_463_; lean_object* v_res_464_; 
v_a_boxed_463_ = lean_unbox(v_a_456_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v_t_452_, v_a_453_, v_a_454_, v_a_455_, v_a_boxed_463_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_455_);
lean_dec(v_a_454_);
lean_dec(v_a_453_);
return v_res_464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_commitWhen(lean_object* v_00_u03b1_465_, lean_object* v_t_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, uint8_t v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
return l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v_t_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_commitWhen___boxed(lean_object* v_00_u03b1_479_, lean_object* v_t_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
uint8_t v_a_boxed_491_; lean_object* v_res_492_; 
v_a_boxed_491_ = lean_unbox(v_a_484_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_commitWhen(v_00_u03b1_479_, v_t_480_, v_a_481_, v_a_482_, v_a_483_, v_a_boxed_491_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec(v_a_489_);
lean_dec_ref(v_a_488_);
lean_dec(v_a_487_);
lean_dec_ref(v_a_486_);
lean_dec(v_a_485_);
lean_dec_ref(v_a_483_);
lean_dec(v_a_482_);
lean_dec(v_a_481_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(lean_object* v_t_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, uint8_t v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = lean_box(v___y_497_);
lean_inc(v___y_502_);
lean_inc_ref(v___y_501_);
lean_inc(v___y_500_);
lean_inc_ref(v___y_499_);
lean_inc(v___y_498_);
lean_inc_ref(v___y_496_);
lean_inc(v___y_495_);
lean_inc(v___y_494_);
v___x_505_ = lean_apply_10(v_t_493_, v___y_494_, v___y_495_, v___y_496_, v___x_504_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, lean_box(0));
if (lean_ptr_tag(v___x_505_) == 0)
{
lean_object* v_a_506_; uint8_t v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; uint8_t v_tag_510_; 
v_a_506_ = lean_ctor_get(v___x_505_, 0);
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_505_, 1);
v___x_507_ = 0;
v___x_508_ = lean_box(v___x_507_);
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v_a_506_);
lean_ctor_set(v___x_509_, 1, v___x_508_);
v_tag_510_ = 0;
struct lean_results_1 _res = {v___x_509_, v_tag_510_};
return _res;
}
else
{
lean_object* v_a_511_; uint8_t v_tag_512_; 
v_a_511_ = lean_ctor_get(v___x_505_, 0);
lean_inc(v_a_511_);
lean_dec_ref_known(v___x_505_, 1);
v_tag_512_ = 1;
struct lean_results_1 _res = {v_a_511_, v_tag_512_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed(lean_object* v_t_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
uint8_t v___y_464__boxed_524_; lean_object* v_res_525_; 
v___y_464__boxed_524_ = lean_unbox(v___y_517_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0(v_t_513_, v___y_514_, v___y_515_, v___y_516_, v___y_464__boxed_524_, v___y_518_, v___y_519_, v___y_520_, v___y_521_, v___y_522_);
v_res_525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_525_, 0, _res.v0);
}
lean_dec(v___y_522_);
lean_dec_ref(v___y_521_);
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v___y_518_);
lean_dec_ref(v___y_516_);
lean_dec(v___y_515_);
lean_dec(v___y_514_);
return v_res_525_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(lean_object* v_t_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, uint8_t v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_){
_start:
{
lean_object* v___f_537_; 
v___f_537_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___lam__0___boxed), 11, 1);
lean_closure_set(v___f_537_, 0, v_t_526_);
return l_Lean_Elab_Tactic_Omega_commitWhen___redArg(v___f_537_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_, v_a_534_, v_a_535_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg___boxed(lean_object* v_t_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_){
_start:
{
uint8_t v_a_boxed_551_; lean_object* v_res_552_; 
v_a_boxed_551_ = lean_unbox(v_a_544_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(v_t_540_, v_a_541_, v_a_542_, v_a_543_, v_a_boxed_551_, v_a_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_);
v_res_552_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_552_, 0, _res.v0);
}
lean_dec(v_a_549_);
lean_dec_ref(v_a_548_);
lean_dec(v_a_547_);
lean_dec_ref(v_a_546_);
lean_dec(v_a_545_);
lean_dec_ref(v_a_543_);
lean_dec(v_a_542_);
lean_dec(v_a_541_);
return v_res_552_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_withoutModifyingState(lean_object* v_00_u03b1_553_, lean_object* v_t_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, uint8_t v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_, lean_object* v_a_562_, lean_object* v_a_563_){
_start:
{
return l_Lean_Elab_Tactic_Omega_withoutModifyingState___redArg(v_t_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_, v_a_561_, v_a_562_, v_a_563_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_withoutModifyingState___boxed(lean_object* v_00_u03b1_567_, lean_object* v_t_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_){
_start:
{
uint8_t v_a_boxed_579_; lean_object* v_res_580_; 
v_a_boxed_579_ = lean_unbox(v_a_572_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_withoutModifyingState(v_00_u03b1_567_, v_t_568_, v_a_569_, v_a_570_, v_a_571_, v_a_boxed_579_, v_a_573_, v_a_574_, v_a_575_, v_a_576_, v_a_577_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v_a_577_);
lean_dec_ref(v_a_576_);
lean_dec(v_a_575_);
lean_dec_ref(v_a_574_);
lean_dec(v_a_573_);
lean_dec_ref(v_a_571_);
lean_dec(v_a_570_);
lean_dec(v_a_569_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f(lean_object* v_n_583_){
_start:
{
lean_object* v___x_584_; lean_object* v_fst_585_; 
v___x_584_ = l_Lean_Expr_getAppFnArgs(v_n_583_);
v_fst_585_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_fst_585_);
if (lean_obj_tag(v_fst_585_) == 1)
{
lean_object* v_pre_586_; 
v_pre_586_ = lean_ctor_get(v_fst_585_, 0);
lean_inc(v_pre_586_);
if (lean_obj_tag(v_pre_586_) == 1)
{
lean_object* v_pre_587_; 
v_pre_587_ = lean_ctor_get(v_pre_586_, 0);
if (lean_obj_tag(v_pre_587_) == 0)
{
lean_object* v_snd_588_; lean_object* v_str_589_; lean_object* v_str_590_; lean_object* v___x_591_; uint8_t v___x_592_; 
v_snd_588_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_snd_588_);
lean_dec_ref(v___x_584_);
v_str_589_ = lean_ctor_get(v_fst_585_, 1);
lean_inc_ref(v_str_589_);
lean_dec_ref_known(v_fst_585_, 2);
v_str_590_ = lean_ctor_get(v_pre_586_, 1);
lean_inc_ref(v_str_590_);
lean_dec_ref_known(v_pre_586_, 2);
v___x_591_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_592_ = lean_string_dec_eq(v_str_590_, v___x_591_);
lean_dec_ref(v_str_590_);
if (v___x_592_ == 0)
{
lean_object* v___x_593_; 
lean_dec_ref(v_str_589_);
lean_dec(v_snd_588_);
v___x_593_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_593_;
}
else
{
lean_object* v___x_594_; uint8_t v___x_595_; 
v___x_594_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_595_ = lean_string_dec_eq(v_str_589_, v___x_594_);
lean_dec_ref(v_str_589_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; 
lean_dec(v_snd_588_);
v___x_596_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_596_;
}
else
{
lean_object* v___x_597_; lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_597_ = lean_array_get_size(v_snd_588_);
v___x_598_ = lean_unsigned_to_nat(3u);
v___x_599_ = lean_nat_dec_eq(v___x_597_, v___x_598_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
lean_dec(v_snd_588_);
v___x_600_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_600_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_601_ = lean_unsigned_to_nat(2u);
v___x_602_ = lean_array_fget(v_snd_588_, v___x_601_);
lean_dec(v_snd_588_);
v___x_603_ = l_Lean_Expr_nat_x3f(v___x_602_);
lean_dec(v___x_602_);
return v___x_603_;
}
}
}
}
else
{
lean_object* v___x_604_; 
lean_dec_ref_known(v_pre_586_, 2);
lean_dec_ref_known(v_fst_585_, 2);
lean_dec_ref(v___x_584_);
v___x_604_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_604_;
}
}
else
{
lean_object* v___x_605_; 
lean_dec_ref_known(v_fst_585_, 2);
lean_dec(v_pre_586_);
lean_dec_ref(v___x_584_);
v___x_605_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_605_;
}
}
else
{
lean_object* v___x_606_; 
lean_dec(v_fst_585_);
lean_dec_ref(v___x_584_);
v___x_606_ = l_Lean_Expr_nat_x3f(v_n_583_);
return v___x_606_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_natCast_x3f___boxed(lean_object* v_n_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v_n_607_);
lean_dec_ref(v_n_607_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_Tactic_Omega_intCast_x3f_spec__0(lean_object* v_a_609_){
_start:
{
lean_object* v___x_610_; 
v___x_610_ = lean_nat_to_int(v_a_609_);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f(lean_object* v_n_611_){
_start:
{
lean_object* v___x_612_; lean_object* v_fst_613_; 
v___x_612_ = l_Lean_Expr_getAppFnArgs(v_n_611_);
v_fst_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_fst_613_);
if (lean_obj_tag(v_fst_613_) == 1)
{
lean_object* v_pre_614_; 
v_pre_614_ = lean_ctor_get(v_fst_613_, 0);
lean_inc(v_pre_614_);
if (lean_obj_tag(v_pre_614_) == 1)
{
lean_object* v_pre_615_; 
v_pre_615_ = lean_ctor_get(v_pre_614_, 0);
if (lean_obj_tag(v_pre_615_) == 0)
{
lean_object* v_snd_616_; lean_object* v_str_617_; lean_object* v_str_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v_snd_616_ = lean_ctor_get(v___x_612_, 1);
lean_inc(v_snd_616_);
lean_dec_ref(v___x_612_);
v_str_617_ = lean_ctor_get(v_fst_613_, 1);
lean_inc_ref(v_str_617_);
lean_dec_ref_known(v_fst_613_, 2);
v_str_618_ = lean_ctor_get(v_pre_614_, 1);
lean_inc_ref(v_str_618_);
lean_dec_ref_known(v_pre_614_, 2);
v___x_619_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_620_ = lean_string_dec_eq(v_str_618_, v___x_619_);
lean_dec_ref(v_str_618_);
if (v___x_620_ == 0)
{
lean_object* v___x_621_; 
lean_dec_ref(v_str_617_);
lean_dec(v_snd_616_);
v___x_621_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_621_;
}
else
{
lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_622_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_623_ = lean_string_dec_eq(v_str_617_, v___x_622_);
lean_dec_ref(v_str_617_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
lean_dec(v_snd_616_);
v___x_624_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_624_;
}
else
{
lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_625_ = lean_array_get_size(v_snd_616_);
v___x_626_ = lean_unsigned_to_nat(3u);
v___x_627_ = lean_nat_dec_eq(v___x_625_, v___x_626_);
if (v___x_627_ == 0)
{
lean_object* v___x_628_; 
lean_dec(v_snd_616_);
v___x_628_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_628_;
}
else
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_629_ = lean_unsigned_to_nat(2u);
v___x_630_ = lean_array_fget(v_snd_616_, v___x_629_);
lean_dec(v_snd_616_);
v___x_631_ = l_Lean_Expr_nat_x3f(v___x_630_);
lean_dec(v___x_630_);
if (!lean_is_scalar(v___x_631_))
{
lean_object* v_val_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_641_; 
v_val_633_ = lean_ctor_get(v___x_631_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_641_ == 0)
{
v___x_635_ = v___x_631_;
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_val_633_);
lean_dec(v___x_631_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_641_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_637_; lean_object* v___x_639_; 
v___x_637_ = lean_nat_to_int(v_val_633_);
if (v_isShared_636_ == 0)
{
lean_ctor_set(v___x_635_, 0, v___x_637_);
v___x_639_ = v___x_635_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_637_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
else
{
lean_object* v___x_632_; 
v___x_632_ = lean_box(0);
return v___x_632_;
}
}
}
}
}
else
{
lean_object* v___x_642_; 
lean_dec_ref_known(v_pre_614_, 2);
lean_dec_ref_known(v_fst_613_, 2);
lean_dec_ref(v___x_612_);
v___x_642_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_642_;
}
}
else
{
lean_object* v___x_643_; 
lean_dec(v_pre_614_);
lean_dec_ref_known(v_fst_613_, 2);
lean_dec_ref(v___x_612_);
v___x_643_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_643_;
}
}
else
{
lean_object* v___x_644_; 
lean_dec(v_fst_613_);
lean_dec_ref(v___x_612_);
v___x_644_ = l_Lean_Expr_int_x3f(v_n_611_);
return v___x_644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_intCast_x3f___boxed(lean_object* v_n_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_Elab_Tactic_Omega_intCast_x3f(v_n_645_);
lean_dec_ref(v_n_645_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundNat_x3f(lean_object* v_e_662_){
_start:
{
lean_object* v___x_663_; lean_object* v_fst_664_; 
v___x_663_ = l_Lean_Expr_getAppFnArgs(v_e_662_);
v_fst_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc(v_fst_664_);
if (lean_obj_tag(v_fst_664_) == 1)
{
lean_object* v_pre_665_; 
v_pre_665_ = lean_ctor_get(v_fst_664_, 0);
lean_inc(v_pre_665_);
if (lean_obj_tag(v_pre_665_) == 1)
{
lean_object* v_pre_666_; 
v_pre_666_ = lean_ctor_get(v_pre_665_, 0);
if (lean_obj_tag(v_pre_666_) == 0)
{
lean_object* v_snd_667_; lean_object* v_str_668_; lean_object* v_str_669_; lean_object* v___x_670_; uint8_t v___x_671_; 
v_snd_667_ = lean_ctor_get(v___x_663_, 1);
lean_inc(v_snd_667_);
lean_dec_ref(v___x_663_);
v_str_668_ = lean_ctor_get(v_fst_664_, 1);
lean_inc_ref(v_str_668_);
lean_dec_ref_known(v_fst_664_, 2);
v_str_669_ = lean_ctor_get(v_pre_665_, 1);
lean_inc_ref(v_str_669_);
lean_dec_ref_known(v_pre_665_, 2);
v___x_670_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_671_ = lean_string_dec_eq(v_str_669_, v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; uint8_t v___x_673_; 
v___x_672_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0));
v___x_673_ = lean_string_dec_eq(v_str_669_, v___x_672_);
if (v___x_673_ == 0)
{
lean_object* v___x_674_; uint8_t v___x_675_; 
v___x_674_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1));
v___x_675_ = lean_string_dec_eq(v_str_669_, v___x_674_);
if (v___x_675_ == 0)
{
lean_object* v___x_676_; uint8_t v___x_677_; 
v___x_676_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_677_ = lean_string_dec_eq(v_str_669_, v___x_676_);
if (v___x_677_ == 0)
{
lean_object* v___x_678_; uint8_t v___x_679_; 
v___x_678_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_679_ = lean_string_dec_eq(v_str_669_, v___x_678_);
if (v___x_679_ == 0)
{
lean_object* v___x_680_; uint8_t v___x_681_; 
v___x_680_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_681_ = lean_string_dec_eq(v_str_669_, v___x_680_);
lean_dec_ref(v_str_669_);
if (v___x_681_ == 0)
{
lean_object* v___x_682_; 
lean_dec_ref(v_str_668_);
lean_dec(v_snd_667_);
v___x_682_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_682_;
}
else
{
lean_object* v___x_683_; uint8_t v___x_684_; 
v___x_683_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_684_ = lean_string_dec_eq(v_str_668_, v___x_683_);
lean_dec_ref(v_str_668_);
if (v___x_684_ == 0)
{
lean_object* v___x_685_; 
lean_dec(v_snd_667_);
v___x_685_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_685_;
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; 
v___x_686_ = lean_array_get_size(v_snd_667_);
v___x_687_ = lean_unsigned_to_nat(6u);
v___x_688_ = lean_nat_dec_eq(v___x_686_, v___x_687_);
if (v___x_688_ == 0)
{
lean_object* v___x_689_; 
lean_dec(v_snd_667_);
v___x_689_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_689_;
}
else
{
lean_object* v___f_690_; lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
lean_dec_ref(v_e_662_);
v___f_690_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__6));
v___x_691_ = lean_unsigned_to_nat(4u);
v___x_692_ = lean_array_fget(v_snd_667_, v___x_691_);
v___x_693_ = lean_unsigned_to_nat(5u);
v___x_694_ = lean_array_fget(v_snd_667_, v___x_693_);
lean_dec(v_snd_667_);
v___x_695_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_690_, v___x_692_, v___x_694_);
return v___x_695_;
}
}
}
}
else
{
lean_object* v___x_696_; uint8_t v___x_697_; 
lean_dec_ref(v_str_669_);
v___x_696_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_697_ = lean_string_dec_eq(v_str_668_, v___x_696_);
lean_dec_ref(v_str_668_);
if (v___x_697_ == 0)
{
lean_object* v___x_698_; 
lean_dec(v_snd_667_);
v___x_698_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_698_;
}
else
{
lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_699_ = lean_array_get_size(v_snd_667_);
v___x_700_ = lean_unsigned_to_nat(6u);
v___x_701_ = lean_nat_dec_eq(v___x_699_, v___x_700_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
lean_dec(v_snd_667_);
v___x_702_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_702_;
}
else
{
lean_object* v___f_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
lean_dec_ref(v_e_662_);
v___f_703_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__8));
v___x_704_ = lean_unsigned_to_nat(4u);
v___x_705_ = lean_array_fget(v_snd_667_, v___x_704_);
v___x_706_ = lean_unsigned_to_nat(5u);
v___x_707_ = lean_array_fget(v_snd_667_, v___x_706_);
lean_dec(v_snd_667_);
v___x_708_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_703_, v___x_705_, v___x_707_);
return v___x_708_;
}
}
}
}
else
{
lean_object* v___x_709_; uint8_t v___x_710_; 
lean_dec_ref(v_str_669_);
v___x_709_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_710_ = lean_string_dec_eq(v_str_668_, v___x_709_);
lean_dec_ref(v_str_668_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; 
lean_dec(v_snd_667_);
v___x_711_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_711_;
}
else
{
lean_object* v___x_712_; lean_object* v___x_713_; uint8_t v___x_714_; 
v___x_712_ = lean_array_get_size(v_snd_667_);
v___x_713_ = lean_unsigned_to_nat(6u);
v___x_714_ = lean_nat_dec_eq(v___x_712_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_715_; 
lean_dec(v_snd_667_);
v___x_715_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_715_;
}
else
{
lean_object* v___f_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
lean_dec_ref(v_e_662_);
v___f_716_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__10));
v___x_717_ = lean_unsigned_to_nat(4u);
v___x_718_ = lean_array_fget(v_snd_667_, v___x_717_);
v___x_719_ = lean_unsigned_to_nat(5u);
v___x_720_ = lean_array_fget(v_snd_667_, v___x_719_);
lean_dec(v_snd_667_);
v___x_721_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_716_, v___x_718_, v___x_720_);
return v___x_721_;
}
}
}
}
else
{
lean_object* v___x_722_; uint8_t v___x_723_; 
lean_dec_ref(v_str_669_);
v___x_722_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11));
v___x_723_ = lean_string_dec_eq(v_str_668_, v___x_722_);
lean_dec_ref(v_str_668_);
if (v___x_723_ == 0)
{
lean_object* v___x_724_; 
lean_dec(v_snd_667_);
v___x_724_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_724_;
}
else
{
lean_object* v___x_725_; lean_object* v___x_726_; uint8_t v___x_727_; 
v___x_725_ = lean_array_get_size(v_snd_667_);
v___x_726_ = lean_unsigned_to_nat(6u);
v___x_727_ = lean_nat_dec_eq(v___x_725_, v___x_726_);
if (v___x_727_ == 0)
{
lean_object* v___x_728_; 
lean_dec(v_snd_667_);
v___x_728_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_728_;
}
else
{
lean_object* v___f_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
lean_dec_ref(v_e_662_);
v___f_729_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__12));
v___x_730_ = lean_unsigned_to_nat(4u);
v___x_731_ = lean_array_fget(v_snd_667_, v___x_730_);
v___x_732_ = lean_unsigned_to_nat(5u);
v___x_733_ = lean_array_fget(v_snd_667_, v___x_732_);
lean_dec(v_snd_667_);
v___x_734_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_729_, v___x_731_, v___x_733_);
return v___x_734_;
}
}
}
}
else
{
lean_object* v___x_735_; uint8_t v___x_736_; 
lean_dec_ref(v_str_669_);
v___x_735_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13));
v___x_736_ = lean_string_dec_eq(v_str_668_, v___x_735_);
lean_dec_ref(v_str_668_);
if (v___x_736_ == 0)
{
lean_object* v___x_737_; 
lean_dec(v_snd_667_);
v___x_737_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_737_;
}
else
{
lean_object* v___x_738_; lean_object* v___x_739_; uint8_t v___x_740_; 
v___x_738_ = lean_array_get_size(v_snd_667_);
v___x_739_ = lean_unsigned_to_nat(6u);
v___x_740_ = lean_nat_dec_eq(v___x_738_, v___x_739_);
if (v___x_740_ == 0)
{
lean_object* v___x_741_; 
lean_dec(v_snd_667_);
v___x_741_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_741_;
}
else
{
lean_object* v___f_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
lean_dec_ref(v_e_662_);
v___f_742_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__14));
v___x_743_ = lean_unsigned_to_nat(4u);
v___x_744_ = lean_array_fget(v_snd_667_, v___x_743_);
v___x_745_ = lean_unsigned_to_nat(5u);
v___x_746_ = lean_array_fget(v_snd_667_, v___x_745_);
lean_dec(v_snd_667_);
v___x_747_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(v___f_742_, v___x_744_, v___x_746_);
return v___x_747_;
}
}
}
}
else
{
lean_object* v___x_748_; uint8_t v___x_749_; 
lean_dec_ref(v_str_669_);
v___x_748_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_749_ = lean_string_dec_eq(v_str_668_, v___x_748_);
lean_dec_ref(v_str_668_);
if (v___x_749_ == 0)
{
lean_object* v___x_750_; 
lean_dec(v_snd_667_);
v___x_750_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_750_;
}
else
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_751_ = lean_array_get_size(v_snd_667_);
v___x_752_ = lean_unsigned_to_nat(3u);
v___x_753_ = lean_nat_dec_eq(v___x_751_, v___x_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_754_; 
lean_dec(v_snd_667_);
v___x_754_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_754_;
}
else
{
lean_object* v___x_755_; lean_object* v___x_756_; 
lean_dec_ref(v_e_662_);
v___x_755_ = lean_unsigned_to_nat(2u);
v___x_756_ = lean_array_fget(v_snd_667_, v___x_755_);
lean_dec(v_snd_667_);
v_e_662_ = v___x_756_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_758_; 
lean_dec_ref_known(v_pre_665_, 2);
lean_dec_ref_known(v_fst_664_, 2);
lean_dec_ref(v___x_663_);
v___x_758_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_758_;
}
}
else
{
lean_object* v___x_759_; 
lean_dec(v_pre_665_);
lean_dec_ref_known(v_fst_664_, 2);
lean_dec_ref(v___x_663_);
v___x_759_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_759_;
}
}
else
{
lean_object* v___x_760_; 
lean_dec(v_fst_664_);
lean_dec_ref(v___x_663_);
v___x_760_ = l_Lean_Expr_nat_x3f(v_e_662_);
lean_dec_ref(v_e_662_);
return v___x_760_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundNat_x3f_op(lean_object* v_f_761_, lean_object* v_x_762_, lean_object* v_y_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v_x_762_);
if (lean_obj_tag(v___x_764_) == 1)
{
lean_object* v_val_765_; lean_object* v___x_766_; 
v_val_765_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_val_765_);
lean_dec_ref_known(v___x_764_, 1);
v___x_766_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v_y_763_);
if (lean_obj_tag(v___x_766_) == 1)
{
lean_object* v_val_767_; lean_object* v___x_769_; uint8_t v_isShared_770_; uint8_t v_isSharedCheck_775_; 
v_val_767_ = lean_ctor_get(v___x_766_, 0);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_766_);
if (v_isSharedCheck_775_ == 0)
{
v___x_769_ = v___x_766_;
v_isShared_770_ = v_isSharedCheck_775_;
goto v_resetjp_768_;
}
else
{
lean_inc(v_val_767_);
lean_dec(v___x_766_);
v___x_769_ = lean_box(0);
v_isShared_770_ = v_isSharedCheck_775_;
goto v_resetjp_768_;
}
v_resetjp_768_:
{
lean_object* v___x_771_; lean_object* v___x_773_; 
v___x_771_ = lean_apply_2(v_f_761_, v_val_765_, v_val_767_);
if (v_isShared_770_ == 0)
{
lean_ctor_set(v___x_769_, 0, v___x_771_);
v___x_773_ = v___x_769_;
goto v_reusejp_772_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_771_);
v___x_773_ = v_reuseFailAlloc_774_;
goto v_reusejp_772_;
}
v_reusejp_772_:
{
return v___x_773_;
}
}
}
else
{
lean_object* v___x_776_; 
lean_dec(v___x_766_);
lean_dec(v_val_765_);
lean_dec_ref(v_f_761_);
v___x_776_ = lean_box(0);
return v___x_776_;
}
}
else
{
lean_object* v___x_777_; 
lean_dec(v___x_764_);
lean_dec_ref(v_y_763_);
lean_dec_ref(v_f_761_);
v___x_777_ = lean_box(0);
return v___x_777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f(lean_object* v_e_782_){
_start:
{
lean_object* v___x_783_; lean_object* v_fst_784_; 
v___x_783_ = l_Lean_Expr_getAppFnArgs(v_e_782_);
v_fst_784_ = lean_ctor_get(v___x_783_, 0);
lean_inc(v_fst_784_);
if (lean_obj_tag(v_fst_784_) == 1)
{
lean_object* v_pre_785_; 
v_pre_785_ = lean_ctor_get(v_fst_784_, 0);
lean_inc(v_pre_785_);
if (lean_obj_tag(v_pre_785_) == 1)
{
lean_object* v_pre_786_; 
v_pre_786_ = lean_ctor_get(v_pre_785_, 0);
if (lean_obj_tag(v_pre_786_) == 0)
{
lean_object* v_snd_787_; lean_object* v_str_788_; lean_object* v_str_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v_snd_787_ = lean_ctor_get(v___x_783_, 1);
lean_inc(v_snd_787_);
lean_dec_ref(v___x_783_);
v_str_788_ = lean_ctor_get(v_fst_784_, 1);
lean_inc_ref(v_str_788_);
lean_dec_ref_known(v_fst_784_, 2);
v_str_789_ = lean_ctor_get(v_pre_785_, 1);
lean_inc_ref(v_str_789_);
lean_dec_ref_known(v_pre_785_, 2);
v___x_790_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_791_ = lean_string_dec_eq(v_str_789_, v___x_790_);
if (v___x_791_ == 0)
{
lean_object* v___x_792_; uint8_t v___x_793_; 
v___x_792_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__0));
v___x_793_ = lean_string_dec_eq(v_str_789_, v___x_792_);
if (v___x_793_ == 0)
{
lean_object* v___x_794_; uint8_t v___x_795_; 
v___x_794_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__1));
v___x_795_ = lean_string_dec_eq(v_str_789_, v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; uint8_t v___x_797_; 
v___x_796_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_797_ = lean_string_dec_eq(v_str_789_, v___x_796_);
if (v___x_797_ == 0)
{
lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_798_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_799_ = lean_string_dec_eq(v_str_789_, v___x_798_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; uint8_t v___x_801_; 
v___x_800_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_801_ = lean_string_dec_eq(v_str_789_, v___x_800_);
lean_dec_ref(v_str_789_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; 
lean_dec_ref(v_str_788_);
lean_dec(v_snd_787_);
v___x_802_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_802_;
}
else
{
lean_object* v___x_803_; uint8_t v___x_804_; 
v___x_803_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_804_ = lean_string_dec_eq(v_str_788_, v___x_803_);
lean_dec_ref(v_str_788_);
if (v___x_804_ == 0)
{
lean_object* v___x_805_; 
lean_dec(v_snd_787_);
v___x_805_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_805_;
}
else
{
lean_object* v___x_806_; lean_object* v___x_807_; uint8_t v___x_808_; 
v___x_806_ = lean_array_get_size(v_snd_787_);
v___x_807_ = lean_unsigned_to_nat(6u);
v___x_808_ = lean_nat_dec_eq(v___x_806_, v___x_807_);
if (v___x_808_ == 0)
{
lean_object* v___x_809_; 
lean_dec(v_snd_787_);
v___x_809_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_809_;
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; 
v___x_810_ = lean_unsigned_to_nat(4u);
v___x_811_ = lean_array_fget_borrowed(v_snd_787_, v___x_810_);
v___x_812_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v___x_811_);
if (lean_obj_tag(v___x_812_) == 1)
{
lean_object* v_val_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v_val_813_ = lean_ctor_get(v___x_812_, 0);
lean_inc(v_val_813_);
lean_dec_ref_known(v___x_812_, 1);
v___x_814_ = lean_unsigned_to_nat(5u);
v___x_815_ = lean_array_fget(v_snd_787_, v___x_814_);
lean_dec(v_snd_787_);
v___x_816_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v___x_815_);
if (lean_obj_tag(v___x_816_) == 1)
{
lean_object* v_val_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_825_; 
v_val_817_ = lean_ctor_get(v___x_816_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_825_ == 0)
{
v___x_819_ = v___x_816_;
v_isShared_820_ = v_isSharedCheck_825_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_val_817_);
lean_dec(v___x_816_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_825_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___x_821_; lean_object* v___x_823_; 
v___x_821_ = l_Int_pow(v_val_813_, v_val_817_);
lean_dec(v_val_817_);
lean_dec(v_val_813_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_821_);
v___x_823_ = v___x_819_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v___x_821_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
else
{
lean_object* v___x_826_; 
lean_dec(v___x_816_);
lean_dec(v_val_813_);
v___x_826_ = lean_box(0);
return v___x_826_;
}
}
else
{
lean_object* v___x_827_; 
lean_dec(v___x_812_);
lean_dec(v_snd_787_);
v___x_827_ = lean_box(0);
return v___x_827_;
}
}
}
}
}
else
{
lean_object* v___x_828_; uint8_t v___x_829_; 
lean_dec_ref(v_str_789_);
v___x_828_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_829_ = lean_string_dec_eq(v_str_788_, v___x_828_);
lean_dec_ref(v_str_788_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; 
lean_dec(v_snd_787_);
v___x_830_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_830_;
}
else
{
lean_object* v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_831_ = lean_array_get_size(v_snd_787_);
v___x_832_ = lean_unsigned_to_nat(6u);
v___x_833_ = lean_nat_dec_eq(v___x_831_, v___x_832_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; 
lean_dec(v_snd_787_);
v___x_834_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_834_;
}
else
{
lean_object* v___f_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
v___f_835_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__0));
v___x_836_ = lean_unsigned_to_nat(4u);
v___x_837_ = lean_array_fget(v_snd_787_, v___x_836_);
v___x_838_ = lean_unsigned_to_nat(5u);
v___x_839_ = lean_array_fget(v_snd_787_, v___x_838_);
lean_dec(v_snd_787_);
v___x_840_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_835_, v___x_837_, v___x_839_);
lean_dec(v___x_839_);
lean_dec(v___x_837_);
return v___x_840_;
}
}
}
}
else
{
lean_object* v___x_841_; uint8_t v___x_842_; 
lean_dec_ref(v_str_789_);
v___x_841_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_842_ = lean_string_dec_eq(v_str_788_, v___x_841_);
lean_dec_ref(v_str_788_);
if (v___x_842_ == 0)
{
lean_object* v___x_843_; 
lean_dec(v_snd_787_);
v___x_843_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_843_;
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; 
v___x_844_ = lean_array_get_size(v_snd_787_);
v___x_845_ = lean_unsigned_to_nat(6u);
v___x_846_ = lean_nat_dec_eq(v___x_844_, v___x_845_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; 
lean_dec(v_snd_787_);
v___x_847_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_847_;
}
else
{
lean_object* v___f_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___f_848_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__1));
v___x_849_ = lean_unsigned_to_nat(4u);
v___x_850_ = lean_array_fget(v_snd_787_, v___x_849_);
v___x_851_ = lean_unsigned_to_nat(5u);
v___x_852_ = lean_array_fget(v_snd_787_, v___x_851_);
lean_dec(v_snd_787_);
v___x_853_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_848_, v___x_850_, v___x_852_);
lean_dec(v___x_852_);
lean_dec(v___x_850_);
return v___x_853_;
}
}
}
}
else
{
lean_object* v___x_854_; uint8_t v___x_855_; 
lean_dec_ref(v_str_789_);
v___x_854_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__11));
v___x_855_ = lean_string_dec_eq(v_str_788_, v___x_854_);
lean_dec_ref(v_str_788_);
if (v___x_855_ == 0)
{
lean_object* v___x_856_; 
lean_dec(v_snd_787_);
v___x_856_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_856_;
}
else
{
lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_857_ = lean_array_get_size(v_snd_787_);
v___x_858_ = lean_unsigned_to_nat(6u);
v___x_859_ = lean_nat_dec_eq(v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; 
lean_dec(v_snd_787_);
v___x_860_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_860_;
}
else
{
lean_object* v___f_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v___f_861_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__2));
v___x_862_ = lean_unsigned_to_nat(4u);
v___x_863_ = lean_array_fget(v_snd_787_, v___x_862_);
v___x_864_ = lean_unsigned_to_nat(5u);
v___x_865_ = lean_array_fget(v_snd_787_, v___x_864_);
lean_dec(v_snd_787_);
v___x_866_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_861_, v___x_863_, v___x_865_);
lean_dec(v___x_865_);
lean_dec(v___x_863_);
return v___x_866_;
}
}
}
}
else
{
lean_object* v___x_867_; uint8_t v___x_868_; 
lean_dec_ref(v_str_789_);
v___x_867_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__13));
v___x_868_ = lean_string_dec_eq(v_str_788_, v___x_867_);
lean_dec_ref(v_str_788_);
if (v___x_868_ == 0)
{
lean_object* v___x_869_; 
lean_dec(v_snd_787_);
v___x_869_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_869_;
}
else
{
lean_object* v___x_870_; lean_object* v___x_871_; uint8_t v___x_872_; 
v___x_870_ = lean_array_get_size(v_snd_787_);
v___x_871_ = lean_unsigned_to_nat(6u);
v___x_872_ = lean_nat_dec_eq(v___x_870_, v___x_871_);
if (v___x_872_ == 0)
{
lean_object* v___x_873_; 
lean_dec(v_snd_787_);
v___x_873_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_873_;
}
else
{
lean_object* v___f_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v___f_874_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundInt_x3f___closed__3));
v___x_875_ = lean_unsigned_to_nat(4u);
v___x_876_ = lean_array_fget(v_snd_787_, v___x_875_);
v___x_877_ = lean_unsigned_to_nat(5u);
v___x_878_ = lean_array_fget(v_snd_787_, v___x_877_);
lean_dec(v_snd_787_);
v___x_879_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v___f_874_, v___x_876_, v___x_878_);
lean_dec(v___x_878_);
lean_dec(v___x_876_);
return v___x_879_;
}
}
}
}
else
{
lean_object* v___x_880_; uint8_t v___x_881_; 
lean_dec_ref(v_str_789_);
v___x_880_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_881_ = lean_string_dec_eq(v_str_788_, v___x_880_);
lean_dec_ref(v_str_788_);
if (v___x_881_ == 0)
{
lean_object* v___x_882_; 
lean_dec(v_snd_787_);
v___x_882_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_882_;
}
else
{
lean_object* v___x_883_; lean_object* v___x_884_; uint8_t v___x_885_; 
v___x_883_ = lean_array_get_size(v_snd_787_);
v___x_884_ = lean_unsigned_to_nat(3u);
v___x_885_ = lean_nat_dec_eq(v___x_883_, v___x_884_);
if (v___x_885_ == 0)
{
lean_object* v___x_886_; 
lean_dec(v_snd_787_);
v___x_886_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_886_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = lean_unsigned_to_nat(2u);
v___x_888_ = lean_array_fget(v_snd_787_, v___x_887_);
lean_dec(v_snd_787_);
v___x_889_ = l_Lean_Elab_Tactic_Omega_groundNat_x3f(v___x_888_);
if (!lean_is_scalar(v___x_889_))
{
lean_object* v_val_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_899_; 
v_val_891_ = lean_ctor_get(v___x_889_, 0);
v_isSharedCheck_899_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_899_ == 0)
{
v___x_893_ = v___x_889_;
v_isShared_894_ = v_isSharedCheck_899_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_val_891_);
lean_dec(v___x_889_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_899_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
lean_object* v___x_895_; lean_object* v___x_897_; 
v___x_895_ = lean_nat_to_int(v_val_891_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 0, v___x_895_);
v___x_897_ = v___x_893_;
goto v_reusejp_896_;
}
else
{
lean_object* v_reuseFailAlloc_898_; 
v_reuseFailAlloc_898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_898_, 0, v___x_895_);
v___x_897_ = v_reuseFailAlloc_898_;
goto v_reusejp_896_;
}
v_reusejp_896_:
{
return v___x_897_;
}
}
}
else
{
lean_object* v___x_890_; 
v___x_890_ = lean_box(0);
return v___x_890_;
}
}
}
}
}
else
{
lean_object* v___x_900_; 
lean_dec_ref_known(v_pre_785_, 2);
lean_dec_ref_known(v_fst_784_, 2);
lean_dec_ref(v___x_783_);
v___x_900_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_900_;
}
}
else
{
lean_object* v___x_901_; 
lean_dec(v_pre_785_);
lean_dec_ref_known(v_fst_784_, 2);
lean_dec_ref(v___x_783_);
v___x_901_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_901_;
}
}
else
{
lean_object* v___x_902_; 
lean_dec(v_fst_784_);
lean_dec_ref(v___x_783_);
v___x_902_ = l_Lean_Expr_int_x3f(v_e_782_);
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(lean_object* v_f_903_, lean_object* v_x_904_, lean_object* v_y_905_){
_start:
{
lean_object* v___x_906_; 
v___x_906_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_x_904_);
if (lean_obj_tag(v___x_906_) == 1)
{
lean_object* v_val_907_; lean_object* v___x_908_; 
v_val_907_ = lean_ctor_get(v___x_906_, 0);
lean_inc(v_val_907_);
lean_dec_ref_known(v___x_906_, 1);
v___x_908_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_y_905_);
if (lean_obj_tag(v___x_908_) == 1)
{
lean_object* v_val_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_917_; 
v_val_909_ = lean_ctor_get(v___x_908_, 0);
v_isSharedCheck_917_ = !lean_is_exclusive(v___x_908_);
if (v_isSharedCheck_917_ == 0)
{
v___x_911_ = v___x_908_;
v_isShared_912_ = v_isSharedCheck_917_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_val_909_);
lean_dec(v___x_908_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_917_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___x_915_; 
v___x_913_ = lean_apply_2(v_f_903_, v_val_907_, v_val_909_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 0, v___x_913_);
v___x_915_ = v___x_911_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v___x_913_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
return v___x_915_;
}
}
}
else
{
lean_object* v___x_918_; 
lean_dec(v___x_908_);
lean_dec(v_val_907_);
lean_dec_ref(v_f_903_);
v___x_918_ = lean_box(0);
return v___x_918_;
}
}
else
{
lean_object* v___x_919_; 
lean_dec(v___x_906_);
lean_dec_ref(v_f_903_);
v___x_919_ = lean_box(0);
return v___x_919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op___boxed(lean_object* v_f_920_, lean_object* v_x_921_, lean_object* v_y_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l___private_Lean_Elab_Tactic_Omega_OmegaM_0__Lean_Elab_Tactic_Omega_groundInt_x3f_op(v_f_920_, v_x_921_, v_y_922_);
lean_dec_ref(v_y_922_);
lean_dec_ref(v_x_921_);
return v_res_923_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_groundInt_x3f___boxed(lean_object* v_e_924_){
_start:
{
lean_object* v_res_925_; 
v_res_925_ = l_Lean_Elab_Tactic_Omega_groundInt_x3f(v_e_924_);
lean_dec_ref(v_e_924_);
return v_res_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(lean_object* v_a_926_, lean_object* v_b_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v___y_933_; uint8_t v___y_934_; 
lean_inc_ref(v_a_926_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_a_926_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_933_ = _res.v0;
v___y_934_ = _res.v1;
}
if (v___y_934_ == 0)
{
lean_object* v___y_935_; uint8_t v___y_936_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_926_, v_b_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v___x_937_; uint8_t v_tag_938_; 
v___x_937_ = l_Lean_Meta_mkExpectedPropHint(v___y_933_, v___y_935_);
v_tag_938_ = 0;
struct lean_results_1 _res = {v___x_937_, v_tag_938_};
return _res;
}
else
{
lean_dec(v___y_933_);
struct lean_results_1 _res = {v___y_935_, v___y_936_};
return _res;
}
}
else
{
lean_dec_ref(v_b_927_);
lean_dec_ref(v_a_926_);
struct lean_results_1 _res = {v___y_933_, v___y_934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType___boxed(lean_object* v_a_939_, lean_object* v_b_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_mkEqReflWithExpectedType(v_a_939_, v_b_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
return v_res_946_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(lean_object* v_a_947_, lean_object* v_x_948_){
_start:
{
if (!lean_is_scalar(v_x_948_))
{
lean_object* v_head_950_; lean_object* v_tail_951_; uint8_t v___x_952_; 
v_head_950_ = lean_ctor_get(v_x_948_, 0);
v_tail_951_ = lean_ctor_get(v_x_948_, 1);
v___x_952_ = lean_expr_eqv(v_a_947_, v_head_950_);
if (v___x_952_ == 0)
{
v_x_948_ = v_tail_951_;
goto _start;
}
else
{
return v___x_952_;
}
}
else
{
uint8_t v___x_949_; 
v___x_949_ = 0;
return v___x_949_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0___boxed(lean_object* v_a_954_, lean_object* v_x_955_){
_start:
{
uint8_t v_res_956_; lean_object* v_r_957_; 
v_res_956_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v_a_954_, v_x_955_);
lean_dec(v_x_955_);
lean_dec_ref(v_a_954_);
v_r_957_ = lean_box(v_res_956_);
return v_r_957_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6(void){
_start:
{
lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v___x_966_ = lean_box(0);
v___x_967_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__5));
v___x_968_ = l_Lean_Expr_const___override(v___x_967_, v___x_966_);
return v___x_968_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9(void){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v___x_973_ = lean_box(0);
v___x_974_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__8));
v___x_975_ = l_Lean_Expr_const___override(v___x_974_, v___x_973_);
return v___x_975_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13(void){
_start:
{
lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_981_ = lean_box(0);
v___x_982_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__12));
v___x_983_ = l_Lean_Expr_const___override(v___x_982_, v___x_981_);
return v___x_983_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16(void){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_988_ = lean_box(0);
v___x_989_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__15));
v___x_990_ = l_Lean_Expr_const___override(v___x_989_, v___x_988_);
return v___x_990_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23(void){
_start:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; 
v___x_1003_ = lean_unsigned_to_nat(0u);
v___x_1004_ = l_Lean_Level_ofNat(v___x_1003_);
return v___x_1004_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27(void){
_start:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1010_ = lean_unsigned_to_nat(0u);
v___x_1011_ = l_Lean_mkNatLit(v___x_1010_);
return v___x_1011_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38(void){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = lean_unsigned_to_nat(0u);
v___x_1035_ = lean_nat_to_int(v___x_1034_);
return v___x_1035_;
}
}
static uint8_t _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39(void){
_start:
{
lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1036_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1037_ = lean_int_dec_le(v___x_1036_, v___x_1036_);
return v___x_1037_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45(void){
_start:
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1047_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1048_ = lean_int_neg(v___x_1047_);
return v___x_1048_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46(void){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__45);
v___x_1050_ = l_Int_toNat(v___x_1049_);
return v___x_1050_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47(void){
_start:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1051_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__46);
v___x_1052_ = l_Lean_instToExprInt_mkNat(v___x_1051_);
return v___x_1052_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__38);
v___x_1054_ = l_Int_toNat(v___x_1053_);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__48);
v___x_1056_ = l_Lean_instToExprInt_mkNat(v___x_1055_);
return v___x_1056_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; 
v___x_1057_ = lean_box(0);
v___x_1058_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23);
v___x_1059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1058_);
lean_ctor_set(v___x_1059_, 1, v___x_1057_);
return v___x_1059_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v___x_1060_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1061_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22));
v___x_1062_ = l_Lean_Expr_const___override(v___x_1061_, v___x_1060_);
return v___x_1062_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54(void){
_start:
{
lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v___x_1067_ = lean_box(0);
v___x_1068_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__53));
v___x_1069_ = l_Lean_Expr_const___override(v___x_1068_, v___x_1067_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57(void){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1076_ = lean_box(0);
v___x_1077_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__56));
v___x_1078_ = l_Lean_Expr_const___override(v___x_1077_, v___x_1076_);
return v___x_1078_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1079_ = lean_box(0);
v___x_1080_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33));
v___x_1081_ = l_Lean_Expr_const___override(v___x_1080_, v___x_1079_);
return v___x_1081_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59(void){
_start:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1082_ = lean_box(0);
v___x_1083_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35));
v___x_1084_ = l_Lean_Expr_const___override(v___x_1083_, v___x_1082_);
return v___x_1084_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = lean_box(0);
v___x_1086_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37));
v___x_1087_ = l_Lean_Expr_const___override(v___x_1086_, v___x_1085_);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1088_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1089_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42));
v___x_1090_ = l_Lean_Expr_const___override(v___x_1089_, v___x_1088_);
return v___x_1090_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62(void){
_start:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1091_ = lean_box(0);
v___x_1092_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44));
v___x_1093_ = l_Lean_Expr_const___override(v___x_1092_, v___x_1091_);
return v___x_1093_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1094_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47);
v___x_1095_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__62);
v___x_1096_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1097_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__61);
v___x_1098_ = l_Lean_mkApp3(v___x_1097_, v___x_1096_, v___x_1095_, v___x_1094_);
return v___x_1098_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66(void){
_start:
{
lean_object* v___x_1102_; lean_object* v___x_1103_; 
v___x_1102_ = lean_unsigned_to_nat(1u);
v___x_1103_ = l_Lean_Level_ofNat(v___x_1102_);
return v___x_1103_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67(void){
_start:
{
lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = lean_box(0);
v___x_1105_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__66);
v___x_1106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1105_);
lean_ctor_set(v___x_1106_, 1, v___x_1104_);
return v___x_1106_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__67);
v___x_1108_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__65));
v___x_1109_ = l_Lean_Expr_const___override(v___x_1108_, v___x_1107_);
return v___x_1109_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1114_ = lean_box(0);
v___x_1115_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__70));
v___x_1116_ = l_Lean_Expr_const___override(v___x_1115_, v___x_1114_);
return v___x_1116_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1121_ = lean_box(0);
v___x_1122_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__73));
v___x_1123_ = l_Lean_Expr_const___override(v___x_1122_, v___x_1121_);
return v___x_1123_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94(void){
_start:
{
lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___x_1162_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__50);
v___x_1163_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__93));
v___x_1164_ = l_Lean_Expr_const___override(v___x_1163_, v___x_1162_);
return v___x_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(lean_object* v_e_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_){
_start:
{
lean_object* v___x_1190_; lean_object* v_fst_1191_; 
v___x_1190_ = l_Lean_Expr_getAppFnArgs(v_e_1165_);
v_fst_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_fst_1191_);
if (lean_obj_tag(v_fst_1191_) == 1)
{
lean_object* v_pre_1192_; 
v_pre_1192_ = lean_ctor_get(v_fst_1191_, 0);
switch(lean_obj_tag(v_pre_1192_))
{
case 1:
{
lean_object* v_pre_1193_; 
lean_inc_ref(v_pre_1192_);
v_pre_1193_ = lean_ctor_get(v_pre_1192_, 0);
if (lean_obj_tag(v_pre_1193_) == 0)
{
lean_object* v_snd_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1645_; 
v_snd_1194_ = lean_ctor_get(v___x_1190_, 1);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v___x_1190_, 0);
lean_dec(v_unused_1646_);
v___x_1196_ = v___x_1190_;
v_isShared_1197_ = v_isSharedCheck_1645_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_snd_1194_);
lean_dec(v___x_1190_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1645_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v_str_1198_; lean_object* v_str_1199_; lean_object* v___x_1200_; uint8_t v___x_1201_; 
v_str_1198_ = lean_ctor_get(v_fst_1191_, 1);
lean_inc_ref(v_str_1198_);
lean_dec_ref_known(v_fst_1191_, 2);
v_str_1199_ = lean_ctor_get(v_pre_1192_, 1);
lean_inc_ref(v_str_1199_);
lean_dec_ref_known(v_pre_1192_, 2);
v___x_1200_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__0));
v___x_1201_ = lean_string_dec_eq(v_str_1199_, v___x_1200_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; uint8_t v___x_1203_; 
v___x_1202_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__3));
v___x_1203_ = lean_string_dec_eq(v_str_1199_, v___x_1202_);
if (v___x_1203_ == 0)
{
lean_object* v___x_1204_; uint8_t v___x_1205_; 
v___x_1204_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__0));
v___x_1205_ = lean_string_dec_eq(v_str_1199_, v___x_1204_);
if (v___x_1205_ == 0)
{
lean_object* v___x_1206_; uint8_t v___x_1207_; 
v___x_1206_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__1));
v___x_1207_ = lean_string_dec_eq(v_str_1199_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1208_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__2));
v___x_1209_ = lean_string_dec_eq(v_str_1199_, v___x_1208_);
lean_dec_ref(v_str_1199_);
if (v___x_1209_ == 0)
{
lean_dec_ref(v_str_1198_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1210_; uint8_t v___x_1211_; 
v___x_1210_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__3));
v___x_1211_ = lean_string_dec_eq(v_str_1198_, v___x_1210_);
lean_dec_ref(v_str_1198_);
if (v___x_1211_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1212_; lean_object* v___x_1213_; uint8_t v___x_1214_; 
v___x_1212_ = lean_array_get_size(v_snd_1194_);
v___x_1213_ = lean_unsigned_to_nat(4u);
v___x_1214_ = lean_nat_dec_eq(v___x_1212_, v___x_1213_);
if (v___x_1214_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1225_; 
v___x_1215_ = lean_unsigned_to_nat(2u);
v___x_1216_ = lean_array_fget(v_snd_1194_, v___x_1215_);
v___x_1217_ = lean_unsigned_to_nat(3u);
v___x_1218_ = lean_array_fget(v_snd_1194_, v___x_1217_);
lean_dec(v_snd_1194_);
v___x_1219_ = lean_box(0);
v___x_1220_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__6);
lean_inc(v___x_1218_);
lean_inc(v___x_1216_);
v___x_1221_ = l_Lean_mkAppB(v___x_1220_, v___x_1216_, v___x_1218_);
v___x_1222_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__9);
v___x_1223_ = l_Lean_mkAppB(v___x_1222_, v___x_1216_, v___x_1218_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___x_1219_);
lean_ctor_set(v___x_1196_, 0, v___x_1223_);
v___x_1225_ = v___x_1196_;
goto v_reusejp_1224_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v___x_1223_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v___x_1219_);
v___x_1225_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1224_;
}
v_reusejp_1224_:
{
lean_object* v___x_1226_; uint8_t v_tag_1227_; 
v___x_1226_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1221_);
lean_ctor_set(v___x_1226_, 1, v___x_1225_);
v_tag_1227_ = 0;
struct lean_results_1 _res = {v___x_1226_, v_tag_1227_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1229_; uint8_t v___x_1230_; 
lean_dec_ref(v_str_1199_);
v___x_1229_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__10));
v___x_1230_ = lean_string_dec_eq(v_str_1198_, v___x_1229_);
lean_dec_ref(v_str_1198_);
if (v___x_1230_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1231_; lean_object* v___x_1232_; uint8_t v___x_1233_; 
v___x_1231_ = lean_array_get_size(v_snd_1194_);
v___x_1232_ = lean_unsigned_to_nat(4u);
v___x_1233_ = lean_nat_dec_eq(v___x_1231_, v___x_1232_);
if (v___x_1233_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1244_; 
v___x_1234_ = lean_unsigned_to_nat(2u);
v___x_1235_ = lean_array_fget(v_snd_1194_, v___x_1234_);
v___x_1236_ = lean_unsigned_to_nat(3u);
v___x_1237_ = lean_array_fget(v_snd_1194_, v___x_1236_);
lean_dec(v_snd_1194_);
v___x_1238_ = lean_box(0);
v___x_1239_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__13);
lean_inc(v___x_1237_);
lean_inc(v___x_1235_);
v___x_1240_ = l_Lean_mkAppB(v___x_1239_, v___x_1235_, v___x_1237_);
v___x_1241_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__16);
v___x_1242_ = l_Lean_mkAppB(v___x_1241_, v___x_1235_, v___x_1237_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___x_1238_);
lean_ctor_set(v___x_1196_, 0, v___x_1242_);
v___x_1244_ = v___x_1196_;
goto v_reusejp_1243_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v___x_1242_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v___x_1238_);
v___x_1244_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1243_;
}
v_reusejp_1243_:
{
lean_object* v___x_1245_; uint8_t v_tag_1246_; 
v___x_1245_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1240_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
v_tag_1246_ = 0;
struct lean_results_1 _res = {v___x_1245_, v_tag_1246_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1248_; uint8_t v___x_1249_; 
lean_dec_ref(v_str_1199_);
v___x_1248_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__17));
v___x_1249_ = lean_string_dec_eq(v_str_1198_, v___x_1248_);
lean_dec_ref(v_str_1198_);
if (v___x_1249_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1250_; lean_object* v___x_1251_; uint8_t v___x_1252_; 
v___x_1250_ = lean_array_get_size(v_snd_1194_);
v___x_1251_ = lean_unsigned_to_nat(6u);
v___x_1252_ = lean_nat_dec_eq(v___x_1250_, v___x_1251_);
if (v___x_1252_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v_fst_1256_; 
v___x_1253_ = lean_unsigned_to_nat(5u);
v___x_1254_ = lean_array_fget(v_snd_1194_, v___x_1253_);
v___x_1255_ = l_Lean_Expr_getAppFnArgs(v___x_1254_);
v_fst_1256_ = lean_ctor_get(v___x_1255_, 0);
lean_inc(v_fst_1256_);
if (lean_obj_tag(v_fst_1256_) == 1)
{
lean_object* v_pre_1257_; 
v_pre_1257_ = lean_ctor_get(v_fst_1256_, 0);
lean_inc(v_pre_1257_);
if (lean_obj_tag(v_pre_1257_) == 1)
{
lean_object* v_pre_1258_; 
v_pre_1258_ = lean_ctor_get(v_pre_1257_, 0);
if (lean_obj_tag(v_pre_1258_) == 0)
{
lean_object* v_snd_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1432_; 
v_snd_1259_ = lean_ctor_get(v___x_1255_, 1);
v_isSharedCheck_1432_ = !lean_is_exclusive(v___x_1255_);
if (v_isSharedCheck_1432_ == 0)
{
lean_object* v_unused_1433_; 
v_unused_1433_ = lean_ctor_get(v___x_1255_, 0);
lean_dec(v_unused_1433_);
v___x_1261_ = v___x_1255_;
v_isShared_1262_ = v_isSharedCheck_1432_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snd_1259_);
lean_dec(v___x_1255_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1432_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v_str_1263_; lean_object* v_str_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1304_; uint8_t v___x_1305_; 
v_str_1263_ = lean_ctor_get(v_fst_1256_, 1);
lean_inc_ref(v_str_1263_);
lean_dec_ref_known(v_fst_1256_, 2);
v_str_1264_ = lean_ctor_get(v_pre_1257_, 1);
lean_inc_ref(v_str_1264_);
lean_dec_ref_known(v_pre_1257_, 2);
v___x_1265_ = lean_unsigned_to_nat(4u);
v___x_1266_ = lean_array_fget(v_snd_1194_, v___x_1265_);
lean_dec(v_snd_1194_);
v___x_1304_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__4));
v___x_1305_ = lean_string_dec_eq(v_str_1264_, v___x_1304_);
if (v___x_1305_ == 0)
{
uint8_t v___x_1306_; 
v___x_1306_ = lean_string_dec_eq(v_str_1264_, v___x_1200_);
lean_dec_ref(v_str_1264_);
if (v___x_1306_ == 0)
{
lean_dec(v___x_1266_);
lean_dec_ref(v_str_1263_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
lean_object* v___x_1307_; uint8_t v___x_1308_; 
v___x_1307_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1308_ = lean_string_dec_eq(v_str_1263_, v___x_1307_);
lean_dec_ref(v_str_1263_);
if (v___x_1308_ == 0)
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1309_ = lean_array_get_size(v_snd_1259_);
v___x_1310_ = lean_unsigned_to_nat(3u);
v___x_1311_ = lean_nat_dec_eq(v___x_1309_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = lean_unsigned_to_nat(0u);
v___x_1313_ = lean_array_fget_borrowed(v_snd_1259_, v___x_1312_);
if (lean_obj_tag(v___x_1313_) == 4)
{
lean_object* v_declName_1314_; 
v_declName_1314_ = lean_ctor_get(v___x_1313_, 0);
if (lean_obj_tag(v_declName_1314_) == 1)
{
lean_object* v_pre_1315_; 
v_pre_1315_ = lean_ctor_get(v_declName_1314_, 0);
if (lean_obj_tag(v_pre_1315_) == 0)
{
lean_object* v_us_1316_; lean_object* v_str_1317_; lean_object* v___x_1318_; uint8_t v___x_1319_; 
v_us_1316_ = lean_ctor_get(v___x_1313_, 1);
lean_inc(v_us_1316_);
v_str_1317_ = lean_ctor_get(v_declName_1314_, 1);
v___x_1318_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1319_ = lean_string_dec_eq(v_str_1317_, v___x_1318_);
if (v___x_1319_ == 0)
{
lean_dec(v_us_1316_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
if (lean_obj_tag(v_us_1316_) == 0)
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v_fst_1323_; 
v___x_1320_ = lean_unsigned_to_nat(2u);
v___x_1321_ = lean_array_fget(v_snd_1259_, v___x_1320_);
lean_dec(v_snd_1259_);
v___x_1322_ = l_Lean_Expr_getAppFnArgs(v___x_1321_);
v_fst_1323_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_fst_1323_);
if (lean_obj_tag(v_fst_1323_) == 1)
{
lean_object* v_pre_1324_; 
v_pre_1324_ = lean_ctor_get(v_fst_1323_, 0);
lean_inc(v_pre_1324_);
if (lean_obj_tag(v_pre_1324_) == 1)
{
lean_object* v_pre_1325_; 
v_pre_1325_ = lean_ctor_get(v_pre_1324_, 0);
if (lean_obj_tag(v_pre_1325_) == 0)
{
lean_object* v_snd_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1392_; 
v_snd_1326_ = lean_ctor_get(v___x_1322_, 1);
v_isSharedCheck_1392_ = !lean_is_exclusive(v___x_1322_);
if (v_isSharedCheck_1392_ == 0)
{
lean_object* v_unused_1393_; 
v_unused_1393_ = lean_ctor_get(v___x_1322_, 0);
lean_dec(v_unused_1393_);
v___x_1328_ = v___x_1322_;
v_isShared_1329_ = v_isSharedCheck_1392_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_snd_1326_);
lean_dec(v___x_1322_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1392_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v_str_1330_; lean_object* v_str_1331_; uint8_t v___x_1332_; 
v_str_1330_ = lean_ctor_get(v_fst_1323_, 1);
lean_inc_ref(v_str_1330_);
lean_dec_ref_known(v_fst_1323_, 2);
v_str_1331_ = lean_ctor_get(v_pre_1324_, 1);
lean_inc_ref(v_str_1331_);
lean_dec_ref_known(v_pre_1324_, 2);
v___x_1332_ = lean_string_dec_eq(v_str_1331_, v___x_1304_);
lean_dec_ref(v_str_1331_);
if (v___x_1332_ == 0)
{
lean_dec_ref(v_str_1330_);
lean_del_object(v___x_1328_);
lean_dec(v_snd_1326_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
else
{
lean_object* v___x_1333_; uint8_t v___x_1334_; 
v___x_1333_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_1334_ = lean_string_dec_eq(v_str_1330_, v___x_1333_);
lean_dec_ref(v_str_1330_);
if (v___x_1334_ == 0)
{
lean_del_object(v___x_1328_);
lean_dec(v_snd_1326_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
else
{
lean_object* v___x_1335_; uint8_t v___x_1336_; 
v___x_1335_ = lean_array_get_size(v_snd_1326_);
v___x_1336_ = lean_nat_dec_eq(v___x_1335_, v___x_1251_);
if (v___x_1336_ == 0)
{
lean_del_object(v___x_1328_);
lean_dec(v_snd_1326_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
else
{
lean_object* v___x_1337_; lean_object* v___x_1338_; 
v___x_1337_ = lean_array_fget(v_snd_1326_, v___x_1265_);
v___x_1338_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1337_);
if (!lean_is_scalar(v___x_1338_))
{
lean_object* v_val_1339_; uint8_t v___x_1340_; 
v_val_1339_ = lean_ctor_get(v___x_1338_, 0);
lean_inc(v_val_1339_);
lean_dec_ref_known(v___x_1338_, 1);
v___x_1340_ = lean_nat_dec_eq(v_val_1339_, v___x_1312_);
lean_dec(v_val_1339_);
if (v___x_1340_ == 0)
{
lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1345_; 
v___x_1341_ = lean_array_fget(v_snd_1326_, v___x_1253_);
lean_dec(v_snd_1326_);
v___x_1342_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__22));
v___x_1343_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__23);
if (v_isShared_1329_ == 0)
{
lean_ctor_set_tag(v___x_1328_, 1);
lean_ctor_set(v___x_1328_, 1, v_us_1316_);
lean_ctor_set(v___x_1328_, 0, v___x_1343_);
v___x_1345_ = v___x_1328_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1391_; 
v_reuseFailAlloc_1391_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1391_, 0, v___x_1343_);
lean_ctor_set(v_reuseFailAlloc_1391_, 1, v_us_1316_);
v___x_1345_ = v_reuseFailAlloc_1391_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v_b__pos_1352_; lean_object* v___y_1353_; uint8_t v___y_1354_; 
lean_inc_ref(v___x_1345_);
v___x_1346_ = l_Lean_Expr_const___override(v___x_1342_, v___x_1345_);
v___x_1347_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__24));
v___x_1348_ = l_Lean_Expr_const___override(v___x_1347_, v_us_1316_);
v___x_1349_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__26));
v___x_1350_ = l_Lean_Expr_const___override(v___x_1349_, v_us_1316_);
v___x_1351_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__27);
lean_inc(v___x_1337_);
v_b__pos_1352_ = l_Lean_mkApp4(v___x_1346_, v___x_1348_, v___x_1350_, v___x_1351_, v___x_1337_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v_b__pos_1352_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v___y_1353_ = _res.v0;
v___y_1354_ = _res.v1;
}
if (v___y_1354_ == 0)
{
lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___y_1366_; uint8_t v___x_1380_; 
v___x_1355_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__29));
v___x_1356_ = l_Lean_Expr_const___override(v___x_1355_, v_us_1316_);
v___x_1357_ = l_Lean_mkApp3(v___x_1356_, v___x_1337_, v___x_1341_, v___y_1353_);
v___x_1358_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__31));
v___x_1359_ = l_Lean_Expr_const___override(v___x_1358_, v_us_1316_);
v___x_1360_ = l_Lean_mkAppB(v___x_1359_, v___x_1321_, v___x_1357_);
v___x_1361_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__33));
v___x_1362_ = l_Lean_Expr_const___override(v___x_1361_, v_us_1316_);
v___x_1363_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__35));
v___x_1364_ = l_Lean_Expr_const___override(v___x_1363_, v_us_1316_);
v___x_1380_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; 
v___x_1381_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__42));
v___x_1382_ = l_Lean_Expr_const___override(v___x_1381_, v___x_1345_);
v___x_1383_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__1));
v___x_1384_ = l_Lean_Expr_const___override(v___x_1383_, v_us_1316_);
v___x_1385_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__44));
v___x_1386_ = l_Lean_Expr_const___override(v___x_1385_, v_us_1316_);
v___x_1387_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__47);
v___x_1388_ = l_Lean_mkApp3(v___x_1382_, v___x_1384_, v___x_1386_, v___x_1387_);
v___y_1366_ = v___x_1388_;
goto v___jp_1365_;
}
else
{
lean_object* v___x_1389_; 
lean_dec_ref(v___x_1345_);
v___x_1389_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1366_ = v___x_1389_;
goto v___jp_1365_;
}
v___jp_1365_:
{
lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1374_; 
lean_inc_ref(v___x_1360_);
lean_inc_n(v___x_1254_, 2);
v___x_1367_ = l_Lean_mkApp3(v___x_1364_, v___x_1254_, v___y_1366_, v___x_1360_);
lean_inc(v___x_1266_);
v___x_1368_ = l_Lean_mkApp3(v___x_1362_, v___x_1266_, v___x_1254_, v___x_1367_);
v___x_1369_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__37));
v___x_1370_ = l_Lean_Expr_const___override(v___x_1369_, v_us_1316_);
v___x_1371_ = l_Lean_mkApp3(v___x_1370_, v___x_1266_, v___x_1254_, v___x_1360_);
v___x_1372_ = lean_box(0);
if (v_isShared_1262_ == 0)
{
lean_ctor_set_tag(v___x_1261_, 1);
lean_ctor_set(v___x_1261_, 1, v___x_1372_);
lean_ctor_set(v___x_1261_, 0, v___x_1371_);
v___x_1374_ = v___x_1261_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1371_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v___x_1372_);
v___x_1374_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
lean_object* v___x_1376_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___x_1374_);
lean_ctor_set(v___x_1196_, 0, v___x_1368_);
v___x_1376_ = v___x_1196_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v___x_1368_);
lean_ctor_set(v_reuseFailAlloc_1378_, 1, v___x_1374_);
v___x_1376_ = v_reuseFailAlloc_1378_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
uint8_t v_tag_1377_; 
v_tag_1377_ = 0;
struct lean_results_1 _res = {v___x_1376_, v_tag_1377_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1390_; 
lean_dec_ref(v___x_1345_);
lean_dec(v___x_1341_);
lean_dec(v___x_1337_);
lean_dec(v___x_1321_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
v_tag_1390_ = 1;
struct lean_results_1 _res = {v___y_1353_, v_tag_1390_};
return _res;
}
}
}
else
{
lean_dec(v___x_1337_);
lean_del_object(v___x_1328_);
lean_dec(v_snd_1326_);
lean_dec(v___x_1321_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1187_;
}
}
else
{
lean_dec(v___x_1337_);
lean_del_object(v___x_1328_);
lean_dec(v_snd_1326_);
lean_dec(v___x_1321_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1187_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1324_, 2);
lean_dec_ref_known(v_fst_1323_, 2);
lean_dec_ref(v___x_1322_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
}
else
{
lean_dec_ref_known(v_fst_1323_, 2);
lean_dec(v_pre_1324_);
lean_dec_ref(v___x_1322_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
}
else
{
lean_dec(v_fst_1323_);
lean_dec_ref(v___x_1322_);
lean_dec(v___x_1321_);
lean_del_object(v___x_1261_);
lean_del_object(v___x_1196_);
goto v___jp_1267_;
}
}
else
{
lean_dec(v_us_1316_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
}
}
else
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
}
else
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
}
else
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
}
}
}
}
else
{
lean_object* v___x_1394_; uint8_t v___x_1395_; 
lean_dec_ref(v_str_1264_);
v___x_1394_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__5));
v___x_1395_ = lean_string_dec_eq(v_str_1263_, v___x_1394_);
lean_dec_ref(v_str_1263_);
if (v___x_1395_ == 0)
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
lean_object* v___x_1396_; uint8_t v___x_1397_; 
v___x_1396_ = lean_array_get_size(v_snd_1259_);
v___x_1397_ = lean_nat_dec_eq(v___x_1396_, v___x_1251_);
if (v___x_1397_ == 0)
{
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1181_;
}
else
{
lean_object* v___x_1398_; lean_object* v___x_1399_; 
v___x_1398_ = lean_array_fget(v_snd_1259_, v___x_1265_);
v___x_1399_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1398_);
if (!lean_is_scalar(v___x_1399_))
{
lean_object* v_val_1400_; lean_object* v___x_1401_; uint8_t v___x_1402_; 
v_val_1400_ = lean_ctor_get(v___x_1399_, 0);
lean_inc(v_val_1400_);
lean_dec_ref_known(v___x_1399_, 1);
v___x_1401_ = lean_unsigned_to_nat(0u);
v___x_1402_ = lean_nat_dec_eq(v_val_1400_, v___x_1401_);
lean_dec(v_val_1400_);
if (v___x_1402_ == 0)
{
lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___y_1409_; uint8_t v___x_1429_; 
v___x_1403_ = lean_array_fget(v_snd_1259_, v___x_1253_);
lean_dec(v_snd_1259_);
v___x_1404_ = lean_box(0);
v___x_1405_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51);
v___x_1406_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1407_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54);
v___x_1429_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1429_ == 0)
{
lean_object* v___x_1430_; 
v___x_1430_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63);
v___y_1409_ = v___x_1430_;
goto v___jp_1408_;
}
else
{
lean_object* v___x_1431_; 
v___x_1431_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1409_ = v___x_1431_;
goto v___jp_1408_;
}
v___jp_1408_:
{
lean_object* v_b__pos_1410_; lean_object* v___y_1411_; uint8_t v___y_1412_; 
lean_inc(v___x_1398_);
lean_inc_ref(v___y_1409_);
v_b__pos_1410_ = l_Lean_mkApp4(v___x_1405_, v___x_1406_, v___x_1407_, v___y_1409_, v___x_1398_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v_b__pos_1410_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v___y_1411_ = _res.v0;
v___y_1412_ = _res.v1;
}
if (v___y_1412_ == 0)
{
lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1422_; 
v___x_1413_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__57);
v___x_1414_ = l_Lean_mkApp3(v___x_1413_, v___x_1398_, v___x_1403_, v___y_1411_);
v___x_1415_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__58);
v___x_1416_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__59);
lean_inc_ref(v___x_1414_);
lean_inc_ref(v___y_1409_);
lean_inc_n(v___x_1254_, 2);
v___x_1417_ = l_Lean_mkApp3(v___x_1416_, v___x_1254_, v___y_1409_, v___x_1414_);
lean_inc(v___x_1266_);
v___x_1418_ = l_Lean_mkApp3(v___x_1415_, v___x_1266_, v___x_1254_, v___x_1417_);
v___x_1419_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__60);
v___x_1420_ = l_Lean_mkApp3(v___x_1419_, v___x_1266_, v___x_1254_, v___x_1414_);
if (v_isShared_1262_ == 0)
{
lean_ctor_set_tag(v___x_1261_, 1);
lean_ctor_set(v___x_1261_, 1, v___x_1404_);
lean_ctor_set(v___x_1261_, 0, v___x_1420_);
v___x_1422_ = v___x_1261_;
goto v_reusejp_1421_;
}
else
{
lean_object* v_reuseFailAlloc_1427_; 
v_reuseFailAlloc_1427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1427_, 0, v___x_1420_);
lean_ctor_set(v_reuseFailAlloc_1427_, 1, v___x_1404_);
v___x_1422_ = v_reuseFailAlloc_1427_;
goto v_reusejp_1421_;
}
v_reusejp_1421_:
{
lean_object* v___x_1424_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___x_1422_);
lean_ctor_set(v___x_1196_, 0, v___x_1418_);
v___x_1424_ = v___x_1196_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v___x_1418_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v___x_1422_);
v___x_1424_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
uint8_t v_tag_1425_; 
v_tag_1425_ = 0;
struct lean_results_1 _res = {v___x_1424_, v_tag_1425_};
return _res;
}
}
}
else
{
uint8_t v_tag_1428_; 
lean_dec(v___x_1403_);
lean_dec(v___x_1398_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
v_tag_1428_ = 1;
struct lean_results_1 _res = {v___y_1411_, v_tag_1428_};
return _res;
}
}
}
else
{
lean_dec(v___x_1398_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1175_;
}
}
else
{
lean_dec(v___x_1398_);
lean_dec(v___x_1266_);
lean_del_object(v___x_1261_);
lean_dec(v_snd_1259_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
goto v___jp_1175_;
}
}
}
}
v___jp_1267_:
{
lean_object* v___x_1268_; lean_object* v_fst_1269_; 
v___x_1268_ = l_Lean_Expr_getAppFnArgs(v___x_1266_);
lean_dec(v___x_1266_);
v_fst_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_fst_1269_);
if (lean_obj_tag(v_fst_1269_) == 1)
{
lean_object* v_pre_1270_; 
v_pre_1270_ = lean_ctor_get(v_fst_1269_, 0);
lean_inc(v_pre_1270_);
if (lean_obj_tag(v_pre_1270_) == 1)
{
lean_object* v_pre_1271_; 
v_pre_1271_ = lean_ctor_get(v_pre_1270_, 0);
if (lean_obj_tag(v_pre_1271_) == 0)
{
lean_object* v_snd_1272_; lean_object* v___x_1274_; uint8_t v_isShared_1275_; uint8_t v_isSharedCheck_1302_; 
v_snd_1272_ = lean_ctor_get(v___x_1268_, 1);
v_isSharedCheck_1302_ = !lean_is_exclusive(v___x_1268_);
if (v_isSharedCheck_1302_ == 0)
{
lean_object* v_unused_1303_; 
v_unused_1303_ = lean_ctor_get(v___x_1268_, 0);
lean_dec(v_unused_1303_);
v___x_1274_ = v___x_1268_;
v_isShared_1275_ = v_isSharedCheck_1302_;
goto v_resetjp_1273_;
}
else
{
lean_inc(v_snd_1272_);
lean_dec(v___x_1268_);
v___x_1274_ = lean_box(0);
v_isShared_1275_ = v_isSharedCheck_1302_;
goto v_resetjp_1273_;
}
v_resetjp_1273_:
{
lean_object* v_str_1276_; lean_object* v_str_1277_; uint8_t v___x_1278_; 
v_str_1276_ = lean_ctor_get(v_fst_1269_, 1);
lean_inc_ref(v_str_1276_);
lean_dec_ref_known(v_fst_1269_, 2);
v_str_1277_ = lean_ctor_get(v_pre_1270_, 1);
lean_inc_ref(v_str_1277_);
lean_dec_ref_known(v_pre_1270_, 2);
v___x_1278_ = lean_string_dec_eq(v_str_1277_, v___x_1200_);
lean_dec_ref(v_str_1277_);
if (v___x_1278_ == 0)
{
lean_dec_ref(v_str_1276_);
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
else
{
lean_object* v___x_1279_; uint8_t v___x_1280_; 
v___x_1279_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1280_ = lean_string_dec_eq(v_str_1276_, v___x_1279_);
lean_dec_ref(v_str_1276_);
if (v___x_1280_ == 0)
{
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
else
{
lean_object* v___x_1281_; lean_object* v___x_1282_; uint8_t v___x_1283_; 
v___x_1281_ = lean_array_get_size(v_snd_1272_);
v___x_1282_ = lean_unsigned_to_nat(3u);
v___x_1283_ = lean_nat_dec_eq(v___x_1281_, v___x_1282_);
if (v___x_1283_ == 0)
{
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; 
v___x_1284_ = lean_unsigned_to_nat(0u);
v___x_1285_ = lean_array_fget_borrowed(v_snd_1272_, v___x_1284_);
if (lean_obj_tag(v___x_1285_) == 4)
{
lean_object* v_declName_1286_; 
v_declName_1286_ = lean_ctor_get(v___x_1285_, 0);
if (lean_obj_tag(v_declName_1286_) == 1)
{
lean_object* v_pre_1287_; 
v_pre_1287_ = lean_ctor_get(v_declName_1286_, 0);
if (lean_obj_tag(v_pre_1287_) == 0)
{
lean_object* v_us_1288_; lean_object* v_str_1289_; lean_object* v___x_1290_; uint8_t v___x_1291_; 
v_us_1288_ = lean_ctor_get(v___x_1285_, 1);
lean_inc(v_us_1288_);
v_str_1289_ = lean_ctor_get(v_declName_1286_, 1);
v___x_1290_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1291_ = lean_string_dec_eq(v_str_1289_, v___x_1290_);
if (v___x_1291_ == 0)
{
lean_dec(v_us_1288_);
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
else
{
if (lean_obj_tag(v_us_1288_) == 0)
{
lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1299_; 
v___x_1292_ = lean_unsigned_to_nat(2u);
v___x_1293_ = lean_array_fget(v_snd_1272_, v___x_1292_);
lean_dec(v_snd_1272_);
v___x_1294_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__19));
v___x_1295_ = l_Lean_Expr_const___override(v___x_1294_, v_us_1288_);
v___x_1296_ = l_Lean_mkAppB(v___x_1295_, v___x_1293_, v___x_1254_);
v___x_1297_ = lean_box(0);
if (v_isShared_1275_ == 0)
{
lean_ctor_set_tag(v___x_1274_, 1);
lean_ctor_set(v___x_1274_, 1, v___x_1297_);
lean_ctor_set(v___x_1274_, 0, v___x_1296_);
v___x_1299_ = v___x_1274_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1301_; 
v_reuseFailAlloc_1301_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1301_, 0, v___x_1296_);
lean_ctor_set(v_reuseFailAlloc_1301_, 1, v___x_1297_);
v___x_1299_ = v_reuseFailAlloc_1301_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
uint8_t v_tag_1300_; 
v_tag_1300_ = 0;
struct lean_results_1 _res = {v___x_1299_, v_tag_1300_};
return _res;
}
}
else
{
lean_dec(v_us_1288_);
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
}
else
{
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
else
{
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
else
{
lean_del_object(v___x_1274_);
lean_dec(v_snd_1272_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1270_, 2);
lean_dec_ref_known(v_fst_1269_, 2);
lean_dec_ref(v___x_1268_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
else
{
lean_dec(v_pre_1270_);
lean_dec_ref_known(v_fst_1269_, 2);
lean_dec_ref(v___x_1268_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
else
{
lean_dec(v_fst_1269_);
lean_dec_ref(v___x_1268_);
lean_dec(v___x_1254_);
goto v___jp_1184_;
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1257_, 2);
lean_dec_ref_known(v_fst_1256_, 2);
lean_dec_ref(v___x_1255_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1181_;
}
}
else
{
lean_dec(v_pre_1257_);
lean_dec_ref_known(v_fst_1256_, 2);
lean_dec_ref(v___x_1255_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1181_;
}
}
else
{
lean_dec(v_fst_1256_);
lean_dec_ref(v___x_1255_);
lean_dec(v___x_1254_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1181_;
}
}
}
}
}
else
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
lean_dec_ref(v_str_1199_);
v___x_1434_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__7));
v___x_1435_ = lean_string_dec_eq(v_str_1198_, v___x_1434_);
lean_dec_ref(v_str_1198_);
if (v___x_1435_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1436_; lean_object* v___x_1437_; uint8_t v___x_1438_; 
v___x_1436_ = lean_array_get_size(v_snd_1194_);
v___x_1437_ = lean_unsigned_to_nat(6u);
v___x_1438_ = lean_nat_dec_eq(v___x_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1439_ = lean_unsigned_to_nat(5u);
v___x_1440_ = lean_array_fget(v_snd_1194_, v___x_1439_);
v___x_1441_ = l_Lean_Elab_Tactic_Omega_natCast_x3f(v___x_1440_);
if (!lean_is_scalar(v___x_1441_))
{
lean_object* v_val_1442_; lean_object* v___x_1443_; uint8_t v___x_1444_; 
v_val_1442_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_val_1442_);
lean_dec_ref_known(v___x_1441_, 1);
v___x_1443_ = lean_unsigned_to_nat(0u);
v___x_1444_ = lean_nat_dec_eq(v_val_1442_, v___x_1443_);
lean_dec(v_val_1442_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___y_1451_; uint8_t v___x_1471_; 
v___x_1445_ = lean_unsigned_to_nat(4u);
v___x_1446_ = lean_array_fget(v_snd_1194_, v___x_1445_);
lean_dec(v_snd_1194_);
v___x_1447_ = lean_box(0);
v___x_1448_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__68);
v___x_1449_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1471_ = lean_uint8_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__39);
if (v___x_1471_ == 0)
{
lean_object* v___x_1472_; 
v___x_1472_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__63);
v___y_1451_ = v___x_1472_;
goto v___jp_1450_;
}
else
{
lean_object* v___x_1473_; 
v___x_1473_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__49);
v___y_1451_ = v___x_1473_;
goto v___jp_1450_;
}
v___jp_1450_:
{
lean_object* v_ne__zero_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v_pos_1455_; lean_object* v___y_1456_; uint8_t v___y_1457_; 
lean_inc_ref_n(v___y_1451_, 2);
lean_inc_n(v___x_1440_, 2);
v_ne__zero_1452_ = l_Lean_mkApp3(v___x_1448_, v___x_1449_, v___x_1440_, v___y_1451_);
v___x_1453_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__51);
v___x_1454_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__54);
v_pos_1455_ = l_Lean_mkApp4(v___x_1453_, v___x_1449_, v___x_1454_, v___y_1451_, v___x_1440_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v_ne__zero_1452_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v_pos_1455_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1460_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__71);
lean_inc(v___x_1440_);
lean_inc(v___x_1446_);
v___x_1461_ = l_Lean_mkApp3(v___x_1460_, v___x_1446_, v___x_1440_, v___y_1456_);
v___x_1462_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__74);
v___x_1463_ = l_Lean_mkApp3(v___x_1462_, v___x_1446_, v___x_1440_, v___y_1458_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___x_1447_);
lean_ctor_set(v___x_1196_, 0, v___x_1463_);
v___x_1465_ = v___x_1196_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1468_; 
v_reuseFailAlloc_1468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1468_, 0, v___x_1463_);
lean_ctor_set(v_reuseFailAlloc_1468_, 1, v___x_1447_);
v___x_1465_ = v_reuseFailAlloc_1468_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
lean_object* v___x_1466_; uint8_t v_tag_1467_; 
v___x_1466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1461_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v_tag_1467_ = 0;
struct lean_results_1 _res = {v___x_1466_, v_tag_1467_};
return _res;
}
}
else
{
uint8_t v_tag_1469_; 
lean_dec(v___y_1456_);
lean_dec(v___x_1446_);
lean_dec(v___x_1440_);
lean_del_object(v___x_1196_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1469_};
return _res;
}
}
else
{
uint8_t v_tag_1470_; 
lean_dec_ref(v_pos_1455_);
lean_dec(v___x_1446_);
lean_dec(v___x_1440_);
lean_del_object(v___x_1196_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1470_};
return _res;
}
}
}
else
{
lean_dec(v___x_1440_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1172_;
}
}
else
{
lean_dec(v___x_1440_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1172_;
}
}
}
}
}
else
{
lean_object* v___x_1474_; uint8_t v___x_1475_; 
lean_dec_ref(v_str_1199_);
v___x_1474_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_natCast_x3f___closed__1));
v___x_1475_ = lean_string_dec_eq(v_str_1198_, v___x_1474_);
lean_dec_ref(v_str_1198_);
if (v___x_1475_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1476_; lean_object* v___x_1477_; uint8_t v___x_1478_; 
v___x_1476_ = lean_array_get_size(v_snd_1194_);
v___x_1477_ = lean_unsigned_to_nat(3u);
v___x_1478_ = lean_nat_dec_eq(v___x_1476_, v___x_1477_);
if (v___x_1478_ == 0)
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = lean_unsigned_to_nat(0u);
v___x_1480_ = lean_array_fget_borrowed(v_snd_1194_, v___x_1479_);
if (lean_obj_tag(v___x_1480_) == 4)
{
lean_object* v_declName_1481_; 
v_declName_1481_ = lean_ctor_get(v___x_1480_, 0);
if (lean_obj_tag(v_declName_1481_) == 1)
{
lean_object* v_pre_1482_; 
v_pre_1482_ = lean_ctor_get(v_declName_1481_, 0);
if (lean_obj_tag(v_pre_1482_) == 0)
{
lean_object* v_us_1483_; lean_object* v_str_1484_; lean_object* v___x_1485_; lean_object* v___y_1487_; lean_object* v___y_1488_; uint8_t v___x_1498_; 
v_us_1483_ = lean_ctor_get(v___x_1480_, 1);
lean_inc(v_us_1483_);
v_str_1484_ = lean_ctor_get(v_declName_1481_, 1);
v___x_1485_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__0));
v___x_1498_ = lean_string_dec_eq(v_str_1484_, v___x_1485_);
if (v___x_1498_ == 0)
{
lean_dec(v_us_1483_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
else
{
if (lean_obj_tag(v_us_1483_) == 0)
{
uint8_t v_splitNatSub_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v_r_1506_; lean_object* v_n_1508_; lean_object* v_x_1509_; lean_object* v_n_1518_; lean_object* v_i_1519_; lean_object* v_x_1528_; 
v_splitNatSub_1499_ = lean_ctor_get_uint8(v_a_1166_, 1);
v___x_1500_ = lean_unsigned_to_nat(2u);
v___x_1501_ = lean_array_fget(v_snd_1194_, v___x_1500_);
lean_dec(v_snd_1194_);
v___x_1502_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__78));
v___x_1503_ = l_Lean_Expr_const___override(v___x_1502_, v_us_1483_);
lean_inc(v___x_1501_);
v___x_1504_ = l_Lean_Expr_app___override(v___x_1503_, v___x_1501_);
v___x_1505_ = lean_box(0);
v_r_1506_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_r_1506_, 0, v___x_1504_);
lean_ctor_set(v_r_1506_, 1, v___x_1505_);
if (v_splitNatSub_1499_ == 1)
{
lean_object* v___x_1534_; lean_object* v_fst_1535_; 
v___x_1534_ = l_Lean_Expr_getAppFnArgs(v___x_1501_);
lean_dec(v___x_1501_);
v_fst_1535_ = lean_ctor_get(v___x_1534_, 0);
lean_inc(v_fst_1535_);
if (lean_obj_tag(v_fst_1535_) == 1)
{
lean_object* v_pre_1536_; 
v_pre_1536_ = lean_ctor_get(v_fst_1535_, 0);
lean_inc(v_pre_1536_);
if (lean_obj_tag(v_pre_1536_) == 1)
{
lean_object* v_pre_1537_; 
v_pre_1537_ = lean_ctor_get(v_pre_1536_, 0);
if (lean_obj_tag(v_pre_1537_) == 0)
{
lean_object* v_snd_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1598_; 
v_snd_1538_ = lean_ctor_get(v___x_1534_, 1);
v_isSharedCheck_1598_ = !lean_is_exclusive(v___x_1534_);
if (v_isSharedCheck_1598_ == 0)
{
lean_object* v_unused_1599_; 
v_unused_1599_ = lean_ctor_get(v___x_1534_, 0);
lean_dec(v_unused_1599_);
v___x_1540_ = v___x_1534_;
v_isShared_1541_ = v_isSharedCheck_1598_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_snd_1538_);
lean_dec(v___x_1534_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1598_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v_str_1542_; lean_object* v_str_1543_; lean_object* v___x_1544_; uint8_t v___x_1545_; 
v_str_1542_ = lean_ctor_get(v_fst_1535_, 1);
lean_inc_ref(v_str_1542_);
lean_dec_ref_known(v_fst_1535_, 2);
v_str_1543_ = lean_ctor_get(v_pre_1536_, 1);
lean_inc_ref(v_str_1543_);
lean_dec_ref_known(v_pre_1536_, 2);
v___x_1544_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__2));
v___x_1545_ = lean_string_dec_eq(v_str_1543_, v___x_1544_);
if (v___x_1545_ == 0)
{
uint8_t v___x_1546_; 
lean_del_object(v___x_1540_);
v___x_1546_ = lean_string_dec_eq(v_str_1543_, v___x_1485_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; uint8_t v___x_1548_; 
lean_del_object(v___x_1196_);
v___x_1547_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82));
v___x_1548_ = lean_string_dec_eq(v_str_1543_, v___x_1547_);
if (v___x_1548_ == 0)
{
lean_object* v___x_1549_; uint8_t v___x_1550_; 
v___x_1549_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79));
v___x_1550_ = lean_string_dec_eq(v_str_1543_, v___x_1549_);
lean_dec_ref(v_str_1543_);
if (v___x_1550_ == 0)
{
uint8_t v_tag_1551_; 
lean_dec_ref(v_str_1542_);
lean_dec(v_snd_1538_);
v_tag_1551_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1551_};
return _res;
}
else
{
lean_object* v___x_1552_; uint8_t v___x_1553_; 
v___x_1552_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86));
v___x_1553_ = lean_string_dec_eq(v_str_1542_, v___x_1552_);
lean_dec_ref(v_str_1542_);
if (v___x_1553_ == 0)
{
uint8_t v_tag_1554_; 
lean_dec(v_snd_1538_);
v_tag_1554_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1554_};
return _res;
}
else
{
lean_object* v___x_1555_; uint8_t v___x_1556_; 
v___x_1555_ = lean_array_get_size(v_snd_1538_);
v___x_1556_ = lean_nat_dec_eq(v___x_1555_, v___x_1500_);
if (v___x_1556_ == 0)
{
uint8_t v_tag_1557_; 
lean_dec(v_snd_1538_);
v_tag_1557_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1557_};
return _res;
}
else
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; 
v___x_1558_ = lean_array_fget(v_snd_1538_, v___x_1479_);
v___x_1559_ = lean_unsigned_to_nat(1u);
v___x_1560_ = lean_array_fget(v_snd_1538_, v___x_1559_);
lean_dec(v_snd_1538_);
v_n_1508_ = v___x_1558_;
v_x_1509_ = v___x_1560_;
goto v___jp_1507_;
}
}
}
}
else
{
lean_object* v___x_1561_; uint8_t v___x_1562_; 
lean_dec_ref(v_str_1543_);
v___x_1561_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87));
v___x_1562_ = lean_string_dec_eq(v_str_1542_, v___x_1561_);
lean_dec_ref(v_str_1542_);
if (v___x_1562_ == 0)
{
uint8_t v_tag_1563_; 
lean_dec(v_snd_1538_);
v_tag_1563_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1563_};
return _res;
}
else
{
lean_object* v___x_1564_; uint8_t v___x_1565_; 
v___x_1564_ = lean_array_get_size(v_snd_1538_);
v___x_1565_ = lean_nat_dec_eq(v___x_1564_, v___x_1500_);
if (v___x_1565_ == 0)
{
uint8_t v_tag_1566_; 
lean_dec(v_snd_1538_);
v_tag_1566_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1566_};
return _res;
}
else
{
lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1567_ = lean_array_fget(v_snd_1538_, v___x_1479_);
v___x_1568_ = lean_unsigned_to_nat(1u);
v___x_1569_ = lean_array_fget(v_snd_1538_, v___x_1568_);
lean_dec(v_snd_1538_);
v_n_1518_ = v___x_1567_;
v_i_1519_ = v___x_1569_;
goto v___jp_1517_;
}
}
}
}
else
{
lean_object* v___x_1570_; uint8_t v___x_1571_; 
lean_dec_ref(v_str_1543_);
v___x_1570_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88));
v___x_1571_ = lean_string_dec_eq(v_str_1542_, v___x_1570_);
lean_dec_ref(v_str_1542_);
if (v___x_1571_ == 0)
{
uint8_t v_tag_1572_; 
lean_dec(v_snd_1538_);
lean_del_object(v___x_1196_);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1572_};
return _res;
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; uint8_t v___x_1575_; 
v___x_1573_ = lean_array_get_size(v_snd_1538_);
v___x_1574_ = lean_unsigned_to_nat(1u);
v___x_1575_ = lean_nat_dec_eq(v___x_1573_, v___x_1574_);
if (v___x_1575_ == 0)
{
uint8_t v_tag_1576_; 
lean_dec(v_snd_1538_);
lean_del_object(v___x_1196_);
v_tag_1576_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1576_};
return _res;
}
else
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_array_fget(v_snd_1538_, v___x_1479_);
lean_dec(v_snd_1538_);
v_x_1528_ = v___x_1577_;
goto v___jp_1527_;
}
}
}
}
else
{
lean_object* v___x_1578_; uint8_t v___x_1579_; 
lean_dec_ref(v_str_1543_);
lean_del_object(v___x_1196_);
v___x_1578_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_groundNat_x3f___closed__9));
v___x_1579_ = lean_string_dec_eq(v_str_1542_, v___x_1578_);
lean_dec_ref(v_str_1542_);
if (v___x_1579_ == 0)
{
uint8_t v_tag_1580_; 
lean_del_object(v___x_1540_);
lean_dec(v_snd_1538_);
v_tag_1580_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1580_};
return _res;
}
else
{
lean_object* v___x_1581_; lean_object* v___x_1582_; uint8_t v___x_1583_; 
v___x_1581_ = lean_array_get_size(v_snd_1538_);
v___x_1582_ = lean_unsigned_to_nat(6u);
v___x_1583_ = lean_nat_dec_eq(v___x_1581_, v___x_1582_);
if (v___x_1583_ == 0)
{
uint8_t v_tag_1584_; 
lean_del_object(v___x_1540_);
lean_dec(v_snd_1538_);
v_tag_1584_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1584_};
return _res;
}
else
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; uint8_t v___x_1592_; 
v___x_1585_ = lean_unsigned_to_nat(4u);
v___x_1586_ = lean_array_fget(v_snd_1538_, v___x_1585_);
v___x_1587_ = lean_unsigned_to_nat(5u);
v___x_1588_ = lean_array_fget(v_snd_1538_, v___x_1587_);
lean_dec(v_snd_1538_);
v___x_1589_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__90));
v___x_1590_ = l_Lean_Expr_const___override(v___x_1589_, v_us_1483_);
v___x_1591_ = l_Lean_mkAppB(v___x_1590_, v___x_1586_, v___x_1588_);
v___x_1592_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1591_, v_r_1506_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1594_; 
if (v_isShared_1541_ == 0)
{
lean_ctor_set_tag(v___x_1540_, 1);
lean_ctor_set(v___x_1540_, 1, v_r_1506_);
lean_ctor_set(v___x_1540_, 0, v___x_1591_);
v___x_1594_ = v___x_1540_;
goto v_reusejp_1593_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v___x_1591_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v_r_1506_);
v___x_1594_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1593_;
}
v_reusejp_1593_:
{
uint8_t v_tag_1595_; 
v_tag_1595_ = 0;
struct lean_results_1 _res = {v___x_1594_, v_tag_1595_};
return _res;
}
}
else
{
uint8_t v_tag_1597_; 
lean_dec_ref(v___x_1591_);
lean_del_object(v___x_1540_);
v_tag_1597_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1597_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_1600_; 
lean_dec_ref_known(v_pre_1536_, 2);
lean_dec_ref_known(v_fst_1535_, 2);
lean_dec_ref(v___x_1534_);
lean_del_object(v___x_1196_);
v_tag_1600_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1600_};
return _res;
}
}
else
{
uint8_t v_tag_1601_; 
lean_dec(v_pre_1536_);
lean_dec_ref_known(v_fst_1535_, 2);
lean_dec_ref(v___x_1534_);
lean_del_object(v___x_1196_);
v_tag_1601_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1601_};
return _res;
}
}
else
{
uint8_t v_tag_1602_; 
lean_dec(v_fst_1535_);
lean_dec_ref(v___x_1534_);
lean_del_object(v___x_1196_);
v_tag_1602_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1602_};
return _res;
}
}
else
{
lean_object* v___x_1603_; lean_object* v_fst_1604_; 
v___x_1603_ = l_Lean_Expr_getAppFnArgs(v___x_1501_);
lean_dec(v___x_1501_);
v_fst_1604_ = lean_ctor_get(v___x_1603_, 0);
lean_inc(v_fst_1604_);
if (lean_obj_tag(v_fst_1604_) == 1)
{
lean_object* v_pre_1605_; 
v_pre_1605_ = lean_ctor_get(v_fst_1604_, 0);
lean_inc(v_pre_1605_);
if (lean_obj_tag(v_pre_1605_) == 1)
{
lean_object* v_pre_1606_; 
v_pre_1606_ = lean_ctor_get(v_pre_1605_, 0);
if (lean_obj_tag(v_pre_1606_) == 0)
{
lean_object* v_snd_1607_; lean_object* v_str_1608_; lean_object* v_str_1609_; uint8_t v___x_1610_; 
v_snd_1607_ = lean_ctor_get(v___x_1603_, 1);
lean_inc(v_snd_1607_);
lean_dec_ref(v___x_1603_);
v_str_1608_ = lean_ctor_get(v_fst_1604_, 1);
lean_inc_ref(v_str_1608_);
lean_dec_ref_known(v_fst_1604_, 2);
v_str_1609_ = lean_ctor_get(v_pre_1605_, 1);
lean_inc_ref(v_str_1609_);
lean_dec_ref_known(v_pre_1605_, 2);
v___x_1610_ = lean_string_dec_eq(v_str_1609_, v___x_1485_);
if (v___x_1610_ == 0)
{
lean_object* v___x_1611_; uint8_t v___x_1612_; 
lean_del_object(v___x_1196_);
v___x_1611_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__82));
v___x_1612_ = lean_string_dec_eq(v_str_1609_, v___x_1611_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__79));
v___x_1614_ = lean_string_dec_eq(v_str_1609_, v___x_1613_);
lean_dec_ref(v_str_1609_);
if (v___x_1614_ == 0)
{
uint8_t v_tag_1615_; 
lean_dec_ref(v_str_1608_);
lean_dec(v_snd_1607_);
v_tag_1615_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1615_};
return _res;
}
else
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__86));
v___x_1617_ = lean_string_dec_eq(v_str_1608_, v___x_1616_);
lean_dec_ref(v_str_1608_);
if (v___x_1617_ == 0)
{
uint8_t v_tag_1618_; 
lean_dec(v_snd_1607_);
v_tag_1618_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1618_};
return _res;
}
else
{
lean_object* v___x_1619_; uint8_t v___x_1620_; 
v___x_1619_ = lean_array_get_size(v_snd_1607_);
v___x_1620_ = lean_nat_dec_eq(v___x_1619_, v___x_1500_);
if (v___x_1620_ == 0)
{
uint8_t v_tag_1621_; 
lean_dec(v_snd_1607_);
v_tag_1621_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1621_};
return _res;
}
else
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; 
v___x_1622_ = lean_array_fget(v_snd_1607_, v___x_1479_);
v___x_1623_ = lean_unsigned_to_nat(1u);
v___x_1624_ = lean_array_fget(v_snd_1607_, v___x_1623_);
lean_dec(v_snd_1607_);
v_n_1508_ = v___x_1622_;
v_x_1509_ = v___x_1624_;
goto v___jp_1507_;
}
}
}
}
else
{
lean_object* v___x_1625_; uint8_t v___x_1626_; 
lean_dec_ref(v_str_1609_);
v___x_1625_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__87));
v___x_1626_ = lean_string_dec_eq(v_str_1608_, v___x_1625_);
lean_dec_ref(v_str_1608_);
if (v___x_1626_ == 0)
{
uint8_t v_tag_1627_; 
lean_dec(v_snd_1607_);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1627_};
return _res;
}
else
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = lean_array_get_size(v_snd_1607_);
v___x_1629_ = lean_nat_dec_eq(v___x_1628_, v___x_1500_);
if (v___x_1629_ == 0)
{
uint8_t v_tag_1630_; 
lean_dec(v_snd_1607_);
v_tag_1630_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1630_};
return _res;
}
else
{
lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1631_ = lean_array_fget(v_snd_1607_, v___x_1479_);
v___x_1632_ = lean_unsigned_to_nat(1u);
v___x_1633_ = lean_array_fget(v_snd_1607_, v___x_1632_);
lean_dec(v_snd_1607_);
v_n_1518_ = v___x_1631_;
v_i_1519_ = v___x_1633_;
goto v___jp_1517_;
}
}
}
}
else
{
lean_object* v___x_1634_; uint8_t v___x_1635_; 
lean_dec_ref(v_str_1609_);
v___x_1634_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__88));
v___x_1635_ = lean_string_dec_eq(v_str_1608_, v___x_1634_);
lean_dec_ref(v_str_1608_);
if (v___x_1635_ == 0)
{
uint8_t v_tag_1636_; 
lean_dec(v_snd_1607_);
lean_del_object(v___x_1196_);
v_tag_1636_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1636_};
return _res;
}
else
{
lean_object* v___x_1637_; lean_object* v___x_1638_; uint8_t v___x_1639_; 
v___x_1637_ = lean_array_get_size(v_snd_1607_);
v___x_1638_ = lean_unsigned_to_nat(1u);
v___x_1639_ = lean_nat_dec_eq(v___x_1637_, v___x_1638_);
if (v___x_1639_ == 0)
{
uint8_t v_tag_1640_; 
lean_dec(v_snd_1607_);
lean_del_object(v___x_1196_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1640_};
return _res;
}
else
{
lean_object* v___x_1641_; 
v___x_1641_ = lean_array_fget(v_snd_1607_, v___x_1479_);
lean_dec(v_snd_1607_);
v_x_1528_ = v___x_1641_;
goto v___jp_1527_;
}
}
}
}
else
{
uint8_t v_tag_1642_; 
lean_dec_ref_known(v_pre_1605_, 2);
lean_dec_ref_known(v_fst_1604_, 2);
lean_dec_ref(v___x_1603_);
lean_del_object(v___x_1196_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1642_};
return _res;
}
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref_known(v_fst_1604_, 2);
lean_dec(v_pre_1605_);
lean_dec_ref(v___x_1603_);
lean_del_object(v___x_1196_);
v_tag_1643_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1643_};
return _res;
}
}
else
{
uint8_t v_tag_1644_; 
lean_dec(v_fst_1604_);
lean_dec_ref(v___x_1603_);
lean_del_object(v___x_1196_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1644_};
return _res;
}
}
v___jp_1507_:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; uint8_t v___x_1513_; 
v___x_1510_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__81));
v___x_1511_ = l_Lean_Expr_const___override(v___x_1510_, v_us_1483_);
v___x_1512_ = l_Lean_mkAppB(v___x_1511_, v_n_1508_, v_x_1509_);
v___x_1513_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1512_, v_r_1506_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; uint8_t v_tag_1515_; 
v___x_1514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1512_);
lean_ctor_set(v___x_1514_, 1, v_r_1506_);
v_tag_1515_ = 0;
struct lean_results_1 _res = {v___x_1514_, v_tag_1515_};
return _res;
}
else
{
uint8_t v_tag_1516_; 
lean_dec_ref(v___x_1512_);
v_tag_1516_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1516_};
return _res;
}
}
v___jp_1517_:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v___x_1523_; 
v___x_1520_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__83));
v___x_1521_ = l_Lean_Expr_const___override(v___x_1520_, v_us_1483_);
v___x_1522_ = l_Lean_mkAppB(v___x_1521_, v_n_1518_, v_i_1519_);
v___x_1523_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1522_, v_r_1506_);
if (v___x_1523_ == 0)
{
lean_object* v___x_1524_; uint8_t v_tag_1525_; 
v___x_1524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1522_);
lean_ctor_set(v___x_1524_, 1, v_r_1506_);
v_tag_1525_ = 0;
struct lean_results_1 _res = {v___x_1524_, v_tag_1525_};
return _res;
}
else
{
uint8_t v_tag_1526_; 
lean_dec_ref(v___x_1522_);
v_tag_1526_ = 0;
struct lean_results_1 _res = {v_r_1506_, v_tag_1526_};
return _res;
}
}
v___jp_1527_:
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1529_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__85));
v___x_1530_ = l_Lean_Expr_const___override(v___x_1529_, v_us_1483_);
lean_inc_ref(v_x_1528_);
v___x_1531_ = l_Lean_Expr_app___override(v___x_1530_, v_x_1528_);
v___x_1532_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1531_, v_r_1506_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; 
v___x_1533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v_r_1506_);
v___y_1487_ = v_x_1528_;
v___y_1488_ = v___x_1533_;
goto v___jp_1486_;
}
else
{
lean_dec_ref(v___x_1531_);
v___y_1487_ = v_x_1528_;
v___y_1488_ = v_r_1506_;
goto v___jp_1486_;
}
}
}
else
{
lean_dec(v_us_1483_);
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
}
v___jp_1486_:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; uint8_t v___x_1492_; 
v___x_1489_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__76));
v___x_1490_ = l_Lean_Expr_const___override(v___x_1489_, v_us_1483_);
v___x_1491_ = l_Lean_Expr_app___override(v___x_1490_, v___y_1487_);
v___x_1492_ = l_List_elem___at___00Lean_Elab_Tactic_Omega_analyzeAtom_spec__0(v___x_1491_, v___y_1488_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1494_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set_tag(v___x_1196_, 1);
lean_ctor_set(v___x_1196_, 1, v___y_1488_);
lean_ctor_set(v___x_1196_, 0, v___x_1491_);
v___x_1494_ = v___x_1196_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1491_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v___y_1488_);
v___x_1494_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
uint8_t v_tag_1495_; 
v_tag_1495_ = 0;
struct lean_results_1 _res = {v___x_1494_, v_tag_1495_};
return _res;
}
}
else
{
uint8_t v_tag_1497_; 
lean_dec_ref(v___x_1491_);
lean_del_object(v___x_1196_);
v_tag_1497_ = 0;
struct lean_results_1 _res = {v___y_1488_, v_tag_1497_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
}
else
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
}
else
{
lean_del_object(v___x_1196_);
lean_dec(v_snd_1194_);
goto v___jp_1178_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1192_, 2);
lean_dec_ref_known(v_fst_1191_, 2);
lean_dec_ref(v___x_1190_);
goto v___jp_1178_;
}
}
case 0:
{
lean_object* v_snd_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1677_; 
v_snd_1647_ = lean_ctor_get(v___x_1190_, 1);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1677_ == 0)
{
lean_object* v_unused_1678_; 
v_unused_1678_ = lean_ctor_get(v___x_1190_, 0);
lean_dec(v_unused_1678_);
v___x_1649_ = v___x_1190_;
v_isShared_1650_ = v_isSharedCheck_1677_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_snd_1647_);
lean_dec(v___x_1190_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1677_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v_str_1651_; lean_object* v___x_1652_; uint8_t v___x_1653_; 
v_str_1651_ = lean_ctor_get(v_fst_1191_, 1);
lean_inc_ref(v_str_1651_);
lean_dec_ref_known(v_fst_1191_, 2);
v___x_1652_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__91));
v___x_1653_ = lean_string_dec_eq(v_str_1651_, v___x_1652_);
lean_dec_ref(v_str_1651_);
if (v___x_1653_ == 0)
{
lean_del_object(v___x_1649_);
lean_dec(v_snd_1647_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; 
v___x_1654_ = lean_array_get_size(v_snd_1647_);
v___x_1655_ = lean_unsigned_to_nat(5u);
v___x_1656_ = lean_nat_dec_eq(v___x_1654_, v___x_1655_);
if (v___x_1656_ == 0)
{
lean_del_object(v___x_1649_);
lean_dec(v_snd_1647_);
goto v___jp_1178_;
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; uint8_t v___x_1661_; 
v___x_1657_ = lean_unsigned_to_nat(0u);
v___x_1658_ = lean_array_fget(v_snd_1647_, v___x_1657_);
v___x_1659_ = lean_box(0);
v___x_1660_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2, &l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2_once, _init_l_Lean_Elab_Tactic_Omega_atomsList___redArg___closed__2);
v___x_1661_ = lean_expr_eqv(v___x_1658_, v___x_1660_);
if (v___x_1661_ == 0)
{
uint8_t v_tag_1662_; 
lean_dec(v___x_1658_);
lean_del_object(v___x_1649_);
lean_dec(v_snd_1647_);
v_tag_1662_ = 0;
struct lean_results_1 _res = {v___x_1659_, v_tag_1662_};
return _res;
}
else
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1674_; 
v___x_1663_ = lean_unsigned_to_nat(1u);
v___x_1664_ = lean_array_fget(v_snd_1647_, v___x_1663_);
v___x_1665_ = lean_unsigned_to_nat(2u);
v___x_1666_ = lean_array_fget(v_snd_1647_, v___x_1665_);
v___x_1667_ = lean_unsigned_to_nat(3u);
v___x_1668_ = lean_array_fget(v_snd_1647_, v___x_1667_);
v___x_1669_ = lean_unsigned_to_nat(4u);
v___x_1670_ = lean_array_fget(v_snd_1647_, v___x_1669_);
lean_dec(v_snd_1647_);
v___x_1671_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94, &l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94_once, _init_l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___closed__94);
v___x_1672_ = l_Lean_mkApp5(v___x_1671_, v___x_1658_, v___x_1664_, v___x_1666_, v___x_1668_, v___x_1670_);
if (v_isShared_1650_ == 0)
{
lean_ctor_set_tag(v___x_1649_, 1);
lean_ctor_set(v___x_1649_, 1, v___x_1659_);
lean_ctor_set(v___x_1649_, 0, v___x_1672_);
v___x_1674_ = v___x_1649_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1676_, 1, v___x_1659_);
v___x_1674_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
uint8_t v_tag_1675_; 
v_tag_1675_ = 0;
struct lean_results_1 _res = {v___x_1674_, v_tag_1675_};
return _res;
}
}
}
}
}
}
default: 
{
lean_dec_ref_known(v_fst_1191_, 2);
lean_dec_ref(v___x_1190_);
goto v___jp_1178_;
}
}
}
else
{
lean_dec(v_fst_1191_);
lean_dec_ref(v___x_1190_);
goto v___jp_1178_;
}
v___jp_1172_:
{
lean_object* v___x_1173_; uint8_t v_tag_1174_; 
v___x_1173_ = lean_box(0);
v_tag_1174_ = 0;
struct lean_results_1 _res = {v___x_1173_, v_tag_1174_};
return _res;
}
v___jp_1175_:
{
lean_object* v___x_1176_; uint8_t v_tag_1177_; 
v___x_1176_ = lean_box(0);
v_tag_1177_ = 0;
struct lean_results_1 _res = {v___x_1176_, v_tag_1177_};
return _res;
}
v___jp_1178_:
{
lean_object* v___x_1179_; uint8_t v_tag_1180_; 
v___x_1179_ = lean_box(0);
v_tag_1180_ = 0;
struct lean_results_1 _res = {v___x_1179_, v_tag_1180_};
return _res;
}
v___jp_1181_:
{
lean_object* v___x_1182_; uint8_t v_tag_1183_; 
v___x_1182_ = lean_box(0);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v___x_1182_, v_tag_1183_};
return _res;
}
v___jp_1184_:
{
lean_object* v___x_1185_; uint8_t v_tag_1186_; 
v___x_1185_ = lean_box(0);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
v___jp_1187_:
{
lean_object* v___x_1188_; uint8_t v_tag_1189_; 
v___x_1188_ = lean_box(0);
v_tag_1189_ = 0;
struct lean_results_1 _res = {v___x_1188_, v_tag_1189_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg___boxed(lean_object* v_e_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v_res_1686_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v_e_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_);
v_res_1686_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1686_, 0, _res.v0);
}
lean_dec(v_a_1684_);
lean_dec_ref(v_a_1683_);
lean_dec(v_a_1682_);
lean_dec_ref(v_a_1681_);
lean_dec_ref(v_a_1680_);
lean_dec_ref(v_e_1679_);
return v_res_1686_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_analyzeAtom(lean_object* v_e_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, uint8_t v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_a_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_){
_start:
{
return l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v_e_1687_, v_a_1690_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_analyzeAtom___boxed(lean_object* v_e_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_){
_start:
{
uint8_t v_a_boxed_1711_; lean_object* v_res_1712_; 
v_a_boxed_1711_ = lean_unbox(v_a_1704_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_analyzeAtom(v_e_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_boxed_1711_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_);
v_res_1712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1712_, 0, _res.v0);
}
lean_dec(v_a_1709_);
lean_dec_ref(v_a_1708_);
lean_dec(v_a_1707_);
lean_dec_ref(v_a_1706_);
lean_dec(v_a_1705_);
lean_dec_ref(v_a_1703_);
lean_dec(v_a_1702_);
lean_dec(v_a_1701_);
lean_dec_ref(v_e_1700_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(lean_object* v_a_1713_, lean_object* v_x_1714_){
_start:
{
if (!lean_is_scalar(v_x_1714_))
{
lean_object* v_key_1716_; lean_object* v_value_1717_; lean_object* v_tail_1718_; uint8_t v___x_1719_; 
v_key_1716_ = lean_ctor_get(v_x_1714_, 0);
v_value_1717_ = lean_ctor_get(v_x_1714_, 1);
v_tail_1718_ = lean_ctor_get(v_x_1714_, 2);
v___x_1719_ = lean_expr_eqv(v_key_1716_, v_a_1713_);
if (v___x_1719_ == 0)
{
v_x_1714_ = v_tail_1718_;
goto _start;
}
else
{
lean_object* v___x_1721_; 
lean_inc(v_value_1717_);
v___x_1721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1721_, 0, v_value_1717_);
return v___x_1721_;
}
}
else
{
lean_object* v___x_1715_; 
v___x_1715_ = lean_box(0);
return v___x_1715_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg___boxed(lean_object* v_a_1722_, lean_object* v_x_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_1722_, v_x_1723_);
lean_dec(v_x_1723_);
lean_dec_ref(v_a_1722_);
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(lean_object* v_m_1725_, lean_object* v_a_1726_){
_start:
{
lean_object* v_buckets_1727_; lean_object* v___x_1728_; uint64_t v___x_1729_; uint64_t v___x_1730_; uint64_t v___x_1731_; uint64_t v_fold_1732_; uint64_t v___x_1733_; uint64_t v___x_1734_; uint64_t v___x_1735_; size_t v___x_1736_; size_t v___x_1737_; size_t v___x_1738_; size_t v___x_1739_; size_t v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v_buckets_1727_ = lean_ctor_get(v_m_1725_, 1);
v___x_1728_ = lean_array_get_size(v_buckets_1727_);
v___x_1729_ = l_Lean_Expr_hash(v_a_1726_);
v___x_1730_ = 32ULL;
v___x_1731_ = lean_uint64_shift_right(v___x_1729_, v___x_1730_);
v_fold_1732_ = lean_uint64_xor(v___x_1729_, v___x_1731_);
v___x_1733_ = 16ULL;
v___x_1734_ = lean_uint64_shift_right(v_fold_1732_, v___x_1733_);
v___x_1735_ = lean_uint64_xor(v_fold_1732_, v___x_1734_);
v___x_1736_ = lean_uint64_to_usize(v___x_1735_);
v___x_1737_ = lean_usize_of_nat(v___x_1728_);
v___x_1738_ = ((size_t)1ULL);
v___x_1739_ = lean_usize_sub(v___x_1737_, v___x_1738_);
v___x_1740_ = lean_usize_land(v___x_1736_, v___x_1739_);
v___x_1741_ = lean_array_uget_borrowed(v_buckets_1727_, v___x_1740_);
v___x_1742_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_1726_, v___x_1741_);
return v___x_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg___boxed(lean_object* v_m_1743_, lean_object* v_a_1744_){
_start:
{
lean_object* v_res_1745_; 
v_res_1745_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v_m_1743_, v_a_1744_);
lean_dec_ref(v_a_1744_);
lean_dec_ref(v_m_1743_);
return v_res_1745_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(lean_object* v_a_1746_, lean_object* v_x_1747_){
_start:
{
if (!lean_is_scalar(v_x_1747_))
{
lean_object* v_key_1749_; lean_object* v_tail_1750_; uint8_t v___x_1751_; 
v_key_1749_ = lean_ctor_get(v_x_1747_, 0);
v_tail_1750_ = lean_ctor_get(v_x_1747_, 2);
v___x_1751_ = lean_expr_eqv(v_key_1749_, v_a_1746_);
if (v___x_1751_ == 0)
{
v_x_1747_ = v_tail_1750_;
goto _start;
}
else
{
return v___x_1751_;
}
}
else
{
uint8_t v___x_1748_; 
v___x_1748_ = 0;
return v___x_1748_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg___boxed(lean_object* v_a_1753_, lean_object* v_x_1754_){
_start:
{
uint8_t v_res_1755_; lean_object* v_r_1756_; 
v_res_1755_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_1753_, v_x_1754_);
lean_dec(v_x_1754_);
lean_dec_ref(v_a_1753_);
v_r_1756_ = lean_box(v_res_1755_);
return v_r_1756_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(lean_object* v_x_1757_, lean_object* v_x_1758_){
_start:
{
if (!lean_is_scalar(v_x_1758_))
{
lean_object* v_key_1759_; lean_object* v_value_1760_; lean_object* v_tail_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1784_; 
v_key_1759_ = lean_ctor_get(v_x_1758_, 0);
v_value_1760_ = lean_ctor_get(v_x_1758_, 1);
v_tail_1761_ = lean_ctor_get(v_x_1758_, 2);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_x_1758_);
if (v_isSharedCheck_1784_ == 0)
{
v___x_1763_ = v_x_1758_;
v_isShared_1764_ = v_isSharedCheck_1784_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_tail_1761_);
lean_inc(v_value_1760_);
lean_inc(v_key_1759_);
lean_dec(v_x_1758_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1784_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1765_; uint64_t v___x_1766_; uint64_t v___x_1767_; uint64_t v___x_1768_; uint64_t v_fold_1769_; uint64_t v___x_1770_; uint64_t v___x_1771_; uint64_t v___x_1772_; size_t v___x_1773_; size_t v___x_1774_; size_t v___x_1775_; size_t v___x_1776_; size_t v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1780_; 
v___x_1765_ = lean_array_get_size(v_x_1757_);
v___x_1766_ = l_Lean_Expr_hash(v_key_1759_);
v___x_1767_ = 32ULL;
v___x_1768_ = lean_uint64_shift_right(v___x_1766_, v___x_1767_);
v_fold_1769_ = lean_uint64_xor(v___x_1766_, v___x_1768_);
v___x_1770_ = 16ULL;
v___x_1771_ = lean_uint64_shift_right(v_fold_1769_, v___x_1770_);
v___x_1772_ = lean_uint64_xor(v_fold_1769_, v___x_1771_);
v___x_1773_ = lean_uint64_to_usize(v___x_1772_);
v___x_1774_ = lean_usize_of_nat(v___x_1765_);
v___x_1775_ = ((size_t)1ULL);
v___x_1776_ = lean_usize_sub(v___x_1774_, v___x_1775_);
v___x_1777_ = lean_usize_land(v___x_1773_, v___x_1776_);
v___x_1778_ = lean_array_uget_borrowed(v_x_1757_, v___x_1777_);
lean_inc(v___x_1778_);
if (v_isShared_1764_ == 0)
{
lean_ctor_set(v___x_1763_, 2, v___x_1778_);
v___x_1780_ = v___x_1763_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_key_1759_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v_value_1760_);
lean_ctor_set(v_reuseFailAlloc_1783_, 2, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
lean_object* v___x_1781_; 
v___x_1781_ = lean_array_uset(v_x_1757_, v___x_1777_, v___x_1780_);
v_x_1757_ = v___x_1781_;
v_x_1758_ = v_tail_1761_;
goto _start;
}
}
}
else
{
return v_x_1757_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1785_, lean_object* v_source_1786_, lean_object* v_target_1787_){
_start:
{
lean_object* v___x_1788_; uint8_t v___x_1789_; 
v___x_1788_ = lean_array_get_size(v_source_1786_);
v___x_1789_ = lean_nat_dec_lt(v_i_1785_, v___x_1788_);
if (v___x_1789_ == 0)
{
lean_dec_ref(v_source_1786_);
lean_dec(v_i_1785_);
return v_target_1787_;
}
else
{
lean_object* v_xs_1790_; lean_object* v_es_1791_; lean_object* v___x_1792_; lean_object* v_source_1793_; lean_object* v_target_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v_xs_1790_ = lean_ensure_exclusive_array(v_source_1786_);
v_es_1791_ = lean_array_fget_borrowed(v_xs_1790_, v_i_1785_);
v___x_1792_ = lean_box(0);
v_source_1793_ = lean_array_fset_exclusive_no_dec(v_xs_1790_, v_i_1785_, v___x_1792_);
v_target_1794_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(v_target_1787_, v_es_1791_);
v___x_1795_ = lean_unsigned_to_nat(1u);
v___x_1796_ = lean_nat_add(v_i_1785_, v___x_1795_);
lean_dec(v_i_1785_);
v_i_1785_ = v___x_1796_;
v_source_1786_ = v_source_1793_;
v_target_1787_ = v_target_1794_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(lean_object* v_data_1798_){
_start:
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v_nbuckets_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1799_ = lean_array_get_size(v_data_1798_);
v___x_1800_ = lean_unsigned_to_nat(2u);
v_nbuckets_1801_ = lean_nat_mul(v___x_1799_, v___x_1800_);
v___x_1802_ = lean_unsigned_to_nat(0u);
v___x_1803_ = lean_box(0);
v___x_1804_ = lean_mk_array(v_nbuckets_1801_, v___x_1803_);
v___x_1805_ = lean_array_propagate_mark(v_data_1798_, v___x_1804_);
v___x_1806_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(v___x_1802_, v_data_1798_, v___x_1805_);
return v___x_1806_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(lean_object* v_a_1807_, lean_object* v_b_1808_, lean_object* v_x_1809_){
_start:
{
if (!lean_is_scalar(v_x_1809_))
{
lean_object* v_key_1810_; lean_object* v_value_1811_; lean_object* v_tail_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1824_; 
v_key_1810_ = lean_ctor_get(v_x_1809_, 0);
v_value_1811_ = lean_ctor_get(v_x_1809_, 1);
v_tail_1812_ = lean_ctor_get(v_x_1809_, 2);
v_isSharedCheck_1824_ = !lean_is_exclusive(v_x_1809_);
if (v_isSharedCheck_1824_ == 0)
{
v___x_1814_ = v_x_1809_;
v_isShared_1815_ = v_isSharedCheck_1824_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_tail_1812_);
lean_inc(v_value_1811_);
lean_inc(v_key_1810_);
lean_dec(v_x_1809_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1824_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
uint8_t v___x_1816_; 
v___x_1816_ = lean_expr_eqv(v_key_1810_, v_a_1807_);
if (v___x_1816_ == 0)
{
lean_object* v___x_1817_; lean_object* v___x_1819_; 
v___x_1817_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_1807_, v_b_1808_, v_tail_1812_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 2, v___x_1817_);
v___x_1819_ = v___x_1814_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v_key_1810_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v_value_1811_);
lean_ctor_set(v_reuseFailAlloc_1820_, 2, v___x_1817_);
v___x_1819_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
return v___x_1819_;
}
}
else
{
lean_object* v___x_1822_; 
lean_dec(v_value_1811_);
lean_dec(v_key_1810_);
if (v_isShared_1815_ == 0)
{
lean_ctor_set(v___x_1814_, 1, v_b_1808_);
lean_ctor_set(v___x_1814_, 0, v_a_1807_);
v___x_1822_ = v___x_1814_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_a_1807_);
lean_ctor_set(v_reuseFailAlloc_1823_, 1, v_b_1808_);
lean_ctor_set(v_reuseFailAlloc_1823_, 2, v_tail_1812_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
}
else
{
lean_dec(v_b_1808_);
lean_dec_ref(v_a_1807_);
return v_x_1809_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(lean_object* v_m_1825_, lean_object* v_a_1826_, lean_object* v_b_1827_){
_start:
{
lean_object* v_size_1828_; lean_object* v_buckets_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1872_; 
v_size_1828_ = lean_ctor_get(v_m_1825_, 0);
v_buckets_1829_ = lean_ctor_get(v_m_1825_, 1);
v_isSharedCheck_1872_ = !lean_is_exclusive(v_m_1825_);
if (v_isSharedCheck_1872_ == 0)
{
v___x_1831_ = v_m_1825_;
v_isShared_1832_ = v_isSharedCheck_1872_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_buckets_1829_);
lean_inc(v_size_1828_);
lean_dec(v_m_1825_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1872_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v___x_1833_; uint64_t v___x_1834_; uint64_t v___x_1835_; uint64_t v___x_1836_; uint64_t v_fold_1837_; uint64_t v___x_1838_; uint64_t v___x_1839_; uint64_t v___x_1840_; size_t v___x_1841_; size_t v___x_1842_; size_t v___x_1843_; size_t v___x_1844_; size_t v___x_1845_; lean_object* v_bkt_1846_; uint8_t v___x_1847_; 
v___x_1833_ = lean_array_get_size(v_buckets_1829_);
v___x_1834_ = l_Lean_Expr_hash(v_a_1826_);
v___x_1835_ = 32ULL;
v___x_1836_ = lean_uint64_shift_right(v___x_1834_, v___x_1835_);
v_fold_1837_ = lean_uint64_xor(v___x_1834_, v___x_1836_);
v___x_1838_ = 16ULL;
v___x_1839_ = lean_uint64_shift_right(v_fold_1837_, v___x_1838_);
v___x_1840_ = lean_uint64_xor(v_fold_1837_, v___x_1839_);
v___x_1841_ = lean_uint64_to_usize(v___x_1840_);
v___x_1842_ = lean_usize_of_nat(v___x_1833_);
v___x_1843_ = ((size_t)1ULL);
v___x_1844_ = lean_usize_sub(v___x_1842_, v___x_1843_);
v___x_1845_ = lean_usize_land(v___x_1841_, v___x_1844_);
v_bkt_1846_ = lean_array_uget_borrowed(v_buckets_1829_, v___x_1845_);
v___x_1847_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_1826_, v_bkt_1846_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; lean_object* v_size_x27_1849_; lean_object* v___x_1850_; lean_object* v_buckets_x27_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; uint8_t v___x_1857_; 
v___x_1848_ = lean_unsigned_to_nat(1u);
v_size_x27_1849_ = lean_nat_add(v_size_1828_, v___x_1848_);
lean_dec(v_size_1828_);
lean_inc(v_bkt_1846_);
v___x_1850_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1850_, 0, v_a_1826_);
lean_ctor_set(v___x_1850_, 1, v_b_1827_);
lean_ctor_set(v___x_1850_, 2, v_bkt_1846_);
v_buckets_x27_1851_ = lean_array_uset(v_buckets_1829_, v___x_1845_, v___x_1850_);
v___x_1852_ = lean_unsigned_to_nat(4u);
v___x_1853_ = lean_nat_mul(v_size_x27_1849_, v___x_1852_);
v___x_1854_ = lean_unsigned_to_nat(3u);
v___x_1855_ = lean_nat_div(v___x_1853_, v___x_1854_);
lean_dec(v___x_1853_);
v___x_1856_ = lean_array_get_size(v_buckets_x27_1851_);
v___x_1857_ = lean_nat_dec_le(v___x_1855_, v___x_1856_);
lean_dec(v___x_1855_);
if (v___x_1857_ == 0)
{
lean_object* v_val_1858_; lean_object* v___x_1860_; 
v_val_1858_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(v_buckets_x27_1851_);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 1, v_val_1858_);
lean_ctor_set(v___x_1831_, 0, v_size_x27_1849_);
v___x_1860_ = v___x_1831_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_size_x27_1849_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_val_1858_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
else
{
lean_object* v___x_1863_; 
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 1, v_buckets_x27_1851_);
lean_ctor_set(v___x_1831_, 0, v_size_x27_1849_);
v___x_1863_ = v___x_1831_;
goto v_reusejp_1862_;
}
else
{
lean_object* v_reuseFailAlloc_1864_; 
v_reuseFailAlloc_1864_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1864_, 0, v_size_x27_1849_);
lean_ctor_set(v_reuseFailAlloc_1864_, 1, v_buckets_x27_1851_);
v___x_1863_ = v_reuseFailAlloc_1864_;
goto v_reusejp_1862_;
}
v_reusejp_1862_:
{
return v___x_1863_;
}
}
}
else
{
lean_object* v___x_1865_; lean_object* v_buckets_x27_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1870_; 
lean_inc(v_bkt_1846_);
v___x_1865_ = lean_box(0);
v_buckets_x27_1866_ = lean_array_uset(v_buckets_1829_, v___x_1845_, v___x_1865_);
v___x_1867_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_1826_, v_b_1827_, v_bkt_1846_);
v___x_1868_ = lean_array_uset(v_buckets_x27_1866_, v___x_1845_, v___x_1867_);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 1, v___x_1868_);
v___x_1870_ = v___x_1831_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1871_; 
v_reuseFailAlloc_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1871_, 0, v_size_1828_);
lean_ctor_set(v_reuseFailAlloc_1871_, 1, v___x_1868_);
v___x_1870_ = v_reuseFailAlloc_1871_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
return v___x_1870_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(lean_object* v_msgData_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v___x_1879_; lean_object* v_env_1880_; uint8_t v___x_1881_; lean_object* v_env_1882_; lean_object* v___x_1883_; lean_object* v_toCold_1884_; lean_object* v_mctx_1885_; lean_object* v_lctx_1886_; lean_object* v_options_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; uint8_t v_tag_1890_; 
v___x_1879_ = lean_st_ref_get(v___y_1877_);
v_env_1880_ = lean_ctor_get(v___x_1879_, 0);
lean_inc_ref(v_env_1880_);
lean_dec(v___x_1879_);
v___x_1881_ = 0;
v_env_1882_ = l_Lean_Environment_setRecordingDeps(v_env_1880_, v___x_1881_);
v___x_1883_ = lean_st_ref_get(v___y_1875_);
v_toCold_1884_ = lean_ctor_get(v___y_1876_, 0);
v_mctx_1885_ = lean_ctor_get(v___x_1883_, 0);
lean_inc_ref(v_mctx_1885_);
lean_dec(v___x_1883_);
v_lctx_1886_ = lean_ctor_get(v___y_1874_, 2);
v_options_1887_ = lean_ctor_get(v_toCold_1884_, 2);
lean_inc_ref(v_options_1887_);
lean_inc_ref(v_lctx_1886_);
v___x_1888_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1888_, 0, v_env_1882_);
lean_ctor_set(v___x_1888_, 1, v_mctx_1885_);
lean_ctor_set(v___x_1888_, 2, v_lctx_1886_);
lean_ctor_set(v___x_1888_, 3, v_options_1887_);
v___x_1889_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1888_);
lean_ctor_set(v___x_1889_, 1, v_msgData_1873_);
v_tag_1890_ = 0;
struct lean_results_1 _res = {v___x_1889_, v_tag_1890_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8___boxed(lean_object* v_msgData_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
lean_object* v_res_1897_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(v_msgData_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
v_res_1897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1897_, 0, _res.v0);
}
lean_dec(v___y_1895_);
lean_dec_ref(v___y_1894_);
lean_dec(v___y_1893_);
lean_dec_ref(v___y_1892_);
return v_res_1897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(lean_object* v_cls_1901_, lean_object* v_msg_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
lean_object* v_ref_1908_; lean_object* v___y_1909_; uint8_t v___y_1910_; lean_object* v___x_1911_; lean_object* v_traceState_1912_; lean_object* v_env_1913_; lean_object* v_nextMacroScope_1914_; lean_object* v_ngen_1915_; lean_object* v_auxDeclNGen_1916_; lean_object* v_cache_1917_; lean_object* v_recordedDeps_1918_; lean_object* v_messages_1919_; lean_object* v_infoState_1920_; lean_object* v_snapshotTasks_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1949_; 
v_ref_1908_ = lean_ctor_get(v___y_1905_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4_spec__8(v_msg_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_);
v___y_1909_ = _res.v0;
v___y_1910_ = _res.v1;
}
v___x_1911_ = lean_st_ref_take(v___y_1906_);
v_traceState_1912_ = lean_ctor_get(v___x_1911_, 4);
v_env_1913_ = lean_ctor_get(v___x_1911_, 0);
v_nextMacroScope_1914_ = lean_ctor_get(v___x_1911_, 1);
v_ngen_1915_ = lean_ctor_get(v___x_1911_, 2);
v_auxDeclNGen_1916_ = lean_ctor_get(v___x_1911_, 3);
v_cache_1917_ = lean_ctor_get(v___x_1911_, 5);
v_recordedDeps_1918_ = lean_ctor_get(v___x_1911_, 6);
v_messages_1919_ = lean_ctor_get(v___x_1911_, 7);
v_infoState_1920_ = lean_ctor_get(v___x_1911_, 8);
v_snapshotTasks_1921_ = lean_ctor_get(v___x_1911_, 9);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1923_ = v___x_1911_;
v_isShared_1924_ = v_isSharedCheck_1949_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_snapshotTasks_1921_);
lean_inc(v_infoState_1920_);
lean_inc(v_messages_1919_);
lean_inc(v_recordedDeps_1918_);
lean_inc(v_cache_1917_);
lean_inc(v_traceState_1912_);
lean_inc(v_auxDeclNGen_1916_);
lean_inc(v_ngen_1915_);
lean_inc(v_nextMacroScope_1914_);
lean_inc(v_env_1913_);
lean_dec(v___x_1911_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1949_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
uint64_t v_tid_1925_; lean_object* v_traces_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1948_; 
v_tid_1925_ = lean_ctor_get_uint64(v_traceState_1912_, sizeof(void*)*1);
v_traces_1926_ = lean_ctor_get(v_traceState_1912_, 0);
v_isSharedCheck_1948_ = !lean_is_exclusive(v_traceState_1912_);
if (v_isSharedCheck_1948_ == 0)
{
v___x_1928_ = v_traceState_1912_;
v_isShared_1929_ = v_isSharedCheck_1948_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_traces_1926_);
lean_dec(v_traceState_1912_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1948_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; double v___x_1932_; uint8_t v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1941_; 
v___x_1930_ = lean_box(0);
v___x_1931_ = lean_box(0);
v___x_1932_ = lean_float_of_bits(0ULL);
v___x_1933_ = 0;
v___x_1934_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__0));
v___x_1935_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1935_, 0, v_cls_1901_);
lean_ctor_set(v___x_1935_, 1, v___x_1931_);
lean_ctor_set(v___x_1935_, 2, v___x_1934_);
lean_ctor_set_float(v___x_1935_, sizeof(void*)*3, v___x_1932_);
lean_ctor_set_float(v___x_1935_, sizeof(void*)*3 + 8, v___x_1932_);
lean_ctor_set_uint8(v___x_1935_, sizeof(void*)*3 + 16, v___x_1933_);
v___x_1936_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___closed__1));
v___x_1937_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1935_);
lean_ctor_set(v___x_1937_, 1, v___y_1909_);
lean_ctor_set(v___x_1937_, 2, v___x_1936_);
lean_inc(v_ref_1908_);
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v_ref_1908_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = l_Lean_PersistentArray_push___redArg(v_traces_1926_, v___x_1938_);
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 0, v___x_1939_);
v___x_1941_ = v___x_1928_;
goto v_reusejp_1940_;
}
else
{
lean_object* v_reuseFailAlloc_1947_; 
v_reuseFailAlloc_1947_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1947_, 0, v___x_1939_);
lean_ctor_set_uint64(v_reuseFailAlloc_1947_, sizeof(void*)*1, v_tid_1925_);
v___x_1941_ = v_reuseFailAlloc_1947_;
goto v_reusejp_1940_;
}
v_reusejp_1940_:
{
lean_object* v___x_1943_; 
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 4, v___x_1941_);
v___x_1943_ = v___x_1923_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v_env_1913_);
lean_ctor_set(v_reuseFailAlloc_1946_, 1, v_nextMacroScope_1914_);
lean_ctor_set(v_reuseFailAlloc_1946_, 2, v_ngen_1915_);
lean_ctor_set(v_reuseFailAlloc_1946_, 3, v_auxDeclNGen_1916_);
lean_ctor_set(v_reuseFailAlloc_1946_, 4, v___x_1941_);
lean_ctor_set(v_reuseFailAlloc_1946_, 5, v_cache_1917_);
lean_ctor_set(v_reuseFailAlloc_1946_, 6, v_recordedDeps_1918_);
lean_ctor_set(v_reuseFailAlloc_1946_, 7, v_messages_1919_);
lean_ctor_set(v_reuseFailAlloc_1946_, 8, v_infoState_1920_);
lean_ctor_set(v_reuseFailAlloc_1946_, 9, v_snapshotTasks_1921_);
v___x_1943_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
lean_object* v___x_1944_; uint8_t v_tag_1945_; 
v___x_1944_ = lean_st_ref_put(v___y_1906_, v___x_1943_);
v_tag_1945_ = 0;
struct lean_results_1 _res = {v___x_1930_, v_tag_1945_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg___boxed(lean_object* v_cls_1950_, lean_object* v_msg_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_res_1957_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v_cls_1950_, v_msg_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
return v_res_1957_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(lean_object* v_x_1958_, lean_object* v_x_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_){
_start:
{
if (!lean_is_scalar(v_x_1958_))
{
lean_object* v_head_1967_; lean_object* v_tail_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1981_; 
v_head_1967_ = lean_ctor_get(v_x_1958_, 0);
v_tail_1968_ = lean_ctor_get(v_x_1958_, 1);
v_isSharedCheck_1981_ = !lean_is_exclusive(v_x_1958_);
if (v_isSharedCheck_1981_ == 0)
{
v___x_1970_ = v_x_1958_;
v_isShared_1971_ = v_isSharedCheck_1981_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_tail_1968_);
lean_inc(v_head_1967_);
lean_dec(v_x_1958_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1981_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_infer_type(v_head_1967_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_ptr_tag(v___x_1972_) == 0)
{
lean_object* v_a_1973_; lean_object* v___x_1975_; 
v_a_1973_ = lean_ctor_get(v___x_1972_, 0);
lean_inc(v_a_1973_);
lean_dec_ref_known(v___x_1972_, 1);
if (v_isShared_1971_ == 0)
{
lean_ctor_set(v___x_1970_, 1, v_x_1959_);
lean_ctor_set(v___x_1970_, 0, v_a_1973_);
v___x_1975_ = v___x_1970_;
goto v_reusejp_1974_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v_a_1973_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_x_1959_);
v___x_1975_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1974_;
}
v_reusejp_1974_:
{
v_x_1958_ = v_tail_1968_;
v_x_1959_ = v___x_1975_;
goto _start;
}
}
else
{
lean_object* v_a_1979_; uint8_t v_tag_1980_; 
lean_del_object(v___x_1970_);
lean_dec(v_tail_1968_);
lean_dec(v_x_1959_);
v_a_1979_ = lean_ctor_get(v___x_1972_, 0);
lean_inc(v_a_1979_);
lean_dec_ref_known(v___x_1972_, 1);
v_tag_1980_ = 1;
struct lean_results_1 _res = {v_a_1979_, v_tag_1980_};
return _res;
}
}
}
else
{
lean_object* v___x_1965_; uint8_t v_tag_1966_; 
v___x_1965_ = l_List_reverse___redArg(v_x_1959_);
v_tag_1966_ = 0;
struct lean_results_1 _res = {v___x_1965_, v_tag_1966_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg___boxed(lean_object* v_x_1982_, lean_object* v_x_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v_x_1982_, v_x_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__3(lean_object* v_a_1990_, lean_object* v_a_1991_){
_start:
{
if (!lean_is_scalar(v_a_1990_))
{
lean_object* v_head_1993_; lean_object* v_tail_1994_; lean_object* v___x_1996_; uint8_t v_isShared_1997_; uint8_t v_isSharedCheck_2003_; 
v_head_1993_ = lean_ctor_get(v_a_1990_, 0);
v_tail_1994_ = lean_ctor_get(v_a_1990_, 1);
v_isSharedCheck_2003_ = !lean_is_exclusive(v_a_1990_);
if (v_isSharedCheck_2003_ == 0)
{
v___x_1996_ = v_a_1990_;
v_isShared_1997_ = v_isSharedCheck_2003_;
goto v_resetjp_1995_;
}
else
{
lean_inc(v_tail_1994_);
lean_inc(v_head_1993_);
lean_dec(v_a_1990_);
v___x_1996_ = lean_box(0);
v_isShared_1997_ = v_isSharedCheck_2003_;
goto v_resetjp_1995_;
}
v_resetjp_1995_:
{
lean_object* v___x_1998_; lean_object* v___x_2000_; 
v___x_1998_ = l_Lean_MessageData_ofExpr(v_head_1993_);
if (v_isShared_1997_ == 0)
{
lean_ctor_set(v___x_1996_, 1, v_a_1991_);
lean_ctor_set(v___x_1996_, 0, v___x_1998_);
v___x_2000_ = v___x_1996_;
goto v_reusejp_1999_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v___x_1998_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v_a_1991_);
v___x_2000_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1999_;
}
v_reusejp_1999_:
{
v_a_1990_ = v_tail_1994_;
v_a_1991_ = v___x_2000_;
goto _start;
}
}
}
else
{
lean_object* v___x_1992_; 
v___x_1992_ = l_List_reverse___redArg(v_a_1991_);
return v___x_1992_;
}
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4(void){
_start:
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; 
v___x_2010_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__1));
v___x_2011_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__3));
v___x_2012_ = l_Lean_Name_append(v___x_2011_, v___x_2010_);
return v___x_2012_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__6(void){
_start:
{
lean_object* v___x_2014_; lean_object* v___x_2015_; 
v___x_2014_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__5));
v___x_2015_ = l_Lean_stringToMessageData(v___x_2014_);
return v___x_2015_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_Omega_lookup___closed__8(void){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__7));
v___x_2018_ = l_Lean_stringToMessageData(v___x_2017_);
return v___x_2018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_Omega_lookup(lean_object* v_e_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, uint8_t v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_){
_start:
{
lean_object* v___x_2030_; lean_object* v___y_2031_; uint8_t v___y_2032_; 
v___x_2030_ = lean_st_ref_get(v_a_2021_);
{
struct lean_results_1 _res = l_Lean_Meta_Canonicalizer_canon(v_e_2019_, v_a_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_);
v___y_2031_ = _res.v0;
v___y_2032_ = _res.v1;
}
if (v___y_2032_ == 0)
{
lean_object* v___y_2034_; lean_object* v___y_2035_; lean_object* v___x_2043_; 
v___x_2043_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v___x_2030_, v___y_2031_);
lean_dec(v___x_2030_);
if (!lean_is_scalar(v___x_2043_))
{
lean_object* v_val_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; uint8_t v_tag_2091_; 
lean_dec(v___y_2031_);
v_val_2088_ = lean_ctor_get(v___x_2043_, 0);
lean_inc(v_val_2088_);
lean_dec_ref_known(v___x_2043_, 1);
v___x_2089_ = lean_box(0);
v___x_2090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2090_, 0, v_val_2088_);
lean_ctor_set(v___x_2090_, 1, v___x_2089_);
v_tag_2091_ = 0;
struct lean_results_1 _res = {v___x_2090_, v_tag_2091_};
return _res;
}
else
{
lean_object* v_toCold_2044_; lean_object* v_options_2045_; lean_object* v_inheritedTraceOptions_2046_; uint8_t v_hasTrace_2047_; lean_object* v___x_2048_; lean_object* v___y_2050_; lean_object* v___y_2051_; lean_object* v___y_2052_; uint8_t v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; 
v_toCold_2044_ = lean_ctor_get(v_a_2027_, 0);
v_options_2045_ = lean_ctor_get(v_toCold_2044_, 2);
v_inheritedTraceOptions_2046_ = lean_ctor_get(v_toCold_2044_, 11);
v_hasTrace_2047_ = lean_ctor_get_uint8(v_options_2045_, sizeof(void*)*1);
v___x_2048_ = ((lean_object*)(l_Lean_Elab_Tactic_Omega_lookup___closed__1));
if (v_hasTrace_2047_ == 0)
{
v___y_2050_ = v_a_2020_;
v___y_2051_ = v_a_2021_;
v___y_2052_ = v_a_2022_;
v___y_2053_ = v_a_2023_;
v___y_2054_ = v_a_2024_;
v___y_2055_ = v_a_2025_;
v___y_2056_ = v_a_2026_;
v___y_2057_ = v_a_2027_;
v___y_2058_ = v_a_2028_;
goto v___jp_2049_;
}
else
{
lean_object* v___x_2080_; uint8_t v___x_2081_; 
v___x_2080_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__4, &l_Lean_Elab_Tactic_Omega_lookup___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4);
v___x_2081_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2046_, v_options_2045_, v___x_2080_);
if (v___x_2081_ == 0)
{
v___y_2050_ = v_a_2020_;
v___y_2051_ = v_a_2021_;
v___y_2052_ = v_a_2022_;
v___y_2053_ = v_a_2023_;
v___y_2054_ = v_a_2024_;
v___y_2055_ = v_a_2025_;
v___y_2056_ = v_a_2026_;
v___y_2057_ = v_a_2027_;
v___y_2058_ = v_a_2028_;
goto v___jp_2049_;
}
else
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___y_2085_; uint8_t v___y_2086_; 
v___x_2082_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__8, &l_Lean_Elab_Tactic_Omega_lookup___closed__8_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__8);
lean_inc(v___y_2031_);
v___x_2083_ = l_Lean_MessageData_ofExpr(v___y_2031_);
v___x_2084_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2084_, 0, v___x_2082_);
lean_ctor_set(v___x_2084_, 1, v___x_2083_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v___x_2048_, v___x_2084_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_);
v___y_2085_ = _res.v0;
v___y_2086_ = _res.v1;
}
if (v___y_2086_ == 0)
{
lean_dec(v___y_2085_);
v___y_2050_ = v_a_2020_;
v___y_2051_ = v_a_2021_;
v___y_2052_ = v_a_2022_;
v___y_2053_ = v_a_2023_;
v___y_2054_ = v_a_2024_;
v___y_2055_ = v_a_2025_;
v___y_2056_ = v_a_2026_;
v___y_2057_ = v_a_2027_;
v___y_2058_ = v_a_2028_;
goto v___jp_2049_;
}
else
{
uint8_t v_tag_2087_; 
lean_dec(v___y_2031_);
v_tag_2087_ = 1;
struct lean_results_1 _res = {v___y_2085_, v_tag_2087_};
return _res;
}
}
}
v___jp_2049_:
{
lean_object* v___y_2059_; uint8_t v___y_2060_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_analyzeAtom___redArg(v___y_2031_, v___y_2052_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v___y_2059_ = _res.v0;
v___y_2060_ = _res.v1;
}
if (v___y_2060_ == 0)
{
lean_object* v_toCold_2061_; lean_object* v_options_2062_; uint8_t v_hasTrace_2063_; 
v_toCold_2061_ = lean_ctor_get(v___y_2057_, 0);
v_options_2062_ = lean_ctor_get(v_toCold_2061_, 2);
v_hasTrace_2063_ = lean_ctor_get_uint8(v_options_2062_, sizeof(void*)*1);
if (v_hasTrace_2063_ == 0)
{
v___y_2034_ = v___y_2059_;
v___y_2035_ = v___y_2051_;
goto v___jp_2033_;
}
else
{
lean_object* v_inheritedTraceOptions_2064_; lean_object* v___x_2065_; uint8_t v___x_2066_; 
v_inheritedTraceOptions_2064_ = lean_ctor_get(v_toCold_2061_, 11);
v___x_2065_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__4, &l_Lean_Elab_Tactic_Omega_lookup___closed__4_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__4);
v___x_2066_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2064_, v_options_2062_, v___x_2065_);
if (v___x_2066_ == 0)
{
v___y_2034_ = v___y_2059_;
v___y_2035_ = v___y_2051_;
goto v___jp_2033_;
}
else
{
uint8_t v___x_2067_; 
v___x_2067_ = l_List_isEmpty___redArg(v___y_2059_);
if (v___x_2067_ == 0)
{
lean_object* v___x_2068_; lean_object* v___y_2069_; uint8_t v___y_2070_; 
v___x_2068_ = lean_box(0);
lean_inc(v___y_2059_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v___y_2059_, v___x_2068_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
if (v___y_2070_ == 0)
{
lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___y_2075_; uint8_t v___y_2076_; 
v___x_2071_ = lean_obj_once(&l_Lean_Elab_Tactic_Omega_lookup___closed__6, &l_Lean_Elab_Tactic_Omega_lookup___closed__6_once, _init_l_Lean_Elab_Tactic_Omega_lookup___closed__6);
v___x_2072_ = l_List_mapTR_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__3(v___y_2069_, v___x_2068_);
v___x_2073_ = l_Lean_MessageData_ofList(v___x_2072_);
v___x_2074_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2071_);
lean_ctor_set(v___x_2074_, 1, v___x_2073_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v___x_2048_, v___x_2074_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_);
v___y_2075_ = _res.v0;
v___y_2076_ = _res.v1;
}
if (v___y_2076_ == 0)
{
lean_dec(v___y_2075_);
v___y_2034_ = v___y_2059_;
v___y_2035_ = v___y_2051_;
goto v___jp_2033_;
}
else
{
uint8_t v_tag_2077_; 
lean_dec(v___y_2059_);
lean_dec(v___y_2031_);
v_tag_2077_ = 1;
struct lean_results_1 _res = {v___y_2075_, v_tag_2077_};
return _res;
}
}
else
{
uint8_t v_tag_2078_; 
lean_dec(v___y_2059_);
lean_dec(v___y_2031_);
v_tag_2078_ = 1;
struct lean_results_1 _res = {v___y_2069_, v_tag_2078_};
return _res;
}
}
else
{
v___y_2034_ = v___y_2059_;
v___y_2035_ = v___y_2051_;
goto v___jp_2033_;
}
}
}
}
else
{
uint8_t v_tag_2079_; 
lean_dec(v___y_2031_);
v_tag_2079_ = 1;
struct lean_results_1 _res = {v___y_2059_, v_tag_2079_};
return _res;
}
}
}
v___jp_2033_:
{
lean_object* v___x_2036_; lean_object* v_size_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; uint8_t v_tag_2042_; 
v___x_2036_ = lean_st_ref_take(v___y_2035_);
v_size_2037_ = lean_ctor_get(v___x_2036_, 0);
lean_inc_n(v_size_2037_, 2);
v___x_2038_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(v___x_2036_, v___y_2031_, v_size_2037_);
v___x_2039_ = lean_st_ref_put(v___y_2035_, v___x_2038_);
v___x_2040_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2040_, 0, v___y_2034_);
v___x_2041_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2041_, 0, v_size_2037_);
lean_ctor_set(v___x_2041_, 1, v___x_2040_);
v_tag_2042_ = 0;
struct lean_results_1 _res = {v___x_2041_, v_tag_2042_};
return _res;
}
}
else
{
uint8_t v_tag_2092_; 
lean_dec(v___x_2030_);
v_tag_2092_ = 1;
struct lean_results_1 _res = {v___y_2031_, v_tag_2092_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_Omega_lookup___boxed(lean_object* v_e_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
uint8_t v_a_boxed_2104_; lean_object* v_res_2105_; 
v_a_boxed_2104_ = lean_unbox(v_a_2097_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_Omega_lookup(v_e_2093_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_boxed_2104_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
v_res_2105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2105_, 0, _res.v0);
}
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
lean_dec(v_a_2100_);
lean_dec_ref(v_a_2099_);
lean_dec(v_a_2098_);
lean_dec_ref(v_a_2096_);
lean_dec(v_a_2095_);
lean_dec(v_a_2094_);
return v_res_2105_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(lean_object* v_00_u03b2_2106_, lean_object* v_m_2107_, lean_object* v_a_2108_){
_start:
{
lean_object* v___x_2109_; 
v___x_2109_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___redArg(v_m_2107_, v_a_2108_);
return v___x_2109_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0___boxed(lean_object* v_00_u03b2_2110_, lean_object* v_m_2111_, lean_object* v_a_2112_){
_start:
{
lean_object* v_res_2113_; 
v_res_2113_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0(v_00_u03b2_2110_, v_m_2111_, v_a_2112_);
lean_dec_ref(v_a_2112_);
lean_dec_ref(v_m_2111_);
return v_res_2113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1(lean_object* v_00_u03b2_2114_, lean_object* v_m_2115_, lean_object* v_a_2116_, lean_object* v_b_2117_){
_start:
{
lean_object* v___x_2118_; 
v___x_2118_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1___redArg(v_m_2115_, v_a_2116_, v_b_2117_);
return v___x_2118_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(lean_object* v_x_2119_, lean_object* v_x_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, uint8_t v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_){
_start:
{
return l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___redArg(v_x_2119_, v_x_2120_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2___boxed(lean_object* v_x_2133_, lean_object* v_x_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
uint8_t v___y_31331__boxed_2145_; lean_object* v_res_2146_; 
v___y_31331__boxed_2145_ = lean_unbox(v___y_2138_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_Tactic_Omega_lookup_spec__2(v_x_2133_, v_x_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_31331__boxed_2145_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v_res_2146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2146_, 0, _res.v0);
}
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec(v___y_2141_);
lean_dec_ref(v___y_2140_);
lean_dec(v___y_2139_);
lean_dec_ref(v___y_2137_);
lean_dec(v___y_2136_);
lean_dec(v___y_2135_);
return v_res_2146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(lean_object* v_cls_2147_, lean_object* v_msg_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, uint8_t v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___redArg(v_cls_2147_, v_msg_2148_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4___boxed(lean_object* v_cls_2161_, lean_object* v_msg_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
uint8_t v___y_31371__boxed_2173_; lean_object* v_res_2174_; 
v___y_31371__boxed_2173_ = lean_unbox(v___y_2166_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_Tactic_Omega_lookup_spec__4(v_cls_2161_, v_msg_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_31371__boxed_2173_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_);
v_res_2174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2174_, 0, _res.v0);
}
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec(v___y_2163_);
return v_res_2174_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(lean_object* v_00_u03b2_2175_, lean_object* v_a_2176_, lean_object* v_x_2177_){
_start:
{
lean_object* v___x_2178_; 
v___x_2178_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___redArg(v_a_2176_, v_x_2177_);
return v___x_2178_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2179_, lean_object* v_a_2180_, lean_object* v_x_2181_){
_start:
{
lean_object* v_res_2182_; 
v_res_2182_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Tactic_Omega_lookup_spec__0_spec__0(v_00_u03b2_2179_, v_a_2180_, v_x_2181_);
lean_dec(v_x_2181_);
lean_dec_ref(v_a_2180_);
return v_res_2182_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(lean_object* v_00_u03b2_2183_, lean_object* v_a_2184_, lean_object* v_x_2185_){
_start:
{
uint8_t v___x_2186_; 
v___x_2186_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___redArg(v_a_2184_, v_x_2185_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2187_, lean_object* v_a_2188_, lean_object* v_x_2189_){
_start:
{
uint8_t v_res_2190_; lean_object* v_r_2191_; 
v_res_2190_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__2(v_00_u03b2_2187_, v_a_2188_, v_x_2189_);
lean_dec(v_x_2189_);
lean_dec_ref(v_a_2188_);
v_r_2191_ = lean_box(v_res_2190_);
return v_r_2191_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3(lean_object* v_00_u03b2_2192_, lean_object* v_data_2193_){
_start:
{
lean_object* v___x_2194_; 
v___x_2194_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3___redArg(v_data_2193_);
return v___x_2194_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4(lean_object* v_00_u03b2_2195_, lean_object* v_a_2196_, lean_object* v_b_2197_, lean_object* v_x_2198_){
_start:
{
lean_object* v___x_2199_; 
v___x_2199_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__4___redArg(v_a_2196_, v_b_2197_, v_x_2198_);
return v___x_2199_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_2200_, lean_object* v_i_2201_, lean_object* v_source_2202_, lean_object* v_target_2203_){
_start:
{
lean_object* v___x_2204_; 
v___x_2204_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4___redArg(v_i_2201_, v_source_2202_, v_target_2203_);
return v___x_2204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9(lean_object* v_00_u03b2_2205_, lean_object* v_x_2206_, lean_object* v_x_2207_){
_start:
{
lean_object* v___x_2208_; 
v___x_2208_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Tactic_Omega_lookup_spec__1_spec__3_spec__4_spec__9___redArg(v_x_2206_, v_x_2207_);
return v___x_2208_;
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
