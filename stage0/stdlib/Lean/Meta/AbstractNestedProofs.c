// Lean compiler output
// Module: Lean.Meta.AbstractNestedProofs
// Imports: public import Init.Grind.Util public import Lean.Meta.Closure public import Lean.Meta.Transform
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
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_PersistentArray_set___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_setType(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_setValue(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAtomic(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSorry(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_betaReduce(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_zetaReduce(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAuxTheorem(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAuxTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_withoutExporting___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__0(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_getLambdaBody(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_getLambdaBody___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0(uint8_t, uint8_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nestedProof"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(182, 140, 29, 19, 223, 104, 218, 25)}};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3_value;
static const lean_array_object l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8(lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2(lean_object*, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_visit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "abstract nested proofs"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__0 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0(size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_visit___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__2 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__2_value;
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_visit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PSigma"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__1 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__1_value;
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_visit___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__1_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_visit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(248, 249, 30, 71, 49, 108, 60, 175)}};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__3 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__3_value;
static const lean_string_object l_Lean_Meta_AbstractNestedProofs_visit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PProd"};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__4 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__4_value;
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_visit___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__4_value),LEAN_SCALAR_PTR_LITERAL(17, 14, 124, 134, 125, 191, 184, 142)}};
static const lean_ctor_object l_Lean_Meta_AbstractNestedProofs_visit___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 171, 224, 173, 195, 175, 128, 27)}};
static const lean_object* l_Lean_Meta_AbstractNestedProofs_visit___closed__5 = (const lean_object*)&l_Lean_Meta_AbstractNestedProofs_visit___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__4(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_abstractNestedProofs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_abstractNestedProofs___closed__0;
static lean_once_cell_t l_Lean_Meta_abstractNestedProofs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_abstractNestedProofs___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractNestedProofs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractNestedProofs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__0(lean_object* v_proof_1_, uint8_t v___x_2_, lean_object* v_inst_3_, uint8_t v_cache_4_, lean_object* v_type_5_){
_start:
{
uint8_t v___y_7_; 
if (v_cache_4_ == 0)
{
v___y_7_ = v_cache_4_;
goto v___jp_6_;
}
else
{
uint8_t v___x_13_; 
v___x_13_ = l_Lean_Expr_hasSorry(v_proof_1_);
if (v___x_13_ == 0)
{
v___y_7_ = v_cache_4_;
goto v___jp_6_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = 0;
v___y_7_ = v___x_14_;
goto v___jp_6_;
}
}
v___jp_6_:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_8_ = lean_box(0);
v___x_9_ = lean_box(v___x_2_);
v___x_10_ = lean_box(v___y_7_);
v___x_11_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxTheorem___boxed), 10, 5);
lean_closure_set(v___x_11_, 0, v_type_5_);
lean_closure_set(v___x_11_, 1, v_proof_1_);
lean_closure_set(v___x_11_, 2, v___x_9_);
lean_closure_set(v___x_11_, 3, v___x_8_);
lean_closure_set(v___x_11_, 4, v___x_10_);
v___x_12_ = lean_apply_2(v_inst_3_, lean_box(0), v___x_11_);
return v___x_12_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__0___boxed(lean_object* v_proof_15_, lean_object* v___x_16_, lean_object* v_inst_17_, lean_object* v_cache_18_, lean_object* v_type_19_){
_start:
{
uint8_t v___x_151__boxed_20_; uint8_t v_cache_boxed_21_; lean_object* v_res_22_; 
v___x_151__boxed_20_ = lean_unbox(v___x_16_);
v_cache_boxed_21_ = lean_unbox(v_cache_18_);
v_res_22_ = l_Lean_Meta_abstractProof___redArg___lam__0(v_proof_15_, v___x_151__boxed_20_, v_inst_17_, v_cache_boxed_21_, v_type_19_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__1(lean_object* v_postprocessType_23_, lean_object* v_toBind_24_, lean_object* v___f_25_, lean_object* v_type_26_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_apply_1(v_postprocessType_23_, v_type_26_);
v___x_28_ = lean_apply_4(v_toBind_24_, lean_box(0), lean_box(0), v___x_27_, v___f_25_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__2(uint8_t v___x_29_, lean_object* v_inst_30_, lean_object* v_toBind_31_, lean_object* v___f_32_, lean_object* v_type_33_){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_34_ = lean_box(v___x_29_);
v___x_35_ = lean_box(v___x_29_);
v___x_36_ = lean_box(v___x_29_);
v___x_37_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___boxed), 9, 4);
lean_closure_set(v___x_37_, 0, v_type_33_);
lean_closure_set(v___x_37_, 1, v___x_34_);
lean_closure_set(v___x_37_, 2, v___x_35_);
lean_closure_set(v___x_37_, 3, v___x_36_);
v___x_38_ = lean_apply_2(v_inst_30_, lean_box(0), v___x_37_);
v___x_39_ = lean_apply_4(v_toBind_31_, lean_box(0), lean_box(0), v___x_38_, v___f_32_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__2___boxed(lean_object* v___x_40_, lean_object* v_inst_41_, lean_object* v_toBind_42_, lean_object* v___f_43_, lean_object* v_type_44_){
_start:
{
uint8_t v___x_181__boxed_45_; lean_object* v_res_46_; 
v___x_181__boxed_45_ = lean_unbox(v___x_40_);
v_res_46_ = l_Lean_Meta_abstractProof___redArg___lam__2(v___x_181__boxed_45_, v_inst_41_, v_toBind_42_, v___f_43_, v_type_44_);
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___redArg___lam__3(lean_object* v_type_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
return l_Lean_Core_betaReduce(v_type_47_, v___y_50_, v___y_51_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__3___boxed(lean_object* v_type_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_Lean_Meta_abstractProof___redArg___lam__3(v_type_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___lam__4(lean_object* v_inst_62_, lean_object* v_toBind_63_, lean_object* v___f_64_, lean_object* v_type_65_){
_start:
{
lean_object* v___f_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___f_66_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___redArg___lam__3___boxed), 6, 1);
lean_closure_set(v___f_66_, 0, v_type_65_);
v___x_67_ = lean_apply_2(v_inst_62_, lean_box(0), v___f_66_);
v___x_68_ = lean_apply_4(v_toBind_63_, lean_box(0), lean_box(0), v___x_67_, v___f_64_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg(lean_object* v_inst_69_, lean_object* v_inst_70_, lean_object* v_inst_71_, lean_object* v_inst_72_, lean_object* v_proof_73_, uint8_t v_cache_74_, lean_object* v_postprocessType_75_){
_start:
{
lean_object* v_toBind_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___f_82_; lean_object* v___f_83_; lean_object* v___x_84_; lean_object* v___f_85_; lean_object* v___f_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v_toBind_76_ = lean_ctor_get(v_inst_69_, 1);
lean_inc_n(v_toBind_76_, 4);
lean_inc_ref(v_proof_73_);
v___x_77_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_77_, 0, v_proof_73_);
lean_inc_n(v_inst_70_, 3);
v___x_78_ = lean_apply_2(v_inst_70_, lean_box(0), v___x_77_);
v___x_79_ = 1;
v___x_80_ = lean_box(v___x_79_);
v___x_81_ = lean_box(v_cache_74_);
v___f_82_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_82_, 0, v_proof_73_);
lean_closure_set(v___f_82_, 1, v___x_80_);
lean_closure_set(v___f_82_, 2, v_inst_70_);
lean_closure_set(v___f_82_, 3, v___x_81_);
v___f_83_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___redArg___lam__1), 4, 3);
lean_closure_set(v___f_83_, 0, v_postprocessType_75_);
lean_closure_set(v___f_83_, 1, v_toBind_76_);
lean_closure_set(v___f_83_, 2, v___f_82_);
v___x_84_ = lean_box(v___x_79_);
v___f_85_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_85_, 0, v___x_84_);
lean_closure_set(v___f_85_, 1, v_inst_70_);
lean_closure_set(v___f_85_, 2, v_toBind_76_);
lean_closure_set(v___f_85_, 3, v___f_83_);
v___f_86_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___redArg___lam__4), 4, 3);
lean_closure_set(v___f_86_, 0, v_inst_70_);
lean_closure_set(v___f_86_, 1, v_toBind_76_);
lean_closure_set(v___f_86_, 2, v___f_85_);
v___x_87_ = l_Lean_withoutExporting___redArg(v_inst_69_, v_inst_71_, v_inst_72_, v___x_78_, v___x_79_);
v___x_88_ = lean_apply_4(v_toBind_76_, lean_box(0), lean_box(0), v___x_87_, v___f_86_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___redArg___boxed(lean_object* v_inst_89_, lean_object* v_inst_90_, lean_object* v_inst_91_, lean_object* v_inst_92_, lean_object* v_proof_93_, lean_object* v_cache_94_, lean_object* v_postprocessType_95_){
_start:
{
uint8_t v_cache_boxed_96_; lean_object* v_res_97_; 
v_cache_boxed_96_ = lean_unbox(v_cache_94_);
v_res_97_ = l_Lean_Meta_abstractProof___redArg(v_inst_89_, v_inst_90_, v_inst_91_, v_inst_92_, v_proof_93_, v_cache_boxed_96_, v_postprocessType_95_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof(lean_object* v_m_98_, lean_object* v_inst_99_, lean_object* v_inst_100_, lean_object* v_inst_101_, lean_object* v_inst_102_, lean_object* v_inst_103_, lean_object* v_proof_104_, uint8_t v_cache_105_, lean_object* v_postprocessType_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Lean_Meta_abstractProof___redArg(v_inst_99_, v_inst_100_, v_inst_101_, v_inst_103_, v_proof_104_, v_cache_105_, v_postprocessType_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___boxed(lean_object* v_m_108_, lean_object* v_inst_109_, lean_object* v_inst_110_, lean_object* v_inst_111_, lean_object* v_inst_112_, lean_object* v_inst_113_, lean_object* v_proof_114_, lean_object* v_cache_115_, lean_object* v_postprocessType_116_){
_start:
{
uint8_t v_cache_boxed_117_; lean_object* v_res_118_; 
v_cache_boxed_117_ = lean_unbox(v_cache_115_);
v_res_118_ = l_Lean_Meta_abstractProof(v_m_108_, v_inst_109_, v_inst_110_, v_inst_111_, v_inst_112_, v_inst_113_, v_proof_114_, v_cache_boxed_117_, v_postprocessType_116_);
lean_dec_ref(v_inst_112_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_getLambdaBody(lean_object* v_e_119_){
_start:
{
if (lean_ptr_tag(v_e_119_) == 6)
{
lean_object* v_body_120_; 
v_body_120_ = lean_ctor_get(v_e_119_, 2);
v_e_119_ = v_body_120_;
goto _start;
}
else
{
lean_inc_ref(v_e_119_);
return v_e_119_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_getLambdaBody___boxed(lean_object* v_e_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Meta_AbstractNestedProofs_getLambdaBody(v_e_122_);
lean_dec_ref(v_e_122_);
return v_res_123_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0(uint8_t v_a_124_, uint8_t v___x_125_, lean_object* v_as_126_, size_t v_i_127_, size_t v_stop_128_){
_start:
{
uint8_t v___x_129_; 
v___x_129_ = lean_usize_dec_eq(v_i_127_, v_stop_128_);
if (v___x_129_ == 0)
{
uint8_t v___x_130_; uint8_t v___y_132_; lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_130_ = 1;
v___x_136_ = lean_array_uget_borrowed(v_as_126_, v_i_127_);
v___x_137_ = l_Lean_Expr_isAtomic(v___x_136_);
if (v___x_137_ == 0)
{
v___y_132_ = v_a_124_;
goto v___jp_131_;
}
else
{
v___y_132_ = v___x_125_;
goto v___jp_131_;
}
v___jp_131_:
{
if (v___y_132_ == 0)
{
size_t v___x_133_; size_t v___x_134_; 
v___x_133_ = ((size_t)1ULL);
v___x_134_ = lean_usize_add(v_i_127_, v___x_133_);
v_i_127_ = v___x_134_;
goto _start;
}
else
{
return v___x_130_;
}
}
}
else
{
uint8_t v___x_138_; 
v___x_138_ = 0;
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0___boxed(lean_object* v_a_139_, lean_object* v___x_140_, lean_object* v_as_141_, lean_object* v_i_142_, lean_object* v_stop_143_){
_start:
{
uint8_t v_a_3886__boxed_144_; uint8_t v___x_3887__boxed_145_; size_t v_i_boxed_146_; size_t v_stop_boxed_147_; uint8_t v_res_148_; lean_object* v_r_149_; 
v_a_3886__boxed_144_ = lean_unbox(v_a_139_);
v___x_3887__boxed_145_ = lean_unbox(v___x_140_);
v_i_boxed_146_ = lean_unbox_usize(v_i_142_);
lean_dec(v_i_142_);
v_stop_boxed_147_ = lean_unbox_usize(v_stop_143_);
lean_dec(v_stop_143_);
v_res_148_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0(v_a_3886__boxed_144_, v___x_3887__boxed_145_, v_as_141_, v_i_boxed_146_, v_stop_boxed_147_);
lean_dec_ref(v_as_141_);
v_r_149_ = lean_box(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0(lean_object* v_e_159_, lean_object* v_env_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v___y_166_; uint8_t v___y_167_; 
lean_inc_ref(v_e_159_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_159_, v___y_161_, v___y_162_, v___y_163_, v___y_164_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
uint8_t v___x_168_; 
v___x_168_ = lean_unbox(v___y_166_);
if (v___x_168_ == 0)
{
lean_dec_ref(v_e_159_);
struct lean_results_1 _res = {v___y_166_, v___y_167_};
return _res;
}
else
{
lean_object* v___x_169_; uint8_t v___x_170_; lean_object* v___y_172_; lean_object* v_f_187_; lean_object* v_args_188_; 
v___x_169_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__3));
v___x_170_ = l_Lean_Expr_isAppOf(v_e_159_, v___x_169_);
if (v___x_170_ == 0)
{
lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v___x_197_; 
v___x_195_ = l_Lean_Meta_AbstractNestedProofs_getLambdaBody(v_e_159_);
lean_dec_ref(v_e_159_);
v___x_196_ = l_Lean_Expr_getAppFn(v___x_195_);
v___x_197_ = l_Lean_Expr_isApp(v___x_195_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_dec_ref(v___x_195_);
v___x_198_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4));
v_f_187_ = v___x_196_;
v_args_188_ = v___x_198_;
goto v___jp_186_;
}
else
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = l_Lean_Expr_getAppNumArgs(v___x_195_);
v___x_200_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_199_, v___x_195_);
lean_dec_ref(v___x_195_);
lean_dec(v___x_199_);
v_f_187_ = v___x_196_;
v_args_188_ = v___x_200_;
goto v___jp_186_;
}
}
else
{
uint8_t v___x_201_; uint8_t v_tag_202_; lean_object* v___x_203_; 
lean_dec(v___y_166_);
lean_dec_ref(v_e_159_);
v___x_201_ = 0;
v_tag_202_ = 0;
v___x_203_ = lean_box(v___x_201_);
struct lean_results_1 _res = {v___x_203_, v_tag_202_};
return _res;
}
v___jp_171_:
{
lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = lean_array_get_size(v___y_172_);
v___x_175_ = lean_nat_dec_lt(v___x_173_, v___x_174_);
if (v___x_175_ == 0)
{
uint8_t v_tag_176_; lean_object* v___x_177_; 
lean_dec_ref(v___y_172_);
lean_dec(v___y_166_);
v_tag_176_ = 0;
v___x_177_ = lean_box(v___x_175_);
struct lean_results_1 _res = {v___x_177_, v_tag_176_};
return _res;
}
else
{
if (v___x_175_ == 0)
{
uint8_t v_tag_178_; lean_object* v___x_179_; 
lean_dec_ref(v___y_172_);
lean_dec(v___y_166_);
v_tag_178_ = 0;
v___x_179_ = lean_box(v___x_175_);
struct lean_results_1 _res = {v___x_179_, v_tag_178_};
return _res;
}
else
{
size_t v___x_180_; size_t v___x_181_; uint8_t v___x_182_; uint8_t v___x_183_; uint8_t v_tag_184_; lean_object* v___x_185_; 
v___x_180_ = ((size_t)0ULL);
v___x_181_ = lean_usize_of_nat(v___x_174_);
v___x_182_ = lean_unbox(v___y_166_);
lean_dec(v___y_166_);
v___x_183_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__0(v___x_182_, v___x_170_, v___y_172_, v___x_180_, v___x_181_);
lean_dec_ref(v___y_172_);
v_tag_184_ = 0;
v___x_185_ = lean_box(v___x_183_);
struct lean_results_1 _res = {v___x_185_, v_tag_184_};
return _res;
}
}
}
v___jp_186_:
{
uint8_t v___x_189_; 
v___x_189_ = l_Lean_Expr_isAtomic(v_f_187_);
if (v___x_189_ == 0)
{
uint8_t v_tag_190_; 
lean_dec_ref(v_args_188_);
lean_dec_ref(v_f_187_);
v_tag_190_ = 0;
struct lean_results_1 _res = {v___y_166_, v_tag_190_};
return _res;
}
else
{
if (lean_ptr_tag(v_f_187_) == 4)
{
lean_object* v_declName_191_; uint8_t v___x_192_; uint8_t v___x_193_; 
v_declName_191_ = lean_ctor_get(v_f_187_, 0);
lean_inc(v_declName_191_);
lean_dec_ref_known(v_f_187_, 2);
v___x_192_ = lean_unbox(v___y_166_);
v___x_193_ = l_Lean_Environment_contains(v_env_160_, v_declName_191_, v___x_192_);
lean_dec(v_declName_191_);
if (v___x_193_ == 0)
{
uint8_t v_tag_194_; 
lean_dec_ref(v_args_188_);
v_tag_194_ = 0;
struct lean_results_1 _res = {v___y_166_, v_tag_194_};
return _res;
}
else
{
v___y_172_ = v_args_188_;
goto v___jp_171_;
}
}
else
{
lean_dec_ref(v_f_187_);
v___y_172_ = v_args_188_;
goto v___jp_171_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_159_);
struct lean_results_1 _res = {v___y_166_, v___y_167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___boxed(lean_object* v_e_204_, lean_object* v_env_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
lean_object* v_res_211_; 
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0(v_e_204_, v_env_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_);
v_res_211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_211_, 0, _res.v0);
}
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec_ref(v_env_205_);
return v_res_211_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_212_; 
v___x_212_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_212_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg(){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__1);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v___dummy_217_){
_start:
{
lean_object* v_res_218_; 
v_res_218_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg();
return v_res_218_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(lean_object* v___y_219_, uint8_t v_isExporting_220_, lean_object* v___x_221_, lean_object* v___y_222_, lean_object* v___x_223_, lean_object* v_a_x3f_224_){
_start:
{
lean_object* v___x_226_; lean_object* v_env_227_; lean_object* v_nextMacroScope_228_; lean_object* v_ngen_229_; lean_object* v_auxDeclNGen_230_; lean_object* v_traceState_231_; lean_object* v_recordedDeps_232_; lean_object* v_messages_233_; lean_object* v_infoState_234_; lean_object* v_snapshotTasks_235_; lean_object* v___x_237_; uint8_t v_isShared_238_; uint8_t v_isSharedCheck_260_; 
v___x_226_ = lean_st_ref_take(v___y_219_);
v_env_227_ = lean_ctor_get(v___x_226_, 0);
v_nextMacroScope_228_ = lean_ctor_get(v___x_226_, 1);
v_ngen_229_ = lean_ctor_get(v___x_226_, 2);
v_auxDeclNGen_230_ = lean_ctor_get(v___x_226_, 3);
v_traceState_231_ = lean_ctor_get(v___x_226_, 4);
v_recordedDeps_232_ = lean_ctor_get(v___x_226_, 6);
v_messages_233_ = lean_ctor_get(v___x_226_, 7);
v_infoState_234_ = lean_ctor_get(v___x_226_, 8);
v_snapshotTasks_235_ = lean_ctor_get(v___x_226_, 9);
v_isSharedCheck_260_ = !lean_is_exclusive(v___x_226_);
if (v_isSharedCheck_260_ == 0)
{
lean_object* v_unused_261_; 
v_unused_261_ = lean_ctor_get(v___x_226_, 5);
lean_dec(v_unused_261_);
v___x_237_ = v___x_226_;
v_isShared_238_ = v_isSharedCheck_260_;
goto v_resetjp_236_;
}
else
{
lean_inc(v_snapshotTasks_235_);
lean_inc(v_infoState_234_);
lean_inc(v_messages_233_);
lean_inc(v_recordedDeps_232_);
lean_inc(v_traceState_231_);
lean_inc(v_auxDeclNGen_230_);
lean_inc(v_ngen_229_);
lean_inc(v_nextMacroScope_228_);
lean_inc(v_env_227_);
lean_dec(v___x_226_);
v___x_237_ = lean_box(0);
v_isShared_238_ = v_isSharedCheck_260_;
goto v_resetjp_236_;
}
v_resetjp_236_:
{
lean_object* v___x_239_; lean_object* v___x_241_; 
v___x_239_ = l_Lean_Environment_setExporting(v_env_227_, v_isExporting_220_);
if (v_isShared_238_ == 0)
{
lean_ctor_set(v___x_237_, 5, v___x_221_);
lean_ctor_set(v___x_237_, 0, v___x_239_);
v___x_241_ = v___x_237_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v_nextMacroScope_228_);
lean_ctor_set(v_reuseFailAlloc_259_, 2, v_ngen_229_);
lean_ctor_set(v_reuseFailAlloc_259_, 3, v_auxDeclNGen_230_);
lean_ctor_set(v_reuseFailAlloc_259_, 4, v_traceState_231_);
lean_ctor_set(v_reuseFailAlloc_259_, 5, v___x_221_);
lean_ctor_set(v_reuseFailAlloc_259_, 6, v_recordedDeps_232_);
lean_ctor_set(v_reuseFailAlloc_259_, 7, v_messages_233_);
lean_ctor_set(v_reuseFailAlloc_259_, 8, v_infoState_234_);
lean_ctor_set(v_reuseFailAlloc_259_, 9, v_snapshotTasks_235_);
v___x_241_ = v_reuseFailAlloc_259_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v_mctx_244_; lean_object* v_zetaDeltaFVarIds_245_; lean_object* v_postponed_246_; lean_object* v_diag_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_257_; 
v___x_242_ = lean_st_ref_put(v___y_219_, v___x_241_);
v___x_243_ = lean_st_ref_take(v___y_222_);
v_mctx_244_ = lean_ctor_get(v___x_243_, 0);
v_zetaDeltaFVarIds_245_ = lean_ctor_get(v___x_243_, 2);
v_postponed_246_ = lean_ctor_get(v___x_243_, 3);
v_diag_247_ = lean_ctor_get(v___x_243_, 4);
v_isSharedCheck_257_ = !lean_is_exclusive(v___x_243_);
if (v_isSharedCheck_257_ == 0)
{
lean_object* v_unused_258_; 
v_unused_258_ = lean_ctor_get(v___x_243_, 1);
lean_dec(v_unused_258_);
v___x_249_ = v___x_243_;
v_isShared_250_ = v_isSharedCheck_257_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_diag_247_);
lean_inc(v_postponed_246_);
lean_inc(v_zetaDeltaFVarIds_245_);
lean_inc(v_mctx_244_);
lean_dec(v___x_243_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_257_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_253_; 
v___x_251_ = lean_box(0);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v___x_223_);
v___x_253_ = v___x_249_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_mctx_244_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v___x_223_);
lean_ctor_set(v_reuseFailAlloc_256_, 2, v_zetaDeltaFVarIds_245_);
lean_ctor_set(v_reuseFailAlloc_256_, 3, v_postponed_246_);
lean_ctor_set(v_reuseFailAlloc_256_, 4, v_diag_247_);
v___x_253_ = v_reuseFailAlloc_256_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
lean_object* v___x_254_; uint8_t v_tag_255_; 
v___x_254_ = lean_st_ref_put(v___y_222_, v___x_253_);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_251_, v_tag_255_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0___boxed(lean_object* v___y_262_, lean_object* v_isExporting_263_, lean_object* v___x_264_, lean_object* v___y_265_, lean_object* v___x_266_, lean_object* v_a_x3f_267_, lean_object* v___y_268_){
_start:
{
uint8_t v_isExporting_boxed_269_; lean_object* v_res_270_; 
v_isExporting_boxed_269_ = lean_unbox(v_isExporting_263_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(v___y_262_, v_isExporting_boxed_269_, v___x_264_, v___y_265_, v___x_266_, v_a_x3f_267_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v_a_x3f_267_);
lean_dec(v___y_265_);
lean_dec(v___y_262_);
return v_res_270_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_271_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_272_, 0, v___x_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___closed__0);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg();
return v_res_276_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_277_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_278_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
return v___x_278_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
return v___x_280_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3___redArg();
return v___x_281_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; 
v___x_282_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0);
v___x_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
lean_ctor_set(v___x_283_, 1, v___x_282_);
return v___x_283_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0);
v___x_286_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
lean_ctor_set(v___x_286_, 1, v___x_285_);
lean_ctor_set(v___x_286_, 2, v___x_284_);
return v___x_286_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3___redArg();
return v___x_287_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_288_; lean_object* v___x_289_; 
v___x_288_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5);
v___x_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_289_, 0, v___x_288_);
lean_ctor_set(v___x_289_, 1, v___x_288_);
return v___x_289_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7(void){
_start:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_290_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5);
v___x_291_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__6);
v___x_292_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__4);
v___x_293_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__3);
v___x_294_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__0);
v___x_295_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2);
v___x_296_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v___x_294_);
lean_ctor_set(v___x_296_, 2, v___x_293_);
lean_ctor_set(v___x_296_, 3, v___x_294_);
lean_ctor_set(v___x_296_, 4, v___x_294_);
lean_ctor_set(v___x_296_, 5, v___x_294_);
lean_ctor_set(v___x_296_, 6, v___x_292_);
lean_ctor_set(v___x_296_, 7, v___x_291_);
lean_ctor_set(v___x_296_, 8, v___x_290_);
return v___x_296_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg(lean_object* v_x_297_, uint8_t v_isExporting_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v___x_304_; lean_object* v_env_305_; lean_object* v___x_306_; uint8_t v_isModule_307_; 
v___x_304_ = lean_st_ref_get(v___y_302_);
v_env_305_ = lean_ctor_get(v___x_304_, 0);
lean_inc_ref(v_env_305_);
lean_dec(v___x_304_);
v___x_306_ = l_Lean_Environment_header(v_env_305_);
v_isModule_307_ = lean_ctor_get_uint8(v___x_306_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_306_);
if (v_isModule_307_ == 0)
{
lean_object* v___x_308_; 
lean_dec_ref(v_env_305_);
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
lean_inc_ref(v___y_299_);
v___x_308_ = lean_apply_5(v_x_297_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_308_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_308_);
lean_dec_ref(v___x_308_);
return _res;
}
else
{
uint8_t v_isExporting_309_; 
v_isExporting_309_ = lean_ctor_get_uint8(v_env_305_, sizeof(void*)*13);
lean_dec_ref(v_env_305_);
if (v_isExporting_298_ == 0)
{
if (v_isExporting_309_ == 0)
{
lean_object* v___x_364_; 
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
lean_inc_ref(v___y_299_);
v___x_364_ = lean_apply_5(v_x_297_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_364_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_364_);
lean_dec_ref(v___x_364_);
return _res;
}
else
{
goto v___jp_310_;
}
}
else
{
if (v_isExporting_309_ == 0)
{
goto v___jp_310_;
}
else
{
lean_object* v___x_365_; 
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
lean_inc_ref(v___y_299_);
v___x_365_ = lean_apply_5(v_x_297_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_365_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_365_);
lean_dec_ref(v___x_365_);
return _res;
}
}
v___jp_310_:
{
lean_object* v___x_311_; lean_object* v_env_312_; lean_object* v_nextMacroScope_313_; lean_object* v_ngen_314_; lean_object* v_auxDeclNGen_315_; lean_object* v_traceState_316_; lean_object* v_recordedDeps_317_; lean_object* v_messages_318_; lean_object* v_infoState_319_; lean_object* v_snapshotTasks_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_362_; 
v___x_311_ = lean_st_ref_take(v___y_302_);
v_env_312_ = lean_ctor_get(v___x_311_, 0);
v_nextMacroScope_313_ = lean_ctor_get(v___x_311_, 1);
v_ngen_314_ = lean_ctor_get(v___x_311_, 2);
v_auxDeclNGen_315_ = lean_ctor_get(v___x_311_, 3);
v_traceState_316_ = lean_ctor_get(v___x_311_, 4);
v_recordedDeps_317_ = lean_ctor_get(v___x_311_, 6);
v_messages_318_ = lean_ctor_get(v___x_311_, 7);
v_infoState_319_ = lean_ctor_get(v___x_311_, 8);
v_snapshotTasks_320_ = lean_ctor_get(v___x_311_, 9);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_311_);
if (v_isSharedCheck_362_ == 0)
{
lean_object* v_unused_363_; 
v_unused_363_ = lean_ctor_get(v___x_311_, 5);
lean_dec(v_unused_363_);
v___x_322_ = v___x_311_;
v_isShared_323_ = v_isSharedCheck_362_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_snapshotTasks_320_);
lean_inc(v_infoState_319_);
lean_inc(v_messages_318_);
lean_inc(v_recordedDeps_317_);
lean_inc(v_traceState_316_);
lean_inc(v_auxDeclNGen_315_);
lean_inc(v_ngen_314_);
lean_inc(v_nextMacroScope_313_);
lean_inc(v_env_312_);
lean_dec(v___x_311_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_362_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_327_; 
v___x_324_ = l_Lean_Environment_setExporting(v_env_312_, v_isExporting_298_);
v___x_325_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1);
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 5, v___x_325_);
lean_ctor_set(v___x_322_, 0, v___x_324_);
v___x_327_ = v___x_322_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_324_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_nextMacroScope_313_);
lean_ctor_set(v_reuseFailAlloc_361_, 2, v_ngen_314_);
lean_ctor_set(v_reuseFailAlloc_361_, 3, v_auxDeclNGen_315_);
lean_ctor_set(v_reuseFailAlloc_361_, 4, v_traceState_316_);
lean_ctor_set(v_reuseFailAlloc_361_, 5, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_361_, 6, v_recordedDeps_317_);
lean_ctor_set(v_reuseFailAlloc_361_, 7, v_messages_318_);
lean_ctor_set(v_reuseFailAlloc_361_, 8, v_infoState_319_);
lean_ctor_set(v_reuseFailAlloc_361_, 9, v_snapshotTasks_320_);
v___x_327_ = v_reuseFailAlloc_361_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v_mctx_330_; lean_object* v_zetaDeltaFVarIds_331_; lean_object* v_postponed_332_; lean_object* v_diag_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_359_; 
v___x_328_ = lean_st_ref_put(v___y_302_, v___x_327_);
v___x_329_ = lean_st_ref_take(v___y_300_);
v_mctx_330_ = lean_ctor_get(v___x_329_, 0);
v_zetaDeltaFVarIds_331_ = lean_ctor_get(v___x_329_, 2);
v_postponed_332_ = lean_ctor_get(v___x_329_, 3);
v_diag_333_ = lean_ctor_get(v___x_329_, 4);
v_isSharedCheck_359_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_359_ == 0)
{
lean_object* v_unused_360_; 
v_unused_360_ = lean_ctor_get(v___x_329_, 1);
lean_dec(v_unused_360_);
v___x_335_ = v___x_329_;
v_isShared_336_ = v_isSharedCheck_359_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_diag_333_);
lean_inc(v_postponed_332_);
lean_inc(v_zetaDeltaFVarIds_331_);
lean_inc(v_mctx_330_);
lean_dec(v___x_329_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_359_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_337_; lean_object* v___x_339_; 
v___x_337_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 1, v___x_337_);
v___x_339_ = v___x_335_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v_mctx_330_);
lean_ctor_set(v_reuseFailAlloc_358_, 1, v___x_337_);
lean_ctor_set(v_reuseFailAlloc_358_, 2, v_zetaDeltaFVarIds_331_);
lean_ctor_set(v_reuseFailAlloc_358_, 3, v_postponed_332_);
lean_ctor_set(v_reuseFailAlloc_358_, 4, v_diag_333_);
v___x_339_ = v_reuseFailAlloc_358_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_340_; lean_object* v_r_341_; 
v___x_340_ = lean_st_ref_put(v___y_300_, v___x_339_);
lean_inc(v___y_302_);
lean_inc_ref(v___y_301_);
lean_inc(v___y_300_);
lean_inc_ref(v___y_299_);
v_r_341_ = lean_apply_5(v_x_297_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, lean_box(0));
if (lean_ptr_tag(v_r_341_) == 0)
{
lean_object* v_a_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_352_; 
v_a_342_ = lean_ctor_get(v_r_341_, 0);
v_isSharedCheck_352_ = !lean_is_exclusive(v_r_341_);
if (v_isSharedCheck_352_ == 0)
{
v___x_344_ = v_r_341_;
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_a_342_);
lean_dec(v_r_341_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
lean_inc(v_a_342_);
if (v_isShared_345_ == 0)
{
lean_ctor_set_tag(v___x_344_, 1);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v_a_342_);
v___x_347_ = v_reuseFailAlloc_351_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___y_348_; uint8_t v___y_349_; uint8_t v_tag_350_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(v___y_302_, v_isExporting_309_, v___x_325_, v___y_300_, v___x_337_, v___x_347_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
lean_dec_ref(v___x_347_);
lean_dec(v___y_348_);
v_tag_350_ = 0;
struct lean_results_1 _res = {v_a_342_, v_tag_350_};
return _res;
}
}
}
else
{
lean_object* v_a_353_; lean_object* v___x_354_; lean_object* v___y_355_; uint8_t v___y_356_; uint8_t v_tag_357_; 
v_a_353_ = lean_ctor_get(v_r_341_, 0);
lean_inc(v_a_353_);
lean_dec_ref_known(v_r_341_, 1);
v___x_354_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(v___y_302_, v_isExporting_309_, v___x_325_, v___y_300_, v___x_337_, v___x_354_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
lean_dec(v___y_355_);
v_tag_357_ = 1;
struct lean_results_1 _res = {v_a_353_, v_tag_357_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___boxed(lean_object* v_x_366_, lean_object* v_isExporting_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
uint8_t v_isExporting_boxed_373_; lean_object* v_res_374_; 
v_isExporting_boxed_373_ = lean_unbox(v_isExporting_367_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg(v_x_366_, v_isExporting_boxed_373_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
return v_res_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg(lean_object* v_x_375_, uint8_t v_when_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
if (v_when_376_ == 0)
{
lean_object* v___x_382_; 
lean_inc(v___y_380_);
lean_inc_ref(v___y_379_);
lean_inc(v___y_378_);
lean_inc_ref(v___y_377_);
v___x_382_ = lean_apply_5(v_x_375_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_382_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_382_);
lean_dec_ref(v___x_382_);
return _res;
}
else
{
uint8_t v___x_383_; 
v___x_383_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg(v_x_375_, v___x_383_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg___boxed(lean_object* v_x_386_, lean_object* v_when_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
uint8_t v_when_boxed_393_; lean_object* v_res_394_; 
v_when_boxed_393_ = lean_unbox(v_when_387_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg(v_x_386_, v_when_boxed_393_, v___y_388_, v___y_389_, v___y_390_, v___y_391_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof(lean_object* v_e_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v___x_401_; lean_object* v_env_402_; lean_object* v___f_403_; uint8_t v___x_404_; 
v___x_401_ = lean_st_ref_get(v_a_399_);
v_env_402_ = lean_ctor_get(v___x_401_, 0);
lean_inc_ref(v_env_402_);
lean_dec(v___x_401_);
v___f_403_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___boxed), 7, 2);
lean_closure_set(v___f_403_, 0, v_e_395_);
lean_closure_set(v___f_403_, 1, v_env_402_);
v___x_404_ = 1;
return l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg(v___f_403_, v___x_404_, v_a_396_, v_a_397_, v_a_398_, v_a_399_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___boxed(lean_object* v_e_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof(v_e_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v_a_411_);
lean_dec_ref(v_a_410_);
lean_dec(v_a_409_);
lean_dec_ref(v_a_408_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1(lean_object* v_00_u03b1_414_, lean_object* v_x_415_, uint8_t v_when_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___redArg(v_x_415_, v_when_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1___boxed(lean_object* v_00_u03b1_424_, lean_object* v_x_425_, lean_object* v_when_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
uint8_t v_when_boxed_432_; lean_object* v_res_433_; 
v_when_boxed_432_ = lean_unbox(v_when_426_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1(v_00_u03b1_424_, v_x_425_, v_when_boxed_432_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v_res_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_433_, 0, _res.v0);
}
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
lean_dec_ref(v___y_427_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_434_){
_start:
{
lean_object* v___x_435_; 
v___x_435_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__5);
return v___x_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1(lean_object* v_00_u03b1_436_, lean_object* v_x_437_, uint8_t v_isExporting_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg(v_x_437_, v_isExporting_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___boxed(lean_object* v_00_u03b1_446_, lean_object* v_x_447_, lean_object* v_isExporting_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
uint8_t v_isExporting_boxed_454_; lean_object* v_res_455_; 
v_isExporting_boxed_454_ = lean_unbox(v_isExporting_448_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1(v_00_u03b1_446_, v_x_447_, v_isExporting_boxed_454_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
v_res_455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_455_, 0, _res.v0);
}
lean_dec(v___y_452_);
lean_dec_ref(v___y_451_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2___redArg(){
_start:
{
lean_object* v___x_459_; 
v___x_459_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v___dummy_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2___redArg();
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__2);
return v___x_463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0(lean_object* v_x_464_, uint8_t v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_box(v___y_465_);
lean_inc(v___y_466_);
v___x_473_ = lean_apply_7(v_x_464_, v___x_472_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_473_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_473_);
lean_dec_ref(v___x_473_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0___boxed(lean_object* v_x_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
uint8_t v___y_25499__boxed_482_; lean_object* v_res_483_; 
v___y_25499__boxed_482_ = lean_unbox(v___y_475_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0(v_x_474_, v___y_25499__boxed_482_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
v_res_483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_483_, 0, _res.v0);
}
lean_dec(v___y_476_);
return v_res_483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg(lean_object* v_lctx_484_, lean_object* v_localInsts_485_, lean_object* v_x_486_, uint8_t v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_){
_start:
{
lean_object* v___x_494_; lean_object* v___f_495_; lean_object* v___y_496_; uint8_t v___y_497_; 
v___x_494_ = lean_box(v___y_487_);
lean_inc(v___y_488_);
v___f_495_ = lean_alloc_closure((void*)(l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_495_, 0, v_x_486_);
lean_closure_set(v___f_495_, 1, v___x_494_);
lean_closure_set(v___f_495_, 2, v___y_488_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalContextImp(lean_box(0), v_lctx_484_, v_localInsts_485_, v___f_495_, v___y_489_, v___y_490_, v___y_491_, v___y_492_);
v___y_496_ = _res.v0;
v___y_497_ = _res.v1;
}
if (v___y_497_ == 0)
{
struct lean_results_1 _res = {v___y_496_, v___y_497_};
return _res;
}
else
{
uint8_t v_tag_498_; 
v_tag_498_ = 1;
struct lean_results_1 _res = {v___y_496_, v_tag_498_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg___boxed(lean_object* v_lctx_499_, lean_object* v_localInsts_500_, lean_object* v_x_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
uint8_t v___y_25527__boxed_509_; lean_object* v_res_510_; 
v___y_25527__boxed_509_ = lean_unbox(v___y_502_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg(v_lctx_499_, v_localInsts_500_, v_x_501_, v___y_25527__boxed_509_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
v_res_510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_510_, 0, _res.v0);
}
lean_dec(v___y_507_);
lean_dec_ref(v___y_506_);
lean_dec(v___y_505_);
lean_dec_ref(v___y_504_);
lean_dec(v___y_503_);
return v_res_510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3(lean_object* v_00_u03b1_511_, lean_object* v_lctx_512_, lean_object* v_localInsts_513_, lean_object* v_x_514_, uint8_t v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
return l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg(v_lctx_512_, v_localInsts_513_, v_x_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___boxed(lean_object* v_00_u03b1_524_, lean_object* v_lctx_525_, lean_object* v_localInsts_526_, lean_object* v_x_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
uint8_t v___y_25560__boxed_535_; lean_object* v_res_536_; 
v___y_25560__boxed_535_ = lean_unbox(v___y_528_);
{
struct lean_results_1 _res = l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3(v_00_u03b1_524_, v_lctx_525_, v_localInsts_526_, v_x_527_, v___y_25560__boxed_535_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
return v_res_536_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0(lean_object* v_k_537_, uint8_t v___y_538_, lean_object* v___y_539_, lean_object* v_b_540_, lean_object* v_c_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_box(v___y_538_);
lean_inc(v___y_545_);
lean_inc_ref(v___y_544_);
lean_inc(v___y_543_);
lean_inc_ref(v___y_542_);
lean_inc(v___y_539_);
v___x_548_ = lean_apply_9(v_k_537_, v_b_540_, v_c_541_, v___x_547_, v___y_539_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_548_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_548_);
lean_dec_ref(v___x_548_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0___boxed(lean_object* v_k_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v_b_552_, lean_object* v_c_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
uint8_t v___y_25585__boxed_559_; lean_object* v_res_560_; 
v___y_25585__boxed_559_ = lean_unbox(v___y_550_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0(v_k_549_, v___y_25585__boxed_559_, v___y_551_, v_b_552_, v_c_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_);
v_res_560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_560_, 0, _res.v0);
}
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_551_);
return v_res_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(lean_object* v_e_561_, lean_object* v_k_562_, uint8_t v_cleanupAnnotations_563_, uint8_t v_preserveNondepLet_564_, uint8_t v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v___x_572_; lean_object* v___f_573_; uint8_t v___x_574_; uint8_t v___x_575_; lean_object* v___x_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
v___x_572_ = lean_box(v___y_565_);
lean_inc(v___y_566_);
v___f_573_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_573_, 0, v_k_562_);
lean_closure_set(v___f_573_, 1, v___x_572_);
lean_closure_set(v___f_573_, 2, v___y_566_);
v___x_574_ = 1;
v___x_575_ = 0;
v___x_576_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_lambdaTelescopeImp(lean_box(0), v_e_561_, v___x_574_, v___x_574_, v_preserveNondepLet_564_, v___x_575_, v___x_576_, v___f_573_, v_cleanupAnnotations_563_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
if (v___y_578_ == 0)
{
struct lean_results_1 _res = {v___y_577_, v___y_578_};
return _res;
}
else
{
uint8_t v_tag_579_; 
v_tag_579_ = 1;
struct lean_results_1 _res = {v___y_577_, v_tag_579_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___boxed(lean_object* v_e_580_, lean_object* v_k_581_, lean_object* v_cleanupAnnotations_582_, lean_object* v_preserveNondepLet_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_591_; uint8_t v_preserveNondepLet_boxed_592_; uint8_t v___y_25613__boxed_593_; lean_object* v_res_594_; 
v_cleanupAnnotations_boxed_591_ = lean_unbox(v_cleanupAnnotations_582_);
v_preserveNondepLet_boxed_592_ = lean_unbox(v_preserveNondepLet_583_);
v___y_25613__boxed_593_ = lean_unbox(v___y_584_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(v_e_580_, v_k_581_, v_cleanupAnnotations_boxed_591_, v_preserveNondepLet_boxed_592_, v___y_25613__boxed_593_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v_res_594_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_594_, 0, _res.v0);
}
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
return v_res_594_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6(lean_object* v_00_u03b1_595_, lean_object* v_e_596_, lean_object* v_k_597_, uint8_t v_cleanupAnnotations_598_, uint8_t v_preserveNondepLet_599_, uint8_t v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
return l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(v_e_596_, v_k_597_, v_cleanupAnnotations_598_, v_preserveNondepLet_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___boxed(lean_object* v_00_u03b1_609_, lean_object* v_e_610_, lean_object* v_k_611_, lean_object* v_cleanupAnnotations_612_, lean_object* v_preserveNondepLet_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_621_; uint8_t v_preserveNondepLet_boxed_622_; uint8_t v___y_25652__boxed_623_; lean_object* v_res_624_; 
v_cleanupAnnotations_boxed_621_ = lean_unbox(v_cleanupAnnotations_612_);
v_preserveNondepLet_boxed_622_ = lean_unbox(v_preserveNondepLet_613_);
v___y_25652__boxed_623_ = lean_unbox(v___y_614_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6(v_00_u03b1_609_, v_e_610_, v_k_611_, v_cleanupAnnotations_boxed_621_, v_preserveNondepLet_boxed_622_, v___y_25652__boxed_623_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
v_res_624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_624_, 0, _res.v0);
}
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
lean_dec(v___y_615_);
return v_res_624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg(lean_object* v_type_625_, lean_object* v_k_626_, uint8_t v_cleanupAnnotations_627_, uint8_t v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v___x_635_; lean_object* v___f_636_; uint8_t v___x_637_; lean_object* v___x_638_; lean_object* v___y_639_; uint8_t v___y_640_; 
v___x_635_ = lean_box(v___y_628_);
lean_inc(v___y_629_);
v___f_636_ = lean_alloc_closure((void*)(l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_636_, 0, v_k_626_);
lean_closure_set(v___f_636_, 1, v___x_635_);
lean_closure_set(v___f_636_, 2, v___y_629_);
v___x_637_ = 0;
v___x_638_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_637_, v___x_638_, v_type_625_, v___f_636_, v_cleanupAnnotations_627_, v___x_637_, v___y_630_, v___y_631_, v___y_632_, v___y_633_);
v___y_639_ = _res.v0;
v___y_640_ = _res.v1;
}
if (v___y_640_ == 0)
{
struct lean_results_1 _res = {v___y_639_, v___y_640_};
return _res;
}
else
{
uint8_t v_tag_641_; 
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_639_, v_tag_641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg___boxed(lean_object* v_type_642_, lean_object* v_k_643_, lean_object* v_cleanupAnnotations_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_652_; uint8_t v___y_25680__boxed_653_; lean_object* v_res_654_; 
v_cleanupAnnotations_boxed_652_ = lean_unbox(v_cleanupAnnotations_644_);
v___y_25680__boxed_653_ = lean_unbox(v___y_645_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg(v_type_642_, v_k_643_, v_cleanupAnnotations_boxed_652_, v___y_25680__boxed_653_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_);
v_res_654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_654_, 0, _res.v0);
}
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
return v_res_654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7(lean_object* v_00_u03b1_655_, lean_object* v_type_656_, lean_object* v_k_657_, uint8_t v_cleanupAnnotations_658_, uint8_t v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg(v_type_656_, v_k_657_, v_cleanupAnnotations_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___boxed(lean_object* v_00_u03b1_668_, lean_object* v_type_669_, lean_object* v_k_670_, lean_object* v_cleanupAnnotations_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_679_; uint8_t v___y_25717__boxed_680_; lean_object* v_res_681_; 
v_cleanupAnnotations_boxed_679_ = lean_unbox(v_cleanupAnnotations_671_);
v___y_25717__boxed_680_ = lean_unbox(v___y_672_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7(v_00_u03b1_668_, v_type_669_, v_k_670_, v_cleanupAnnotations_boxed_679_, v___y_25717__boxed_680_, v___y_673_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
lean_dec(v___y_677_);
lean_dec_ref(v___y_676_);
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10___redArg(lean_object* v_x_682_, lean_object* v_x_683_, lean_object* v_x_684_, lean_object* v_x_685_){
_start:
{
lean_object* v_ks_686_; lean_object* v_vs_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_711_; 
v_ks_686_ = lean_ctor_get(v_x_682_, 0);
v_vs_687_ = lean_ctor_get(v_x_682_, 1);
v_isSharedCheck_711_ = !lean_is_exclusive(v_x_682_);
if (v_isSharedCheck_711_ == 0)
{
v___x_689_ = v_x_682_;
v_isShared_690_ = v_isSharedCheck_711_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_vs_687_);
lean_inc(v_ks_686_);
lean_dec(v_x_682_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_711_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_691_ = lean_array_get_size(v_ks_686_);
v___x_692_ = lean_nat_dec_lt(v_x_683_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_696_; 
lean_dec(v_x_683_);
v___x_693_ = lean_array_push(v_ks_686_, v_x_684_);
v___x_694_ = lean_array_push(v_vs_687_, v_x_685_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___x_694_);
lean_ctor_set(v___x_689_, 0, v___x_693_);
v___x_696_ = v___x_689_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v___x_694_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
else
{
lean_object* v_k_x27_698_; uint8_t v___x_699_; 
v_k_x27_698_ = lean_array_fget_borrowed(v_ks_686_, v_x_683_);
v___x_699_ = l_Lean_instBEqFVarId_beq(v_x_684_, v_k_x27_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_701_; 
if (v_isShared_690_ == 0)
{
v___x_701_ = v___x_689_;
goto v_reusejp_700_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_ks_686_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_vs_687_);
v___x_701_ = v_reuseFailAlloc_705_;
goto v_reusejp_700_;
}
v_reusejp_700_:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_unsigned_to_nat(1u);
v___x_703_ = lean_nat_add(v_x_683_, v___x_702_);
lean_dec(v_x_683_);
v_x_682_ = v___x_701_;
v_x_683_ = v___x_703_;
goto _start;
}
}
else
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
v___x_706_ = lean_array_fset(v_ks_686_, v_x_683_, v_x_684_);
v___x_707_ = lean_array_fset(v_vs_687_, v_x_683_, v_x_685_);
lean_dec(v_x_683_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___x_707_);
lean_ctor_set(v___x_689_, 0, v___x_706_);
v___x_709_ = v___x_689_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_706_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___x_707_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5___redArg(lean_object* v_n_712_, lean_object* v_k_713_, lean_object* v_v_714_){
_start:
{
lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_715_ = lean_unsigned_to_nat(0u);
v___x_716_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10___redArg(v_n_712_, v___x_715_, v_k_713_, v_v_714_);
return v___x_716_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_717_; 
v___x_717_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(lean_object* v_x_718_, size_t v_x_719_, size_t v_x_720_, lean_object* v_x_721_, lean_object* v_x_722_){
_start:
{
if (lean_ptr_tag(v_x_718_) == 0)
{
lean_object* v_es_723_; size_t v___x_724_; size_t v___x_725_; lean_object* v_j_726_; lean_object* v___x_727_; uint8_t v___x_728_; 
v_es_723_ = lean_ctor_get(v_x_718_, 0);
v___x_724_ = ((size_t)31ULL);
v___x_725_ = lean_usize_land(v_x_719_, v___x_724_);
v_j_726_ = lean_usize_to_nat(v___x_725_);
v___x_727_ = lean_array_get_size(v_es_723_);
v___x_728_ = lean_nat_dec_lt(v_j_726_, v___x_727_);
if (v___x_728_ == 0)
{
lean_dec(v_j_726_);
lean_dec(v_x_722_);
lean_dec(v_x_721_);
return v_x_718_;
}
else
{
lean_object* v___x_730_; uint8_t v_isShared_731_; uint8_t v_isSharedCheck_768_; 
lean_inc_ref(v_es_723_);
v_isSharedCheck_768_ = !lean_is_exclusive(v_x_718_);
if (v_isSharedCheck_768_ == 0)
{
lean_object* v_unused_769_; 
v_unused_769_ = lean_ctor_get(v_x_718_, 0);
lean_dec(v_unused_769_);
v___x_730_ = v_x_718_;
v_isShared_731_ = v_isSharedCheck_768_;
goto v_resetjp_729_;
}
else
{
lean_dec(v_x_718_);
v___x_730_ = lean_box(0);
v_isShared_731_ = v_isSharedCheck_768_;
goto v_resetjp_729_;
}
v_resetjp_729_:
{
lean_object* v_xs_732_; lean_object* v_v_733_; lean_object* v___x_734_; lean_object* v_xs_x27_735_; lean_object* v___y_737_; 
v_xs_732_ = lean_ensure_exclusive_array(v_es_723_);
v_v_733_ = lean_array_fget_borrowed(v_xs_732_, v_j_726_);
v___x_734_ = lean_box(0);
v_xs_x27_735_ = lean_array_fset_exclusive_no_dec(v_xs_732_, v_j_726_, v___x_734_);
switch(lean_obj_tag(v_v_733_))
{
case 0:
{
lean_object* v_key_742_; lean_object* v_val_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_753_; 
v_key_742_ = lean_ctor_get(v_v_733_, 0);
v_val_743_ = lean_ctor_get(v_v_733_, 1);
v_isSharedCheck_753_ = !lean_is_exclusive(v_v_733_);
if (v_isSharedCheck_753_ == 0)
{
v___x_745_ = v_v_733_;
v_isShared_746_ = v_isSharedCheck_753_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_val_743_);
lean_inc(v_key_742_);
lean_dec(v_v_733_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_753_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
uint8_t v___x_747_; 
v___x_747_ = l_Lean_instBEqFVarId_beq(v_x_721_, v_key_742_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; lean_object* v___x_749_; 
lean_del_object(v___x_745_);
v___x_748_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_742_, v_val_743_, v_x_721_, v_x_722_);
v___x_749_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_749_, 0, v___x_748_);
v___y_737_ = v___x_749_;
goto v___jp_736_;
}
else
{
lean_object* v___x_751_; 
lean_dec(v_val_743_);
lean_dec(v_key_742_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v_x_722_);
lean_ctor_set(v___x_745_, 0, v_x_721_);
v___x_751_ = v___x_745_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_752_; 
v_reuseFailAlloc_752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_752_, 0, v_x_721_);
lean_ctor_set(v_reuseFailAlloc_752_, 1, v_x_722_);
v___x_751_ = v_reuseFailAlloc_752_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
v___y_737_ = v___x_751_;
goto v___jp_736_;
}
}
}
}
case 1:
{
lean_object* v_node_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_766_; 
v_node_754_ = lean_ctor_get(v_v_733_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v_v_733_);
if (v_isSharedCheck_766_ == 0)
{
v___x_756_ = v_v_733_;
v_isShared_757_ = v_isSharedCheck_766_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_node_754_);
lean_dec(v_v_733_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_766_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
size_t v___x_758_; size_t v___x_759_; size_t v___x_760_; size_t v___x_761_; lean_object* v___x_762_; lean_object* v___x_764_; 
v___x_758_ = ((size_t)5ULL);
v___x_759_ = lean_usize_shift_right(v_x_719_, v___x_758_);
v___x_760_ = ((size_t)1ULL);
v___x_761_ = lean_usize_add(v_x_720_, v___x_760_);
v___x_762_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(v_node_754_, v___x_759_, v___x_761_, v_x_721_, v_x_722_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v___x_762_);
v___x_764_ = v___x_756_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_765_; 
v_reuseFailAlloc_765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_765_, 0, v___x_762_);
v___x_764_ = v_reuseFailAlloc_765_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
v___y_737_ = v___x_764_;
goto v___jp_736_;
}
}
}
case 2:
{
lean_object* v___x_767_; 
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v_x_721_);
lean_ctor_set(v___x_767_, 1, v_x_722_);
v___y_737_ = v___x_767_;
goto v___jp_736_;
}
default: LEAN_UNREACHABLE();
}
v___jp_736_:
{
lean_object* v___x_738_; lean_object* v___x_740_; 
v___x_738_ = lean_array_fset(v_xs_x27_735_, v_j_726_, v___y_737_);
lean_dec(v_j_726_);
if (v_isShared_731_ == 0)
{
lean_ctor_set(v___x_730_, 0, v___x_738_);
v___x_740_ = v___x_730_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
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
else
{
lean_object* v_ks_770_; lean_object* v_vs_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_789_; 
v_ks_770_ = lean_ctor_get(v_x_718_, 0);
v_vs_771_ = lean_ctor_get(v_x_718_, 1);
v_isSharedCheck_789_ = !lean_is_exclusive(v_x_718_);
if (v_isSharedCheck_789_ == 0)
{
v___x_773_ = v_x_718_;
v_isShared_774_ = v_isSharedCheck_789_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_vs_771_);
lean_inc(v_ks_770_);
lean_dec(v_x_718_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_789_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_776_; 
if (v_isShared_774_ == 0)
{
v___x_776_ = v___x_773_;
goto v_reusejp_775_;
}
else
{
lean_object* v_reuseFailAlloc_788_; 
v_reuseFailAlloc_788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_788_, 0, v_ks_770_);
lean_ctor_set(v_reuseFailAlloc_788_, 1, v_vs_771_);
v___x_776_ = v_reuseFailAlloc_788_;
goto v_reusejp_775_;
}
v_reusejp_775_:
{
lean_object* v_newNode_777_; size_t v___x_778_; uint8_t v___x_779_; 
v_newNode_777_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5___redArg(v___x_776_, v_x_721_, v_x_722_);
v___x_778_ = ((size_t)7ULL);
v___x_779_ = lean_usize_dec_le(v___x_778_, v_x_720_);
if (v___x_779_ == 0)
{
lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_780_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_777_);
v___x_781_ = lean_unsigned_to_nat(4u);
v___x_782_ = lean_nat_dec_lt(v___x_780_, v___x_781_);
lean_dec(v___x_780_);
if (v___x_782_ == 0)
{
lean_object* v_ks_783_; lean_object* v_vs_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v_ks_783_ = lean_ctor_get(v_newNode_777_, 0);
lean_inc_ref(v_ks_783_);
v_vs_784_ = lean_ctor_get(v_newNode_777_, 1);
lean_inc_ref(v_vs_784_);
lean_dec_ref(v_newNode_777_);
v___x_785_ = lean_unsigned_to_nat(0u);
v___x_786_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___closed__0);
v___x_787_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg(v_x_720_, v_ks_783_, v_vs_784_, v___x_785_, v___x_786_);
lean_dec_ref(v_vs_784_);
lean_dec_ref(v_ks_783_);
return v___x_787_;
}
else
{
return v_newNode_777_;
}
}
else
{
return v_newNode_777_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg(size_t v_depth_790_, lean_object* v_keys_791_, lean_object* v_vals_792_, lean_object* v_i_793_, lean_object* v_entries_794_){
_start:
{
lean_object* v___x_795_; uint8_t v___x_796_; 
v___x_795_ = lean_array_get_size(v_keys_791_);
v___x_796_ = lean_nat_dec_lt(v_i_793_, v___x_795_);
if (v___x_796_ == 0)
{
lean_dec(v_i_793_);
return v_entries_794_;
}
else
{
lean_object* v_k_797_; lean_object* v_v_798_; uint64_t v___x_799_; size_t v_h_800_; size_t v___x_801_; lean_object* v___x_802_; size_t v___x_803_; size_t v___x_804_; size_t v___x_805_; size_t v_h_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v_k_797_ = lean_array_fget_borrowed(v_keys_791_, v_i_793_);
v_v_798_ = lean_array_fget_borrowed(v_vals_792_, v_i_793_);
v___x_799_ = l_Lean_instHashableFVarId_hash(v_k_797_);
v_h_800_ = lean_uint64_to_usize(v___x_799_);
v___x_801_ = ((size_t)5ULL);
v___x_802_ = lean_unsigned_to_nat(1u);
v___x_803_ = ((size_t)1ULL);
v___x_804_ = lean_usize_sub(v_depth_790_, v___x_803_);
v___x_805_ = lean_usize_mul(v___x_801_, v___x_804_);
v_h_806_ = lean_usize_shift_right(v_h_800_, v___x_805_);
v___x_807_ = lean_nat_add(v_i_793_, v___x_802_);
lean_dec(v_i_793_);
lean_inc(v_v_798_);
lean_inc(v_k_797_);
v___x_808_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(v_entries_794_, v_h_806_, v_depth_790_, v_k_797_, v_v_798_);
v_i_793_ = v___x_807_;
v_entries_794_ = v___x_808_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg___boxed(lean_object* v_depth_810_, lean_object* v_keys_811_, lean_object* v_vals_812_, lean_object* v_i_813_, lean_object* v_entries_814_){
_start:
{
size_t v_depth_boxed_815_; lean_object* v_res_816_; 
v_depth_boxed_815_ = lean_unbox_usize(v_depth_810_);
lean_dec(v_depth_810_);
v_res_816_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg(v_depth_boxed_815_, v_keys_811_, v_vals_812_, v_i_813_, v_entries_814_);
lean_dec_ref(v_vals_812_);
lean_dec_ref(v_keys_811_);
return v_res_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg___boxed(lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_x_821_){
_start:
{
size_t v_x_25819__boxed_822_; size_t v_x_25820__boxed_823_; lean_object* v_res_824_; 
v_x_25819__boxed_822_ = lean_unbox_usize(v_x_818_);
lean_dec(v_x_818_);
v_x_25820__boxed_823_ = lean_unbox_usize(v_x_819_);
lean_dec(v_x_819_);
v_res_824_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(v_x_817_, v_x_25819__boxed_822_, v_x_25820__boxed_823_, v_x_820_, v_x_821_);
return v_res_824_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1___redArg(lean_object* v_x_825_, lean_object* v_x_826_, lean_object* v_x_827_){
_start:
{
uint64_t v___x_828_; size_t v___x_829_; size_t v___x_830_; lean_object* v___x_831_; 
v___x_828_ = l_Lean_instHashableFVarId_hash(v_x_826_);
v___x_829_ = lean_uint64_to_usize(v___x_828_);
v___x_830_ = ((size_t)1ULL);
v___x_831_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(v_x_825_, v___x_829_, v___x_830_, v_x_826_, v_x_827_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7___redArg(lean_object* v_a_832_, lean_object* v_b_833_, lean_object* v_x_834_){
_start:
{
if (!lean_is_scalar(v_x_834_))
{
lean_object* v_key_835_; lean_object* v_value_836_; lean_object* v_tail_837_; lean_object* v___x_839_; uint8_t v_isShared_840_; uint8_t v_isSharedCheck_849_; 
v_key_835_ = lean_ctor_get(v_x_834_, 0);
v_value_836_ = lean_ctor_get(v_x_834_, 1);
v_tail_837_ = lean_ctor_get(v_x_834_, 2);
v_isSharedCheck_849_ = !lean_is_exclusive(v_x_834_);
if (v_isSharedCheck_849_ == 0)
{
v___x_839_ = v_x_834_;
v_isShared_840_ = v_isSharedCheck_849_;
goto v_resetjp_838_;
}
else
{
lean_inc(v_tail_837_);
lean_inc(v_value_836_);
lean_inc(v_key_835_);
lean_dec(v_x_834_);
v___x_839_ = lean_box(0);
v_isShared_840_ = v_isSharedCheck_849_;
goto v_resetjp_838_;
}
v_resetjp_838_:
{
uint8_t v___x_841_; 
v___x_841_ = l_Lean_ExprStructEq_beq(v_key_835_, v_a_832_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_842_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7___redArg(v_a_832_, v_b_833_, v_tail_837_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 2, v___x_842_);
v___x_844_ = v___x_839_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_key_835_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_value_836_);
lean_ctor_set(v_reuseFailAlloc_845_, 2, v___x_842_);
v___x_844_ = v_reuseFailAlloc_845_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
return v___x_844_;
}
}
else
{
lean_object* v___x_847_; 
lean_dec(v_value_836_);
lean_dec(v_key_835_);
if (v_isShared_840_ == 0)
{
lean_ctor_set(v___x_839_, 1, v_b_833_);
lean_ctor_set(v___x_839_, 0, v_a_832_);
v___x_847_ = v___x_839_;
goto v_reusejp_846_;
}
else
{
lean_object* v_reuseFailAlloc_848_; 
v_reuseFailAlloc_848_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_848_, 0, v_a_832_);
lean_ctor_set(v_reuseFailAlloc_848_, 1, v_b_833_);
lean_ctor_set(v_reuseFailAlloc_848_, 2, v_tail_837_);
v___x_847_ = v_reuseFailAlloc_848_;
goto v_reusejp_846_;
}
v_reusejp_846_:
{
return v___x_847_;
}
}
}
}
else
{
lean_dec(v_b_833_);
lean_dec_ref(v_a_832_);
return v_x_834_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg(lean_object* v_a_850_, lean_object* v_x_851_){
_start:
{
if (!lean_is_scalar(v_x_851_))
{
lean_object* v_key_853_; lean_object* v_tail_854_; uint8_t v___x_855_; 
v_key_853_ = lean_ctor_get(v_x_851_, 0);
v_tail_854_ = lean_ctor_get(v_x_851_, 2);
v___x_855_ = l_Lean_ExprStructEq_beq(v_key_853_, v_a_850_);
if (v___x_855_ == 0)
{
v_x_851_ = v_tail_854_;
goto _start;
}
else
{
return v___x_855_;
}
}
else
{
uint8_t v___x_852_; 
v___x_852_ = 0;
return v___x_852_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg___boxed(lean_object* v_a_857_, lean_object* v_x_858_){
_start:
{
uint8_t v_res_859_; lean_object* v_r_860_; 
v_res_859_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg(v_a_857_, v_x_858_);
lean_dec(v_x_858_);
lean_dec_ref(v_a_857_);
v_r_860_ = lean_box(v_res_859_);
return v_r_860_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15___redArg(lean_object* v_x_861_, lean_object* v_x_862_){
_start:
{
if (!lean_is_scalar(v_x_862_))
{
lean_object* v_key_863_; lean_object* v_value_864_; lean_object* v_tail_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_888_; 
v_key_863_ = lean_ctor_get(v_x_862_, 0);
v_value_864_ = lean_ctor_get(v_x_862_, 1);
v_tail_865_ = lean_ctor_get(v_x_862_, 2);
v_isSharedCheck_888_ = !lean_is_exclusive(v_x_862_);
if (v_isSharedCheck_888_ == 0)
{
v___x_867_ = v_x_862_;
v_isShared_868_ = v_isSharedCheck_888_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_tail_865_);
lean_inc(v_value_864_);
lean_inc(v_key_863_);
lean_dec(v_x_862_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_888_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_869_; uint64_t v___x_870_; uint64_t v___x_871_; uint64_t v___x_872_; uint64_t v_fold_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v___x_876_; size_t v___x_877_; size_t v___x_878_; size_t v___x_879_; size_t v___x_880_; size_t v___x_881_; lean_object* v___x_882_; lean_object* v___x_884_; 
v___x_869_ = lean_array_get_size(v_x_861_);
v___x_870_ = l_Lean_ExprStructEq_hash(v_key_863_);
v___x_871_ = 32ULL;
v___x_872_ = lean_uint64_shift_right(v___x_870_, v___x_871_);
v_fold_873_ = lean_uint64_xor(v___x_870_, v___x_872_);
v___x_874_ = 16ULL;
v___x_875_ = lean_uint64_shift_right(v_fold_873_, v___x_874_);
v___x_876_ = lean_uint64_xor(v_fold_873_, v___x_875_);
v___x_877_ = lean_uint64_to_usize(v___x_876_);
v___x_878_ = lean_usize_of_nat(v___x_869_);
v___x_879_ = ((size_t)1ULL);
v___x_880_ = lean_usize_sub(v___x_878_, v___x_879_);
v___x_881_ = lean_usize_land(v___x_877_, v___x_880_);
v___x_882_ = lean_array_uget_borrowed(v_x_861_, v___x_881_);
lean_inc(v___x_882_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 2, v___x_882_);
v___x_884_ = v___x_867_;
goto v_reusejp_883_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_key_863_);
lean_ctor_set(v_reuseFailAlloc_887_, 1, v_value_864_);
lean_ctor_set(v_reuseFailAlloc_887_, 2, v___x_882_);
v___x_884_ = v_reuseFailAlloc_887_;
goto v_reusejp_883_;
}
v_reusejp_883_:
{
lean_object* v___x_885_; 
v___x_885_ = lean_array_uset(v_x_861_, v___x_881_, v___x_884_);
v_x_861_ = v___x_885_;
v_x_862_ = v_tail_865_;
goto _start;
}
}
}
else
{
return v_x_861_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11___redArg(lean_object* v_i_889_, lean_object* v_source_890_, lean_object* v_target_891_){
_start:
{
lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_892_ = lean_array_get_size(v_source_890_);
v___x_893_ = lean_nat_dec_lt(v_i_889_, v___x_892_);
if (v___x_893_ == 0)
{
lean_dec_ref(v_source_890_);
lean_dec(v_i_889_);
return v_target_891_;
}
else
{
lean_object* v_xs_894_; lean_object* v_es_895_; lean_object* v___x_896_; lean_object* v_source_897_; lean_object* v_target_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v_xs_894_ = lean_ensure_exclusive_array(v_source_890_);
v_es_895_ = lean_array_fget_borrowed(v_xs_894_, v_i_889_);
v___x_896_ = lean_box(0);
v_source_897_ = lean_array_fset_exclusive_no_dec(v_xs_894_, v_i_889_, v___x_896_);
v_target_898_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15___redArg(v_target_891_, v_es_895_);
v___x_899_ = lean_unsigned_to_nat(1u);
v___x_900_ = lean_nat_add(v_i_889_, v___x_899_);
lean_dec(v_i_889_);
v_i_889_ = v___x_900_;
v_source_890_ = v_source_897_;
v_target_891_ = v_target_898_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6___redArg(lean_object* v_data_902_){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v_nbuckets_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_903_ = lean_array_get_size(v_data_902_);
v___x_904_ = lean_unsigned_to_nat(2u);
v_nbuckets_905_ = lean_nat_mul(v___x_903_, v___x_904_);
v___x_906_ = lean_unsigned_to_nat(0u);
v___x_907_ = lean_box(0);
v___x_908_ = lean_mk_array(v_nbuckets_905_, v___x_907_);
v___x_909_ = lean_array_propagate_mark(v_data_902_, v___x_908_);
v___x_910_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11___redArg(v___x_906_, v_data_902_, v___x_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4___redArg(lean_object* v_m_911_, lean_object* v_a_912_, lean_object* v_b_913_){
_start:
{
lean_object* v_size_914_; lean_object* v_buckets_915_; lean_object* v___x_917_; uint8_t v_isShared_918_; uint8_t v_isSharedCheck_958_; 
v_size_914_ = lean_ctor_get(v_m_911_, 0);
v_buckets_915_ = lean_ctor_get(v_m_911_, 1);
v_isSharedCheck_958_ = !lean_is_exclusive(v_m_911_);
if (v_isSharedCheck_958_ == 0)
{
v___x_917_ = v_m_911_;
v_isShared_918_ = v_isSharedCheck_958_;
goto v_resetjp_916_;
}
else
{
lean_inc(v_buckets_915_);
lean_inc(v_size_914_);
lean_dec(v_m_911_);
v___x_917_ = lean_box(0);
v_isShared_918_ = v_isSharedCheck_958_;
goto v_resetjp_916_;
}
v_resetjp_916_:
{
lean_object* v___x_919_; uint64_t v___x_920_; uint64_t v___x_921_; uint64_t v___x_922_; uint64_t v_fold_923_; uint64_t v___x_924_; uint64_t v___x_925_; uint64_t v___x_926_; size_t v___x_927_; size_t v___x_928_; size_t v___x_929_; size_t v___x_930_; size_t v___x_931_; lean_object* v_bkt_932_; uint8_t v___x_933_; 
v___x_919_ = lean_array_get_size(v_buckets_915_);
v___x_920_ = l_Lean_ExprStructEq_hash(v_a_912_);
v___x_921_ = 32ULL;
v___x_922_ = lean_uint64_shift_right(v___x_920_, v___x_921_);
v_fold_923_ = lean_uint64_xor(v___x_920_, v___x_922_);
v___x_924_ = 16ULL;
v___x_925_ = lean_uint64_shift_right(v_fold_923_, v___x_924_);
v___x_926_ = lean_uint64_xor(v_fold_923_, v___x_925_);
v___x_927_ = lean_uint64_to_usize(v___x_926_);
v___x_928_ = lean_usize_of_nat(v___x_919_);
v___x_929_ = ((size_t)1ULL);
v___x_930_ = lean_usize_sub(v___x_928_, v___x_929_);
v___x_931_ = lean_usize_land(v___x_927_, v___x_930_);
v_bkt_932_ = lean_array_uget_borrowed(v_buckets_915_, v___x_931_);
v___x_933_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg(v_a_912_, v_bkt_932_);
if (v___x_933_ == 0)
{
lean_object* v___x_934_; lean_object* v_size_x27_935_; lean_object* v___x_936_; lean_object* v_buckets_x27_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_934_ = lean_unsigned_to_nat(1u);
v_size_x27_935_ = lean_nat_add(v_size_914_, v___x_934_);
lean_dec(v_size_914_);
lean_inc(v_bkt_932_);
v___x_936_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_936_, 0, v_a_912_);
lean_ctor_set(v___x_936_, 1, v_b_913_);
lean_ctor_set(v___x_936_, 2, v_bkt_932_);
v_buckets_x27_937_ = lean_array_uset(v_buckets_915_, v___x_931_, v___x_936_);
v___x_938_ = lean_unsigned_to_nat(4u);
v___x_939_ = lean_nat_mul(v_size_x27_935_, v___x_938_);
v___x_940_ = lean_unsigned_to_nat(3u);
v___x_941_ = lean_nat_div(v___x_939_, v___x_940_);
lean_dec(v___x_939_);
v___x_942_ = lean_array_get_size(v_buckets_x27_937_);
v___x_943_ = lean_nat_dec_le(v___x_941_, v___x_942_);
lean_dec(v___x_941_);
if (v___x_943_ == 0)
{
lean_object* v_val_944_; lean_object* v___x_946_; 
v_val_944_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6___redArg(v_buckets_x27_937_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 1, v_val_944_);
lean_ctor_set(v___x_917_, 0, v_size_x27_935_);
v___x_946_ = v___x_917_;
goto v_reusejp_945_;
}
else
{
lean_object* v_reuseFailAlloc_947_; 
v_reuseFailAlloc_947_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_947_, 0, v_size_x27_935_);
lean_ctor_set(v_reuseFailAlloc_947_, 1, v_val_944_);
v___x_946_ = v_reuseFailAlloc_947_;
goto v_reusejp_945_;
}
v_reusejp_945_:
{
return v___x_946_;
}
}
else
{
lean_object* v___x_949_; 
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 1, v_buckets_x27_937_);
lean_ctor_set(v___x_917_, 0, v_size_x27_935_);
v___x_949_ = v___x_917_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v_size_x27_935_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v_buckets_x27_937_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
}
else
{
lean_object* v___x_951_; lean_object* v_buckets_x27_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_956_; 
lean_inc(v_bkt_932_);
v___x_951_ = lean_box(0);
v_buckets_x27_952_ = lean_array_uset(v_buckets_915_, v___x_931_, v___x_951_);
v___x_953_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7___redArg(v_a_912_, v_b_913_, v_bkt_932_);
v___x_954_ = lean_array_uset(v_buckets_x27_952_, v___x_931_, v___x_953_);
if (v_isShared_918_ == 0)
{
lean_ctor_set(v___x_917_, 1, v___x_954_);
v___x_956_ = v___x_917_;
goto v_reusejp_955_;
}
else
{
lean_object* v_reuseFailAlloc_957_; 
v_reuseFailAlloc_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_957_, 0, v_size_914_);
lean_ctor_set(v_reuseFailAlloc_957_, 1, v___x_954_);
v___x_956_ = v_reuseFailAlloc_957_;
goto v_reusejp_955_;
}
v_reusejp_955_:
{
return v___x_956_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0(lean_object* v_proof_959_, uint8_t v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v___x_967_; 
v___x_967_ = lean_infer_type(v_proof_959_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_967_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_967_);
lean_dec_ref(v___x_967_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0___boxed(lean_object* v_proof_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_){
_start:
{
uint8_t v___y_26194__boxed_976_; lean_object* v_res_977_; 
v___y_26194__boxed_976_ = lean_unbox(v___y_969_);
{
struct lean_results_1 _res = l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0(v_proof_968_, v___y_26194__boxed_976_, v___y_970_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
v_res_977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_977_, 0, _res.v0);
}
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
lean_dec_ref(v___y_971_);
lean_dec(v___y_970_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg(lean_object* v_x_978_, uint8_t v_isExporting_979_, uint8_t v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
lean_object* v___x_987_; lean_object* v_env_988_; lean_object* v___x_989_; uint8_t v_isModule_990_; 
v___x_987_ = lean_st_ref_get(v___y_985_);
v_env_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc_ref(v_env_988_);
lean_dec(v___x_987_);
v___x_989_ = l_Lean_Environment_header(v_env_988_);
v_isModule_990_ = lean_ctor_get_uint8(v___x_989_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_989_);
if (v_isModule_990_ == 0)
{
lean_object* v___x_991_; lean_object* v___x_992_; 
lean_dec_ref(v_env_988_);
v___x_991_ = lean_box(v___y_980_);
lean_inc(v___y_985_);
lean_inc_ref(v___y_984_);
lean_inc(v___y_983_);
lean_inc_ref(v___y_982_);
lean_inc(v___y_981_);
v___x_992_ = lean_apply_7(v_x_978_, v___x_991_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_992_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_992_);
lean_dec_ref(v___x_992_);
return _res;
}
else
{
uint8_t v_isExporting_993_; 
v_isExporting_993_ = lean_ctor_get_uint8(v_env_988_, sizeof(void*)*13);
lean_dec_ref(v_env_988_);
if (v_isExporting_979_ == 0)
{
if (v_isExporting_993_ == 0)
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = lean_box(v___y_980_);
lean_inc(v___y_985_);
lean_inc_ref(v___y_984_);
lean_inc(v___y_983_);
lean_inc_ref(v___y_982_);
lean_inc(v___y_981_);
v___x_1050_ = lean_apply_7(v_x_978_, v___x_1049_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1050_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1050_);
lean_dec_ref(v___x_1050_);
return _res;
}
else
{
goto v___jp_994_;
}
}
else
{
if (v_isExporting_993_ == 0)
{
goto v___jp_994_;
}
else
{
lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1051_ = lean_box(v___y_980_);
lean_inc(v___y_985_);
lean_inc_ref(v___y_984_);
lean_inc(v___y_983_);
lean_inc_ref(v___y_982_);
lean_inc(v___y_981_);
v___x_1052_ = lean_apply_7(v_x_978_, v___x_1051_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1052_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1052_);
lean_dec_ref(v___x_1052_);
return _res;
}
}
v___jp_994_:
{
lean_object* v___x_995_; lean_object* v_env_996_; lean_object* v_nextMacroScope_997_; lean_object* v_ngen_998_; lean_object* v_auxDeclNGen_999_; lean_object* v_traceState_1000_; lean_object* v_recordedDeps_1001_; lean_object* v_messages_1002_; lean_object* v_infoState_1003_; lean_object* v_snapshotTasks_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1047_; 
v___x_995_ = lean_st_ref_take(v___y_985_);
v_env_996_ = lean_ctor_get(v___x_995_, 0);
v_nextMacroScope_997_ = lean_ctor_get(v___x_995_, 1);
v_ngen_998_ = lean_ctor_get(v___x_995_, 2);
v_auxDeclNGen_999_ = lean_ctor_get(v___x_995_, 3);
v_traceState_1000_ = lean_ctor_get(v___x_995_, 4);
v_recordedDeps_1001_ = lean_ctor_get(v___x_995_, 6);
v_messages_1002_ = lean_ctor_get(v___x_995_, 7);
v_infoState_1003_ = lean_ctor_get(v___x_995_, 8);
v_snapshotTasks_1004_ = lean_ctor_get(v___x_995_, 9);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_995_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; 
v_unused_1048_ = lean_ctor_get(v___x_995_, 5);
lean_dec(v_unused_1048_);
v___x_1006_ = v___x_995_;
v_isShared_1007_ = v_isSharedCheck_1047_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_snapshotTasks_1004_);
lean_inc(v_infoState_1003_);
lean_inc(v_messages_1002_);
lean_inc(v_recordedDeps_1001_);
lean_inc(v_traceState_1000_);
lean_inc(v_auxDeclNGen_999_);
lean_inc(v_ngen_998_);
lean_inc(v_nextMacroScope_997_);
lean_inc(v_env_996_);
lean_dec(v___x_995_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1047_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1011_; 
v___x_1008_ = l_Lean_Environment_setExporting(v_env_996_, v_isExporting_979_);
v___x_1009_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__1);
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 5, v___x_1009_);
lean_ctor_set(v___x_1006_, 0, v___x_1008_);
v___x_1011_ = v___x_1006_;
goto v_reusejp_1010_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v___x_1008_);
lean_ctor_set(v_reuseFailAlloc_1046_, 1, v_nextMacroScope_997_);
lean_ctor_set(v_reuseFailAlloc_1046_, 2, v_ngen_998_);
lean_ctor_set(v_reuseFailAlloc_1046_, 3, v_auxDeclNGen_999_);
lean_ctor_set(v_reuseFailAlloc_1046_, 4, v_traceState_1000_);
lean_ctor_set(v_reuseFailAlloc_1046_, 5, v___x_1009_);
lean_ctor_set(v_reuseFailAlloc_1046_, 6, v_recordedDeps_1001_);
lean_ctor_set(v_reuseFailAlloc_1046_, 7, v_messages_1002_);
lean_ctor_set(v_reuseFailAlloc_1046_, 8, v_infoState_1003_);
lean_ctor_set(v_reuseFailAlloc_1046_, 9, v_snapshotTasks_1004_);
v___x_1011_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1010_;
}
v_reusejp_1010_:
{
lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v_mctx_1014_; lean_object* v_zetaDeltaFVarIds_1015_; lean_object* v_postponed_1016_; lean_object* v_diag_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1044_; 
v___x_1012_ = lean_st_ref_put(v___y_985_, v___x_1011_);
v___x_1013_ = lean_st_ref_take(v___y_983_);
v_mctx_1014_ = lean_ctor_get(v___x_1013_, 0);
v_zetaDeltaFVarIds_1015_ = lean_ctor_get(v___x_1013_, 2);
v_postponed_1016_ = lean_ctor_get(v___x_1013_, 3);
v_diag_1017_ = lean_ctor_get(v___x_1013_, 4);
v_isSharedCheck_1044_ = !lean_is_exclusive(v___x_1013_);
if (v_isSharedCheck_1044_ == 0)
{
lean_object* v_unused_1045_; 
v_unused_1045_ = lean_ctor_get(v___x_1013_, 1);
lean_dec(v_unused_1045_);
v___x_1019_ = v___x_1013_;
v_isShared_1020_ = v_isSharedCheck_1044_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_diag_1017_);
lean_inc(v_postponed_1016_);
lean_inc(v_zetaDeltaFVarIds_1015_);
lean_inc(v_mctx_1014_);
lean_dec(v___x_1013_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1044_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v___x_1021_; lean_object* v___x_1023_; 
v___x_1021_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___closed__7);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 1, v___x_1021_);
v___x_1023_ = v___x_1019_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1043_; 
v_reuseFailAlloc_1043_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1043_, 0, v_mctx_1014_);
lean_ctor_set(v_reuseFailAlloc_1043_, 1, v___x_1021_);
lean_ctor_set(v_reuseFailAlloc_1043_, 2, v_zetaDeltaFVarIds_1015_);
lean_ctor_set(v_reuseFailAlloc_1043_, 3, v_postponed_1016_);
lean_ctor_set(v_reuseFailAlloc_1043_, 4, v_diag_1017_);
v___x_1023_ = v_reuseFailAlloc_1043_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v_r_1026_; 
v___x_1024_ = lean_st_ref_put(v___y_983_, v___x_1023_);
v___x_1025_ = lean_box(v___y_980_);
lean_inc(v___y_985_);
lean_inc_ref(v___y_984_);
lean_inc(v___y_983_);
lean_inc_ref(v___y_982_);
lean_inc(v___y_981_);
v_r_1026_ = lean_apply_7(v_x_978_, v___x_1025_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, lean_box(0));
if (lean_ptr_tag(v_r_1026_) == 0)
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1037_; 
v_a_1027_ = lean_ctor_get(v_r_1026_, 0);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_r_1026_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1029_ = v_r_1026_;
v_isShared_1030_ = v_isSharedCheck_1037_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v_r_1026_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1037_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
lean_inc(v_a_1027_);
if (v_isShared_1030_ == 0)
{
lean_ctor_set_tag(v___x_1029_, 1);
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
lean_object* v___y_1033_; uint8_t v___y_1034_; uint8_t v_tag_1035_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(v___y_985_, v_isExporting_993_, v___x_1009_, v___y_983_, v___x_1021_, v___x_1032_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
lean_dec_ref(v___x_1032_);
lean_dec(v___y_1033_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v_a_1027_, v_tag_1035_};
return _res;
}
}
}
else
{
lean_object* v_a_1038_; lean_object* v___x_1039_; lean_object* v___y_1040_; uint8_t v___y_1041_; uint8_t v_tag_1042_; 
v_a_1038_ = lean_ctor_get(v_r_1026_, 0);
lean_inc(v_a_1038_);
lean_dec_ref_known(v_r_1026_, 1);
v___x_1039_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_AbstractNestedProofs_isNonTrivialProof_spec__1_spec__1___redArg___lam__0(v___y_985_, v_isExporting_993_, v___x_1009_, v___y_983_, v___x_1021_, v___x_1039_);
v___y_1040_ = _res.v0;
v___y_1041_ = _res.v1;
}
lean_dec(v___y_1040_);
v_tag_1042_ = 1;
struct lean_results_1 _res = {v_a_1038_, v_tag_1042_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg___boxed(lean_object* v_x_1053_, lean_object* v_isExporting_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_){
_start:
{
uint8_t v_isExporting_boxed_1062_; uint8_t v___y_26251__boxed_1063_; lean_object* v_res_1064_; 
v_isExporting_boxed_1062_ = lean_unbox(v_isExporting_1054_);
v___y_26251__boxed_1063_ = lean_unbox(v___y_1055_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg(v_x_1053_, v_isExporting_boxed_1062_, v___y_26251__boxed_1063_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v_res_1064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1064_, 0, _res.v0);
}
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg(lean_object* v_x_1065_, uint8_t v_when_1066_, uint8_t v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
if (v_when_1066_ == 0)
{
lean_object* v___x_1074_; lean_object* v___x_1075_; 
v___x_1074_ = lean_box(v___y_1067_);
lean_inc(v___y_1072_);
lean_inc_ref(v___y_1071_);
lean_inc(v___y_1070_);
lean_inc_ref(v___y_1069_);
lean_inc(v___y_1068_);
v___x_1075_ = lean_apply_7(v_x_1065_, v___x_1074_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1075_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1075_);
lean_dec_ref(v___x_1075_);
return _res;
}
else
{
uint8_t v___x_1076_; 
v___x_1076_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg(v_x_1065_, v___x_1076_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg___boxed(lean_object* v_x_1079_, lean_object* v_when_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_){
_start:
{
uint8_t v_when_boxed_1088_; uint8_t v___y_26380__boxed_1089_; lean_object* v_res_1090_; 
v_when_boxed_1088_ = lean_unbox(v_when_1080_);
v___y_26380__boxed_1089_ = lean_unbox(v___y_1081_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg(v_x_1079_, v_when_boxed_1088_, v___y_26380__boxed_1089_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8(lean_object* v_proof_1091_, uint8_t v_cache_1092_, lean_object* v_postprocessType_1093_, uint8_t v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v___f_1101_; uint8_t v___x_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
lean_inc_ref(v_proof_1091_);
v___f_1101_ = lean_alloc_closure((void*)(l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___lam__0___boxed), 8, 1);
lean_closure_set(v___f_1101_, 0, v_proof_1091_);
v___x_1102_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg(v___f_1101_, v___x_1102_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v___y_1105_; uint8_t v___y_1106_; 
{
struct lean_results_1 _res = l_Lean_Core_betaReduce(v___y_1103_, v___y_1098_, v___y_1099_);
v___y_1105_ = _res.v0;
v___y_1106_ = _res.v1;
}
if (v___y_1106_ == 0)
{
lean_object* v___y_1107_; uint8_t v___y_1108_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce(v___y_1105_, v___x_1102_, v___x_1102_, v___x_1102_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = lean_box(v___y_1094_);
lean_inc(v___y_1099_);
lean_inc_ref(v___y_1098_);
lean_inc(v___y_1097_);
lean_inc_ref(v___y_1096_);
lean_inc(v___y_1095_);
v___x_1110_ = lean_apply_8(v_postprocessType_1093_, v___y_1107_, v___x_1109_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, lean_box(0));
if (lean_ptr_tag(v___x_1110_) == 0)
{
lean_object* v_a_1111_; uint8_t v___y_1113_; 
v_a_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_a_1111_);
lean_dec_ref_known(v___x_1110_, 1);
if (v_cache_1092_ == 0)
{
v___y_1113_ = v_cache_1092_;
goto v___jp_1112_;
}
else
{
uint8_t v___x_1117_; 
v___x_1117_ = l_Lean_Expr_hasSorry(v_proof_1091_);
if (v___x_1117_ == 0)
{
v___y_1113_ = v_cache_1092_;
goto v___jp_1112_;
}
else
{
uint8_t v___x_1118_; 
v___x_1118_ = 0;
v___y_1113_ = v___x_1118_;
goto v___jp_1112_;
}
}
v___jp_1112_:
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_box(0);
return l_Lean_Meta_mkAuxTheorem(v_a_1111_, v_proof_1091_, v___x_1102_, v___x_1114_, v___y_1113_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_);
}
}
else
{
lean_dec_ref(v_proof_1091_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1110_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1110_);
lean_dec_ref(v___x_1110_);
return _res;
}
}
else
{
lean_dec_ref(v_postprocessType_1093_);
lean_dec_ref(v_proof_1091_);
struct lean_results_1 _res = {v___y_1107_, v___y_1108_};
return _res;
}
}
else
{
lean_dec_ref(v_postprocessType_1093_);
lean_dec_ref(v_proof_1091_);
struct lean_results_1 _res = {v___y_1105_, v___y_1106_};
return _res;
}
}
else
{
lean_dec_ref(v_postprocessType_1093_);
lean_dec_ref(v_proof_1091_);
struct lean_results_1 _res = {v___y_1103_, v___y_1104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8___boxed(lean_object* v_proof_1119_, lean_object* v_cache_1120_, lean_object* v_postprocessType_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_){
_start:
{
uint8_t v_cache_boxed_1129_; uint8_t v___y_26419__boxed_1130_; lean_object* v_res_1131_; 
v_cache_boxed_1129_ = lean_unbox(v_cache_1120_);
v___y_26419__boxed_1130_ = lean_unbox(v___y_1122_);
{
struct lean_results_1 _res = l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8(v_proof_1119_, v_cache_boxed_1129_, v_postprocessType_1121_, v___y_26419__boxed_1130_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v_res_1131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1131_, 0, _res.v0);
}
lean_dec(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v___y_1123_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg(lean_object* v_a_1132_, lean_object* v_x_1133_){
_start:
{
if (!lean_is_scalar(v_x_1133_))
{
lean_object* v_key_1135_; lean_object* v_value_1136_; lean_object* v_tail_1137_; uint8_t v___x_1138_; 
v_key_1135_ = lean_ctor_get(v_x_1133_, 0);
v_value_1136_ = lean_ctor_get(v_x_1133_, 1);
v_tail_1137_ = lean_ctor_get(v_x_1133_, 2);
v___x_1138_ = l_Lean_ExprStructEq_beq(v_key_1135_, v_a_1132_);
if (v___x_1138_ == 0)
{
v_x_1133_ = v_tail_1137_;
goto _start;
}
else
{
lean_object* v___x_1140_; 
lean_inc(v_value_1136_);
v___x_1140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1140_, 0, v_value_1136_);
return v___x_1140_;
}
}
else
{
lean_object* v___x_1134_; 
v___x_1134_ = lean_box(0);
return v___x_1134_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg___boxed(lean_object* v_a_1141_, lean_object* v_x_1142_){
_start:
{
lean_object* v_res_1143_; 
v_res_1143_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg(v_a_1141_, v_x_1142_);
lean_dec(v_x_1142_);
lean_dec_ref(v_a_1141_);
return v_res_1143_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg(lean_object* v_m_1144_, lean_object* v_a_1145_){
_start:
{
lean_object* v_buckets_1146_; lean_object* v___x_1147_; uint64_t v___x_1148_; uint64_t v___x_1149_; uint64_t v___x_1150_; uint64_t v_fold_1151_; uint64_t v___x_1152_; uint64_t v___x_1153_; uint64_t v___x_1154_; size_t v___x_1155_; size_t v___x_1156_; size_t v___x_1157_; size_t v___x_1158_; size_t v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; 
v_buckets_1146_ = lean_ctor_get(v_m_1144_, 1);
v___x_1147_ = lean_array_get_size(v_buckets_1146_);
v___x_1148_ = l_Lean_ExprStructEq_hash(v_a_1145_);
v___x_1149_ = 32ULL;
v___x_1150_ = lean_uint64_shift_right(v___x_1148_, v___x_1149_);
v_fold_1151_ = lean_uint64_xor(v___x_1148_, v___x_1150_);
v___x_1152_ = 16ULL;
v___x_1153_ = lean_uint64_shift_right(v_fold_1151_, v___x_1152_);
v___x_1154_ = lean_uint64_xor(v_fold_1151_, v___x_1153_);
v___x_1155_ = lean_uint64_to_usize(v___x_1154_);
v___x_1156_ = lean_usize_of_nat(v___x_1147_);
v___x_1157_ = ((size_t)1ULL);
v___x_1158_ = lean_usize_sub(v___x_1156_, v___x_1157_);
v___x_1159_ = lean_usize_land(v___x_1155_, v___x_1158_);
v___x_1160_ = lean_array_uget_borrowed(v_buckets_1146_, v___x_1159_);
v___x_1161_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg(v_a_1145_, v___x_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg___boxed(lean_object* v_m_1162_, lean_object* v_a_1163_){
_start:
{
lean_object* v_res_1164_; 
v_res_1164_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg(v_m_1162_, v_a_1163_);
lean_dec_ref(v_a_1163_);
lean_dec_ref(v_m_1162_);
return v_res_1164_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2(lean_object* v_as_1165_, size_t v_sz_1166_, size_t v_i_1167_, lean_object* v_b_1168_, uint8_t v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
lean_object* v_a_1177_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___y_1186_; lean_object* v___y_1187_; uint8_t v___x_1191_; 
v___x_1191_ = lean_usize_dec_lt(v_i_1167_, v_sz_1166_);
if (v___x_1191_ == 0)
{
uint8_t v_tag_1192_; 
v_tag_1192_ = 0;
struct lean_results_1 _res = {v_b_1168_, v_tag_1192_};
return _res;
}
else
{
lean_object* v_a_1193_; lean_object* v___x_1194_; lean_object* v_localDecl_1196_; lean_object* v___y_1204_; uint8_t v___y_1205_; 
v_a_1193_ = lean_array_uget_borrowed(v_as_1165_, v_i_1167_);
v___x_1194_ = l_Lean_Expr_fvarId_x21(v_a_1193_);
lean_inc(v___x_1194_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v___x_1194_, v___y_1171_, v___y_1173_, v___y_1174_);
v___y_1204_ = _res.v0;
v___y_1205_ = _res.v1;
}
if (v___y_1205_ == 0)
{
lean_object* v___x_1206_; lean_object* v___y_1207_; uint8_t v___y_1208_; 
v___x_1206_ = l_Lean_LocalDecl_type(v___y_1204_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v___x_1206_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v___y_1207_ = _res.v0;
v___y_1208_ = _res.v1;
}
if (v___y_1208_ == 0)
{
lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1209_ = l_Lean_LocalDecl_setType(v___y_1204_, v___y_1207_);
v___x_1210_ = l_Lean_LocalDecl_value_x3f(v___x_1209_, v___x_1191_);
if (!lean_is_scalar(v___x_1210_))
{
lean_object* v_val_1211_; lean_object* v___y_1212_; uint8_t v___y_1213_; 
v_val_1211_ = lean_ctor_get(v___x_1210_, 0);
lean_inc(v_val_1211_);
lean_dec_ref_known(v___x_1210_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_val_1211_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v___y_1212_ = _res.v0;
v___y_1213_ = _res.v1;
}
if (v___y_1213_ == 0)
{
lean_object* v___x_1214_; 
v___x_1214_ = l_Lean_LocalDecl_setValue(v___x_1209_, v___y_1212_);
v_localDecl_1196_ = v___x_1214_;
goto v___jp_1195_;
}
else
{
uint8_t v_tag_1215_; 
lean_dec_ref(v___x_1209_);
lean_dec(v___x_1194_);
lean_dec_ref(v_b_1168_);
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___y_1212_, v_tag_1215_};
return _res;
}
}
else
{
v_localDecl_1196_ = v___x_1209_;
goto v___jp_1195_;
}
}
else
{
uint8_t v_tag_1216_; 
lean_dec(v___y_1204_);
lean_dec(v___x_1194_);
lean_dec_ref(v_b_1168_);
v_tag_1216_ = 1;
struct lean_results_1 _res = {v___y_1207_, v_tag_1216_};
return _res;
}
}
else
{
uint8_t v_tag_1217_; 
lean_dec(v___x_1194_);
lean_dec_ref(v_b_1168_);
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1204_, v_tag_1217_};
return _res;
}
v___jp_1195_:
{
lean_object* v_fvarIdToDecl_1197_; lean_object* v_decls_1198_; lean_object* v_auxDeclToFullName_1199_; lean_object* v___x_1200_; 
v_fvarIdToDecl_1197_ = lean_ctor_get(v_b_1168_, 0);
v_decls_1198_ = lean_ctor_get(v_b_1168_, 1);
v_auxDeclToFullName_1199_ = lean_ctor_get(v_b_1168_, 2);
v___x_1200_ = lean_local_ctx_find(v_b_1168_, v___x_1194_);
lean_dec(v___x_1194_);
if (!lean_is_scalar(v___x_1200_))
{
lean_object* v_index_1201_; lean_object* v_fvarId_1202_; lean_object* v___x_1203_; 
lean_inc(v_auxDeclToFullName_1199_);
lean_inc_ref(v_decls_1198_);
lean_inc_ref(v_fvarIdToDecl_1197_);
lean_dec_ref_known(v___x_1200_, 1);
lean_dec_ref(v_b_1168_);
v_index_1201_ = lean_ctor_get(v_localDecl_1196_, 0);
lean_inc(v_index_1201_);
v_fvarId_1202_ = lean_ctor_get(v_localDecl_1196_, 1);
lean_inc_ref(v_localDecl_1196_);
lean_inc(v_fvarId_1202_);
v___x_1203_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1___redArg(v_fvarIdToDecl_1197_, v_fvarId_1202_, v_localDecl_1196_);
v___y_1183_ = v_auxDeclToFullName_1199_;
v___y_1184_ = v_decls_1198_;
v___y_1185_ = v_localDecl_1196_;
v___y_1186_ = v___x_1203_;
v___y_1187_ = v_index_1201_;
goto v___jp_1182_;
}
else
{
lean_dec_ref(v_localDecl_1196_);
v_a_1177_ = v_b_1168_;
goto v___jp_1176_;
}
}
}
v___jp_1176_:
{
size_t v___x_1178_; size_t v___x_1179_; 
v___x_1178_ = ((size_t)1ULL);
v___x_1179_ = lean_usize_add(v_i_1167_, v___x_1178_);
v_i_1167_ = v___x_1179_;
v_b_1168_ = v_a_1177_;
goto _start;
}
v___jp_1182_:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; 
v___x_1188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1188_, 0, v___y_1185_);
v___x_1189_ = l_Lean_PersistentArray_set___redArg(v___y_1184_, v___y_1187_, v___x_1188_);
lean_dec(v___y_1187_);
v___x_1190_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1190_, 0, v___y_1186_);
lean_ctor_set(v___x_1190_, 1, v___x_1189_);
lean_ctor_set(v___x_1190_, 2, v___y_1183_);
v_a_1177_ = v___x_1190_;
goto v___jp_1176_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__0(lean_object* v_xs_1218_, lean_object* v_k_1219_, uint8_t v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_lctx_1227_; lean_object* v_localInstances_1228_; size_t v_sz_1229_; size_t v___x_1230_; lean_object* v___y_1231_; uint8_t v___y_1232_; 
v_lctx_1227_ = lean_ctor_get(v___y_1222_, 2);
v_localInstances_1228_ = lean_ctor_get(v___y_1222_, 3);
v_sz_1229_ = lean_array_size(v_xs_1218_);
v___x_1230_ = ((size_t)0ULL);
lean_inc_ref(v_lctx_1227_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2(v_xs_1218_, v_sz_1229_, v___x_1230_, v_lctx_1227_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
v___y_1231_ = _res.v0;
v___y_1232_ = _res.v1;
}
if (v___y_1232_ == 0)
{
lean_inc_ref(v_localInstances_1228_);
return l_Lean_Meta_withLCtx___at___00Lean_Meta_AbstractNestedProofs_visit_spec__3___redArg(v___y_1231_, v_localInstances_1228_, v_k_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_);
}
else
{
uint8_t v_tag_1235_; 
lean_dec_ref(v_k_1219_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1231_, v_tag_1235_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__0___boxed(lean_object* v_xs_1236_, lean_object* v_k_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_){
_start:
{
uint8_t v___y_26642__boxed_1245_; lean_object* v_res_1246_; 
v___y_26642__boxed_1245_ = lean_unbox(v___y_1238_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__0(v_xs_1236_, v_k_1237_, v___y_26642__boxed_1245_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_);
v_res_1246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1246_, 0, _res.v0);
}
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v_xs_1236_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0(size_t v_sz_1248_, size_t v_i_1249_, lean_object* v_bs_1250_, uint8_t v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
uint8_t v___x_1258_; 
v___x_1258_ = lean_usize_dec_lt(v_i_1249_, v_sz_1248_);
if (v___x_1258_ == 0)
{
uint8_t v_tag_1259_; 
v_tag_1259_ = 0;
struct lean_results_1 _res = {v_bs_1250_, v_tag_1259_};
return _res;
}
else
{
lean_object* v_v_1260_; lean_object* v___x_1261_; lean_object* v_bs_x27_1262_; lean_object* v___y_1263_; uint8_t v___y_1264_; 
v_v_1260_ = lean_array_uget(v_bs_1250_, v_i_1249_);
v___x_1261_ = lean_unsigned_to_nat(0u);
v_bs_x27_1262_ = lean_array_uset(v_bs_1250_, v_i_1249_, v___x_1261_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_v_1260_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_);
v___y_1263_ = _res.v0;
v___y_1264_ = _res.v1;
}
if (v___y_1264_ == 0)
{
size_t v___x_1265_; size_t v___x_1266_; lean_object* v___x_1267_; 
v___x_1265_ = ((size_t)1ULL);
v___x_1266_ = lean_usize_add(v_i_1249_, v___x_1265_);
v___x_1267_ = lean_array_uset(v_bs_x27_1262_, v_i_1249_, v___y_1263_);
v_i_1249_ = v___x_1266_;
v_bs_1250_ = v___x_1267_;
goto _start;
}
else
{
uint8_t v_tag_1270_; 
lean_dec_ref(v_bs_x27_1262_);
v_tag_1270_ = 1;
struct lean_results_1 _res = {v___y_1263_, v_tag_1270_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__3___boxed(lean_object* v___y_1280_, lean_object* v___f_1281_, lean_object* v_xs_1282_, lean_object* v_b_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_){
_start:
{
uint8_t v___y_26592__boxed_1291_; uint8_t v___y_26594__boxed_1292_; lean_object* v_res_1293_; 
v___y_26592__boxed_1291_ = lean_unbox(v___y_1280_);
v___y_26594__boxed_1292_ = lean_unbox(v___y_1284_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__3(v___y_26592__boxed_1291_, v___f_1281_, v_xs_1282_, v_b_1283_, v___y_26594__boxed_1292_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
v_res_1293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1293_, 0, _res.v0);
}
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1286_);
lean_dec(v___y_1285_);
return v_res_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__6(lean_object* v_b_1294_, lean_object* v_xs_1295_, uint8_t v___y_1296_, uint8_t v___x_1297_, uint8_t v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_){
_start:
{
lean_object* v___y_1305_; uint8_t v___y_1306_; 
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_b_1294_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
v___y_1305_ = _res.v0;
v___y_1306_ = _res.v1;
}
if (v___y_1306_ == 0)
{
uint8_t v___x_1307_; 
v___x_1307_ = 1;
return l_Lean_Meta_mkForallFVars(v_xs_1295_, v___y_1305_, v___y_1296_, v___x_1297_, v___x_1297_, v___x_1307_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_);
}
else
{
struct lean_results_1 _res = {v___y_1305_, v___y_1306_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__6___boxed(lean_object* v_b_1310_, lean_object* v_xs_1311_, lean_object* v___y_1312_, lean_object* v___x_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
uint8_t v___y_26628__boxed_1321_; uint8_t v___x_26629__boxed_1322_; uint8_t v___y_26630__boxed_1323_; lean_object* v_res_1324_; 
v___y_26628__boxed_1321_ = lean_unbox(v___y_1312_);
v___x_26629__boxed_1322_ = lean_unbox(v___x_1313_);
v___y_26630__boxed_1323_ = lean_unbox(v___y_1314_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__6(v_b_1310_, v_xs_1311_, v___y_26628__boxed_1321_, v___x_26629__boxed_1322_, v___y_26630__boxed_1323_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec_ref(v_xs_1311_);
return v_res_1324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__4(uint8_t v___y_1325_, uint8_t v___x_1326_, lean_object* v___f_1327_, lean_object* v_xs_1328_, lean_object* v_b_1329_, uint8_t v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___f_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; 
v___x_1337_ = lean_box(v___y_1325_);
v___x_1338_ = lean_box(v___x_1326_);
lean_inc_ref(v_xs_1328_);
v___f_1339_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__6___boxed), 11, 4);
lean_closure_set(v___f_1339_, 0, v_b_1329_);
lean_closure_set(v___f_1339_, 1, v_xs_1328_);
lean_closure_set(v___f_1339_, 2, v___x_1337_);
lean_closure_set(v___f_1339_, 3, v___x_1338_);
v___x_1340_ = lean_box(v___y_1330_);
lean_inc(v___y_1335_);
lean_inc_ref(v___y_1334_);
lean_inc(v___y_1333_);
lean_inc_ref(v___y_1332_);
lean_inc(v___y_1331_);
v___x_1341_ = lean_apply_9(v___f_1327_, v_xs_1328_, v___f_1339_, v___x_1340_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1341_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1341_);
lean_dec_ref(v___x_1341_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__4___boxed(lean_object* v___y_1342_, lean_object* v___x_1343_, lean_object* v___f_1344_, lean_object* v_xs_1345_, lean_object* v_b_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_){
_start:
{
uint8_t v___y_26603__boxed_1354_; uint8_t v___x_26604__boxed_1355_; uint8_t v___y_26606__boxed_1356_; lean_object* v_res_1357_; 
v___y_26603__boxed_1354_ = lean_unbox(v___y_1342_);
v___x_26604__boxed_1355_ = lean_unbox(v___x_1343_);
v___y_26606__boxed_1356_ = lean_unbox(v___y_1347_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__4(v___y_26603__boxed_1354_, v___x_26604__boxed_1355_, v___f_1344_, v_xs_1345_, v_b_1346_, v___y_26606__boxed_1356_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v___y_1348_);
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__1(lean_object* v_f_1358_, lean_object* v_args_1359_, uint8_t v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_){
_start:
{
lean_object* v___y_1367_; uint8_t v___y_1368_; 
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_f_1358_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
if (v___y_1368_ == 0)
{
size_t v_sz_1369_; size_t v___x_1370_; lean_object* v___y_1371_; uint8_t v___y_1372_; 
v_sz_1369_ = lean_array_size(v_args_1359_);
v___x_1370_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0(v_sz_1369_, v___x_1370_, v_args_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_);
v___y_1371_ = _res.v0;
v___y_1372_ = _res.v1;
}
if (v___y_1372_ == 0)
{
lean_object* v___x_1373_; uint8_t v_tag_1374_; 
v___x_1373_ = l_Lean_mkAppN(v___y_1367_, v___y_1371_);
lean_dec(v___y_1371_);
v_tag_1374_ = 0;
struct lean_results_1 _res = {v___x_1373_, v_tag_1374_};
return _res;
}
else
{
uint8_t v_tag_1375_; 
lean_dec(v___y_1367_);
v_tag_1375_ = 1;
struct lean_results_1 _res = {v___y_1371_, v_tag_1375_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1359_);
struct lean_results_1 _res = {v___y_1367_, v___y_1368_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___boxed(lean_object* v_e_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
uint8_t v_a_boxed_1384_; lean_object* v_res_1385_; 
v_a_boxed_1384_ = lean_unbox(v_a_1377_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_e_1376_, v_a_boxed_1384_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
v_res_1385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1385_, 0, _res.v0);
}
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
lean_dec(v_a_1378_);
return v_res_1385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit(lean_object* v_e_1386_, uint8_t v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_){
_start:
{
lean_object* v_a_1395_; lean_object* v___y_1401_; lean_object* v___f_1403_; lean_object* v___x_1404_; lean_object* v___y_1405_; uint8_t v___y_1406_; 
v___f_1403_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__0___boxed), 9, 0);
v___x_1404_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_visit___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1404_, v_a_1391_, v_a_1392_);
v___y_1405_ = _res.v0;
v___y_1406_ = _res.v1;
}
if (v___y_1406_ == 0)
{
uint8_t v___x_1407_; 
lean_dec(v___y_1405_);
v___x_1407_ = l_Lean_Expr_isAtomic(v_e_1386_);
if (v___x_1407_ == 0)
{
uint8_t v___x_1408_; lean_object* v___x_1409_; lean_object* v___y_1411_; lean_object* v___x_1424_; 
v___x_1408_ = 1;
v___x_1409_ = lean_st_ref_get(v_a_1388_);
v___x_1424_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg(v___x_1409_, v_e_1386_);
lean_dec(v___x_1409_);
if (!lean_is_scalar(v___x_1424_))
{
lean_object* v_val_1473_; uint8_t v_tag_1474_; 
lean_dec_ref(v___f_1403_);
lean_dec_ref(v_e_1386_);
v_val_1473_ = lean_ctor_get(v___x_1424_, 0);
lean_inc(v_val_1473_);
lean_dec_ref_known(v___x_1424_, 1);
v_tag_1474_ = 0;
struct lean_results_1 _res = {v_val_1473_, v_tag_1474_};
return _res;
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; uint8_t v___x_1427_; 
v___x_1425_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_visit___closed__3));
v___x_1426_ = lean_unsigned_to_nat(4u);
v___x_1427_ = l_Lean_Expr_isAppOfArity(v_e_1386_, v___x_1425_, v___x_1426_);
if (v___x_1427_ == 0)
{
lean_object* v___x_1428_; uint8_t v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_visit___closed__5));
v___x_1429_ = l_Lean_Expr_isAppOfArity(v_e_1386_, v___x_1428_, v___x_1426_);
if (v___x_1429_ == 0)
{
lean_object* v___y_1430_; uint8_t v___y_1431_; 
lean_inc_ref(v_e_1386_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof(v_e_1386_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
uint8_t v___y_1433_; uint8_t v___x_1468_; 
v___x_1468_ = lean_unbox(v___y_1430_);
lean_dec(v___y_1430_);
if (v___x_1468_ == 0)
{
v___y_1433_ = v___x_1429_;
goto v___jp_1432_;
}
else
{
uint8_t v___x_1469_; 
v___x_1469_ = l_Lean_Expr_hasSorry(v_e_1386_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_dec_ref(v___f_1403_);
v___x_1470_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___boxed), 8, 0);
lean_inc_ref(v_e_1386_);
{
struct lean_results_1 _res = l_Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8(v_e_1386_, v_a_1387_, v___x_1470_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1471_, 0, _res.v0);
}
v___y_1401_ = v___x_1471_;
goto v___jp_1400_;
}
else
{
v___y_1433_ = v___x_1429_;
goto v___jp_1432_;
}
}
v___jp_1432_:
{
switch(lean_ptr_tag(v_e_1386_))
{
case 6:
{
lean_object* v___x_1434_; lean_object* v___f_1435_; lean_object* v___x_1436_; 
v___x_1434_ = lean_box(v___y_1433_);
v___f_1435_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__3___boxed), 11, 2);
lean_closure_set(v___f_1435_, 0, v___x_1434_);
lean_closure_set(v___f_1435_, 1, v___f_1403_);
lean_inc_ref(v_e_1386_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(v_e_1386_, v___f_1435_, v___y_1433_, v___x_1408_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1436_, 0, _res.v0);
}
v___y_1401_ = v___x_1436_;
goto v___jp_1400_;
}
case 8:
{
lean_object* v___x_1437_; lean_object* v___f_1438_; lean_object* v___x_1439_; 
v___x_1437_ = lean_box(v___y_1433_);
v___f_1438_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__3___boxed), 11, 2);
lean_closure_set(v___f_1438_, 0, v___x_1437_);
lean_closure_set(v___f_1438_, 1, v___f_1403_);
lean_inc_ref(v_e_1386_);
{
struct lean_results_1 _res = l_Lean_Meta_lambdaLetTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__6___redArg(v_e_1386_, v___f_1438_, v___y_1433_, v___x_1408_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1439_, 0, _res.v0);
}
v___y_1401_ = v___x_1439_;
goto v___jp_1400_;
}
case 7:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___f_1442_; lean_object* v___x_1443_; 
v___x_1440_ = lean_box(v___y_1433_);
v___x_1441_ = lean_box(v___x_1408_);
v___f_1442_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__4___boxed), 12, 3);
lean_closure_set(v___f_1442_, 0, v___x_1440_);
lean_closure_set(v___f_1442_, 1, v___x_1441_);
lean_closure_set(v___f_1442_, 2, v___f_1403_);
lean_inc_ref(v_e_1386_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00Lean_Meta_AbstractNestedProofs_visit_spec__7___redArg(v_e_1386_, v___f_1442_, v___y_1433_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1443_, 0, _res.v0);
}
v___y_1401_ = v___x_1443_;
goto v___jp_1400_;
}
case 10:
{
lean_object* v_data_1444_; lean_object* v_expr_1445_; lean_object* v___y_1446_; uint8_t v___y_1447_; 
lean_dec_ref(v___f_1403_);
v_data_1444_ = lean_ctor_get(v_e_1386_, 0);
v_expr_1445_ = lean_ctor_get(v_e_1386_, 1);
lean_inc_ref(v_expr_1445_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_expr_1445_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
size_t v___x_1448_; size_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1448_ = lean_ptr_addr(v_expr_1445_);
v___x_1449_ = lean_ptr_addr(v___y_1446_);
v___x_1450_ = lean_usize_dec_eq(v___x_1448_, v___x_1449_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1451_; 
lean_inc(v_data_1444_);
v___x_1451_ = l_Lean_Expr_mdata___override(v_data_1444_, v___y_1446_);
v_a_1395_ = v___x_1451_;
goto v___jp_1394_;
}
else
{
lean_dec(v___y_1446_);
lean_inc_ref(v_e_1386_);
v_a_1395_ = v_e_1386_;
goto v___jp_1394_;
}
}
else
{
lean_dec_ref_known(v_e_1386_, 2);
struct lean_results_1 _res = {v___y_1446_, v___y_1447_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1452_; lean_object* v_idx_1453_; lean_object* v_struct_1454_; lean_object* v___y_1455_; uint8_t v___y_1456_; 
lean_dec_ref(v___f_1403_);
v_typeName_1452_ = lean_ctor_get(v_e_1386_, 0);
v_idx_1453_ = lean_ctor_get(v_e_1386_, 1);
v_struct_1454_ = lean_ctor_get(v_e_1386_, 2);
lean_inc_ref(v_struct_1454_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_struct_1454_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___y_1455_ = _res.v0;
v___y_1456_ = _res.v1;
}
if (v___y_1456_ == 0)
{
size_t v___x_1457_; size_t v___x_1458_; uint8_t v___x_1459_; 
v___x_1457_ = lean_ptr_addr(v_struct_1454_);
v___x_1458_ = lean_ptr_addr(v___y_1455_);
v___x_1459_ = lean_usize_dec_eq(v___x_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; 
lean_inc(v_idx_1453_);
lean_inc(v_typeName_1452_);
v___x_1460_ = l_Lean_Expr_proj___override(v_typeName_1452_, v_idx_1453_, v___y_1455_);
v_a_1395_ = v___x_1460_;
goto v___jp_1394_;
}
else
{
lean_dec(v___y_1455_);
lean_inc_ref(v_e_1386_);
v_a_1395_ = v_e_1386_;
goto v___jp_1394_;
}
}
else
{
lean_dec_ref_known(v_e_1386_, 3);
struct lean_results_1 _res = {v___y_1455_, v___y_1456_};
return _res;
}
}
case 5:
{
lean_object* v___x_1461_; uint8_t v___x_1462_; 
lean_dec_ref(v___f_1403_);
v___x_1461_ = l_Lean_Expr_getAppFn(v_e_1386_);
v___x_1462_ = l_Lean_Expr_isApp(v_e_1386_);
if (v___x_1462_ == 0)
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4));
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__1(v___x_1461_, v___x_1463_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1464_, 0, _res.v0);
}
v___y_1401_ = v___x_1464_;
goto v___jp_1400_;
}
else
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1465_ = l_Lean_Expr_getAppNumArgs(v_e_1386_);
v___x_1466_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1465_, v_e_1386_);
lean_dec(v___x_1465_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__1(v___x_1461_, v___x_1466_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___x_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1467_, 0, _res.v0);
}
v___y_1401_ = v___x_1467_;
goto v___jp_1400_;
}
}
default: 
{
lean_dec_ref(v___f_1403_);
lean_inc_ref(v_e_1386_);
v_a_1395_ = v_e_1386_;
goto v___jp_1394_;
}
}
}
}
else
{
uint8_t v_tag_1472_; 
lean_dec_ref(v___f_1403_);
lean_dec_ref(v_e_1386_);
v_tag_1472_ = 1;
struct lean_results_1 _res = {v___y_1430_, v_tag_1472_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1403_);
goto v___jp_1419_;
}
}
else
{
lean_dec_ref(v___f_1403_);
goto v___jp_1419_;
}
}
v___jp_1410_:
{
size_t v_sz_1412_; size_t v___x_1413_; lean_object* v___y_1414_; uint8_t v___y_1415_; 
v_sz_1412_ = lean_array_size(v___y_1411_);
v___x_1413_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0(v_sz_1412_, v___x_1413_, v___y_1411_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_);
v___y_1414_ = _res.v0;
v___y_1415_ = _res.v1;
}
if (v___y_1415_ == 0)
{
lean_object* v___x_1416_; lean_object* v___x_1417_; 
v___x_1416_ = l_Lean_Expr_getAppFn(v_e_1386_);
v___x_1417_ = l_Lean_mkAppN(v___x_1416_, v___y_1414_);
lean_dec(v___y_1414_);
v_a_1395_ = v___x_1417_;
goto v___jp_1394_;
}
else
{
uint8_t v_tag_1418_; 
lean_dec_ref(v_e_1386_);
v_tag_1418_ = 1;
struct lean_results_1 _res = {v___y_1414_, v_tag_1418_};
return _res;
}
}
v___jp_1419_:
{
uint8_t v___x_1420_; 
v___x_1420_ = l_Lean_Expr_isApp(v_e_1386_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
v___x_1421_ = ((lean_object*)(l_Lean_Meta_AbstractNestedProofs_isNonTrivialProof___lam__0___closed__4));
v___y_1411_ = v___x_1421_;
goto v___jp_1410_;
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1422_ = l_Lean_Expr_getAppNumArgs(v_e_1386_);
v___x_1423_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1422_, v_e_1386_);
lean_dec(v___x_1422_);
v___y_1411_ = v___x_1423_;
goto v___jp_1410_;
}
}
}
else
{
uint8_t v_tag_1475_; 
lean_dec_ref(v___f_1403_);
v_tag_1475_ = 0;
struct lean_results_1 _res = {v_e_1386_, v_tag_1475_};
return _res;
}
}
else
{
uint8_t v_tag_1476_; 
lean_dec_ref(v___f_1403_);
lean_dec_ref(v_e_1386_);
v_tag_1476_ = 1;
struct lean_results_1 _res = {v___y_1405_, v_tag_1476_};
return _res;
}
v___jp_1394_:
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; uint8_t v_tag_1399_; 
v___x_1396_ = lean_st_ref_take(v_a_1388_);
lean_inc_ref(v_a_1395_);
v___x_1397_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4___redArg(v___x_1396_, v_e_1386_, v_a_1395_);
v___x_1398_ = lean_st_ref_put(v_a_1388_, v___x_1397_);
v_tag_1399_ = 0;
struct lean_results_1 _res = {v_a_1395_, v_tag_1399_};
return _res;
}
v___jp_1400_:
{
if (lean_ptr_tag(v___y_1401_) == 0)
{
lean_object* v_a_1402_; 
v_a_1402_ = lean_ctor_get(v___y_1401_, 0);
lean_inc(v_a_1402_);
lean_dec_ref_known(v___y_1401_, 1);
v_a_1395_ = v_a_1402_;
goto v___jp_1394_;
}
else
{
lean_dec_ref(v_e_1386_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1401_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1401_);
lean_dec_ref(v___y_1401_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__2(lean_object* v_b_1477_, lean_object* v_xs_1478_, uint8_t v___y_1479_, uint8_t v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v___y_1487_; uint8_t v___y_1488_; 
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_b_1477_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
v___y_1487_ = _res.v0;
v___y_1488_ = _res.v1;
}
if (v___y_1488_ == 0)
{
uint8_t v___x_1489_; 
v___x_1489_ = 1;
return l_Lean_Meta_mkLambdaFVars(v_xs_1478_, v___y_1487_, v___y_1479_, v___y_1479_, v___y_1479_, v___y_1479_, v___x_1489_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
}
else
{
struct lean_results_1 _res = {v___y_1487_, v___y_1488_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__2___boxed(lean_object* v_b_1492_, lean_object* v_xs_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_){
_start:
{
uint8_t v___y_26615__boxed_1502_; uint8_t v___y_26616__boxed_1503_; lean_object* v_res_1504_; 
v___y_26615__boxed_1502_ = lean_unbox(v___y_1494_);
v___y_26616__boxed_1503_ = lean_unbox(v___y_1495_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__2(v_b_1492_, v_xs_1493_, v___y_26615__boxed_1502_, v___y_26616__boxed_1503_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_);
v_res_1504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1504_, 0, _res.v0);
}
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v_xs_1493_);
return v_res_1504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_AbstractNestedProofs_visit___lam__3(uint8_t v___y_1505_, lean_object* v___f_1506_, lean_object* v_xs_1507_, lean_object* v_b_1508_, uint8_t v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; lean_object* v___f_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v___x_1516_ = lean_box(v___y_1505_);
lean_inc_ref(v_xs_1507_);
v___f_1517_ = lean_alloc_closure((void*)(l_Lean_Meta_AbstractNestedProofs_visit___lam__2___boxed), 10, 3);
lean_closure_set(v___f_1517_, 0, v_b_1508_);
lean_closure_set(v___f_1517_, 1, v_xs_1507_);
lean_closure_set(v___f_1517_, 2, v___x_1516_);
v___x_1518_ = lean_box(v___y_1509_);
lean_inc(v___y_1514_);
lean_inc_ref(v___y_1513_);
lean_inc(v___y_1512_);
lean_inc_ref(v___y_1511_);
lean_inc(v___y_1510_);
v___x_1519_ = lean_apply_9(v___f_1506_, v_xs_1507_, v___f_1517_, v___x_1518_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1519_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1519_);
lean_dec_ref(v___x_1519_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_AbstractNestedProofs_visit___lam__1___boxed(lean_object* v_f_1520_, lean_object* v_args_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v___y_26655__boxed_1529_; lean_object* v_res_1530_; 
v___y_26655__boxed_1529_ = lean_unbox(v___y_1522_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit___lam__1(v_f_1520_, v_args_1521_, v___y_26655__boxed_1529_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v_res_1530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1530_, 0, _res.v0);
}
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
return v_res_1530_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0___boxed(lean_object* v_sz_1531_, lean_object* v_i_1532_, lean_object* v_bs_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
size_t v_sz_boxed_1541_; size_t v_i_boxed_1542_; uint8_t v___y_26670__boxed_1543_; lean_object* v_res_1544_; 
v_sz_boxed_1541_ = lean_unbox_usize(v_sz_1531_);
lean_dec(v_sz_1531_);
v_i_boxed_1542_ = lean_unbox_usize(v_i_1532_);
lean_dec(v_i_1532_);
v___y_26670__boxed_1543_ = lean_unbox(v___y_1534_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_AbstractNestedProofs_visit_spec__0(v_sz_boxed_1541_, v_i_boxed_1542_, v_bs_1533_, v___y_26670__boxed_1543_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2___boxed(lean_object* v_as_1545_, lean_object* v_sz_1546_, lean_object* v_i_1547_, lean_object* v_b_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
size_t v_sz_boxed_1556_; size_t v_i_boxed_1557_; uint8_t v___y_26688__boxed_1558_; lean_object* v_res_1559_; 
v_sz_boxed_1556_ = lean_unbox_usize(v_sz_1546_);
lean_dec(v_sz_1546_);
v_i_boxed_1557_ = lean_unbox_usize(v_i_1547_);
lean_dec(v_i_1547_);
v___y_26688__boxed_1558_ = lean_unbox(v___y_1549_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_AbstractNestedProofs_visit_spec__2(v_as_1545_, v_sz_boxed_1556_, v_i_boxed_1557_, v_b_1548_, v___y_26688__boxed_1558_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
v_res_1559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1559_, 0, _res.v0);
}
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
lean_dec(v___y_1550_);
lean_dec_ref(v_as_1545_);
return v_res_1559_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1(lean_object* v_00_u03b2_1560_, lean_object* v_x_1561_, lean_object* v_x_1562_, lean_object* v_x_1563_){
_start:
{
lean_object* v___x_1564_; 
v___x_1564_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1___redArg(v_x_1561_, v_x_1562_, v_x_1563_);
return v___x_1564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4(lean_object* v_00_u03b2_1565_, lean_object* v_m_1566_, lean_object* v_a_1567_, lean_object* v_b_1568_){
_start:
{
lean_object* v___x_1569_; 
v___x_1569_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4___redArg(v_m_1566_, v_a_1567_, v_b_1568_);
return v___x_1569_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5(lean_object* v_00_u03b2_1570_, lean_object* v_m_1571_, lean_object* v_a_1572_){
_start:
{
lean_object* v___x_1573_; 
v___x_1573_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___redArg(v_m_1571_, v_a_1572_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5___boxed(lean_object* v_00_u03b2_1574_, lean_object* v_m_1575_, lean_object* v_a_1576_){
_start:
{
lean_object* v_res_1577_; 
v_res_1577_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5(v_00_u03b2_1574_, v_m_1575_, v_a_1576_);
lean_dec_ref(v_a_1576_);
lean_dec_ref(v_m_1575_);
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1(lean_object* v_00_u03b2_1578_, lean_object* v_x_1579_, size_t v_x_1580_, size_t v_x_1581_, lean_object* v_x_1582_, lean_object* v_x_1583_){
_start:
{
lean_object* v___x_1584_; 
v___x_1584_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___redArg(v_x_1579_, v_x_1580_, v_x_1581_, v_x_1582_, v_x_1583_);
return v___x_1584_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1585_, lean_object* v_x_1586_, lean_object* v_x_1587_, lean_object* v_x_1588_, lean_object* v_x_1589_, lean_object* v_x_1590_){
_start:
{
size_t v_x_27180__boxed_1591_; size_t v_x_27181__boxed_1592_; lean_object* v_res_1593_; 
v_x_27180__boxed_1591_ = lean_unbox_usize(v_x_1587_);
lean_dec(v_x_1587_);
v_x_27181__boxed_1592_ = lean_unbox_usize(v_x_1588_);
lean_dec(v_x_1588_);
v_res_1593_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1(v_00_u03b2_1585_, v_x_1586_, v_x_27180__boxed_1591_, v_x_27181__boxed_1592_, v_x_1589_, v_x_1590_);
return v_res_1593_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5(lean_object* v_00_u03b2_1594_, lean_object* v_a_1595_, lean_object* v_x_1596_){
_start:
{
uint8_t v___x_1597_; 
v___x_1597_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___redArg(v_a_1595_, v_x_1596_);
return v___x_1597_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5___boxed(lean_object* v_00_u03b2_1598_, lean_object* v_a_1599_, lean_object* v_x_1600_){
_start:
{
uint8_t v_res_1601_; lean_object* v_r_1602_; 
v_res_1601_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__5(v_00_u03b2_1598_, v_a_1599_, v_x_1600_);
lean_dec(v_x_1600_);
lean_dec_ref(v_a_1599_);
v_r_1602_ = lean_box(v_res_1601_);
return v_r_1602_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6(lean_object* v_00_u03b2_1603_, lean_object* v_data_1604_){
_start:
{
lean_object* v___x_1605_; 
v___x_1605_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6___redArg(v_data_1604_);
return v___x_1605_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7(lean_object* v_00_u03b2_1606_, lean_object* v_a_1607_, lean_object* v_b_1608_, lean_object* v_x_1609_){
_start:
{
lean_object* v___x_1610_; 
v___x_1610_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__7___redArg(v_a_1607_, v_b_1608_, v_x_1609_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9(lean_object* v_00_u03b2_1611_, lean_object* v_a_1612_, lean_object* v_x_1613_){
_start:
{
lean_object* v___x_1614_; 
v___x_1614_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___redArg(v_a_1612_, v_x_1613_);
return v___x_1614_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1615_, lean_object* v_a_1616_, lean_object* v_x_1617_){
_start:
{
lean_object* v_res_1618_; 
v_res_1618_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_AbstractNestedProofs_visit_spec__5_spec__9(v_00_u03b2_1615_, v_a_1616_, v_x_1617_);
lean_dec(v_x_1617_);
lean_dec_ref(v_a_1616_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13(lean_object* v_00_u03b1_1619_, lean_object* v_x_1620_, uint8_t v_when_1621_, uint8_t v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___redArg(v_x_1620_, v_when_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13___boxed(lean_object* v_00_u03b1_1631_, lean_object* v_x_1632_, lean_object* v_when_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
uint8_t v_when_boxed_1641_; uint8_t v___y_27214__boxed_1642_; lean_object* v_res_1643_; 
v_when_boxed_1641_ = lean_unbox(v_when_1633_);
v___y_27214__boxed_1642_ = lean_unbox(v___y_1634_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13(v_00_u03b1_1631_, v_x_1632_, v_when_boxed_1641_, v___y_27214__boxed_1642_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
v_res_1643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1643_, 0, _res.v0);
}
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5(lean_object* v_00_u03b2_1644_, lean_object* v_n_1645_, lean_object* v_k_1646_, lean_object* v_v_1647_){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5___redArg(v_n_1645_, v_k_1646_, v_v_1647_);
return v___x_1648_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6(lean_object* v_00_u03b2_1649_, size_t v_depth_1650_, lean_object* v_keys_1651_, lean_object* v_vals_1652_, lean_object* v_heq_1653_, lean_object* v_i_1654_, lean_object* v_entries_1655_){
_start:
{
lean_object* v___x_1656_; 
v___x_1656_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___redArg(v_depth_1650_, v_keys_1651_, v_vals_1652_, v_i_1654_, v_entries_1655_);
return v___x_1656_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6___boxed(lean_object* v_00_u03b2_1657_, lean_object* v_depth_1658_, lean_object* v_keys_1659_, lean_object* v_vals_1660_, lean_object* v_heq_1661_, lean_object* v_i_1662_, lean_object* v_entries_1663_){
_start:
{
size_t v_depth_boxed_1664_; lean_object* v_res_1665_; 
v_depth_boxed_1664_ = lean_unbox_usize(v_depth_1658_);
lean_dec(v_depth_1658_);
v_res_1665_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__6(v_00_u03b2_1657_, v_depth_boxed_1664_, v_keys_1659_, v_vals_1660_, v_heq_1661_, v_i_1662_, v_entries_1663_);
lean_dec_ref(v_vals_1660_);
lean_dec_ref(v_keys_1659_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11(lean_object* v_00_u03b2_1666_, lean_object* v_i_1667_, lean_object* v_source_1668_, lean_object* v_target_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11___redArg(v_i_1667_, v_source_1668_, v_target_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17(lean_object* v_00_u03b1_1671_, lean_object* v_x_1672_, uint8_t v_isExporting_1673_, uint8_t v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___redArg(v_x_1672_, v_isExporting_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17___boxed(lean_object* v_00_u03b1_1683_, lean_object* v_x_1684_, lean_object* v_isExporting_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_){
_start:
{
uint8_t v_isExporting_boxed_1693_; uint8_t v___y_27247__boxed_1694_; lean_object* v_res_1695_; 
v_isExporting_boxed_1693_ = lean_unbox(v_isExporting_1685_);
v___y_27247__boxed_1694_ = lean_unbox(v___y_1686_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_abstractProof___at___00Lean_Meta_AbstractNestedProofs_visit_spec__8_spec__13_spec__17(v_00_u03b1_1683_, v_x_1684_, v_isExporting_boxed_1693_, v___y_27247__boxed_1694_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec(v___y_1687_);
return v_res_1695_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10(lean_object* v_00_u03b2_1696_, lean_object* v_x_1697_, lean_object* v_x_1698_, lean_object* v_x_1699_, lean_object* v_x_1700_){
_start:
{
lean_object* v___x_1701_; 
v___x_1701_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__1_spec__1_spec__5_spec__10___redArg(v_x_1697_, v_x_1698_, v_x_1699_, v_x_1700_);
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15(lean_object* v_00_u03b2_1702_, lean_object* v_x_1703_, lean_object* v_x_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_AbstractNestedProofs_visit_spec__4_spec__6_spec__11_spec__15___redArg(v_x_1703_, v_x_1704_);
return v___x_1705_;
}
}
static lean_object* _init_l_Lean_Meta_abstractNestedProofs___closed__0(void){
_start:
{
lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1706_ = lean_box(0);
v___x_1707_ = lean_unsigned_to_nat(16u);
v___x_1708_ = lean_mk_array(v___x_1707_, v___x_1706_);
return v___x_1708_;
}
}
static lean_object* _init_l_Lean_Meta_abstractNestedProofs___closed__1(void){
_start:
{
lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; 
v___x_1709_ = lean_obj_once(&l_Lean_Meta_abstractNestedProofs___closed__0, &l_Lean_Meta_abstractNestedProofs___closed__0_once, _init_l_Lean_Meta_abstractNestedProofs___closed__0);
v___x_1710_ = lean_unsigned_to_nat(0u);
v___x_1711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1710_);
lean_ctor_set(v___x_1711_, 1, v___x_1709_);
return v___x_1711_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_abstractNestedProofs(lean_object* v_e_1712_, uint8_t v_cache_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
lean_object* v___y_1719_; uint8_t v___y_1720_; 
lean_inc_ref(v_e_1712_);
{
struct lean_results_1 _res = l_Lean_Meta_isProof(v_e_1712_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1719_ = _res.v0;
v___y_1720_ = _res.v1;
}
if (v___y_1720_ == 0)
{
uint8_t v___x_1721_; 
v___x_1721_ = lean_unbox(v___y_1719_);
lean_dec(v___y_1719_);
if (v___x_1721_ == 0)
{
lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___y_1724_; uint8_t v___y_1725_; 
v___x_1722_ = lean_obj_once(&l_Lean_Meta_abstractNestedProofs___closed__1, &l_Lean_Meta_abstractNestedProofs___closed__1_once, _init_l_Lean_Meta_abstractNestedProofs___closed__1);
v___x_1723_ = lean_st_mk_ref(v___x_1722_);
{
struct lean_results_1 _res = l_Lean_Meta_AbstractNestedProofs_visit(v_e_1712_, v_cache_1713_, v___x_1723_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v___y_1724_ = _res.v0;
v___y_1725_ = _res.v1;
}
if (v___y_1725_ == 0)
{
lean_object* v___x_1726_; uint8_t v_tag_1727_; 
v___x_1726_ = lean_st_ref_get(v___x_1723_);
lean_dec(v___x_1723_);
lean_dec(v___x_1726_);
v_tag_1727_ = 0;
struct lean_results_1 _res = {v___y_1724_, v_tag_1727_};
return _res;
}
else
{
lean_dec(v___x_1723_);
struct lean_results_1 _res = {v___y_1724_, v___y_1725_};
return _res;
}
}
else
{
uint8_t v_tag_1728_; 
v_tag_1728_ = 0;
struct lean_results_1 _res = {v_e_1712_, v_tag_1728_};
return _res;
}
}
else
{
uint8_t v_tag_1729_; 
lean_dec_ref(v_e_1712_);
v_tag_1729_ = 1;
struct lean_results_1 _res = {v___y_1719_, v_tag_1729_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_abstractNestedProofs___boxed(lean_object* v_e_1730_, lean_object* v_cache_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
uint8_t v_cache_boxed_1737_; lean_object* v_res_1738_; 
v_cache_boxed_1737_ = lean_unbox(v_cache_1731_);
{
struct lean_results_1 _res = l_Lean_Meta_abstractNestedProofs(v_e_1730_, v_cache_boxed_1737_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v_a_1735_);
lean_dec_ref(v_a_1734_);
lean_dec(v_a_1733_);
lean_dec_ref(v_a_1732_);
return v_res_1738_;
}
}
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Closure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_AbstractNestedProofs(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_AbstractNestedProofs(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Closure(uint8_t builtin);
lean_object* initialize_Lean_Meta_Transform(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_AbstractNestedProofs(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AbstractNestedProofs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_AbstractNestedProofs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_AbstractNestedProofs(builtin);
}
#ifdef __cplusplus
}
#endif
