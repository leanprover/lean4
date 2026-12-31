// Lean compiler output
// Module: Lean.Meta.Match.CaseArraySizes
// Imports: public import Lean.Meta.Basic public import Lean.Meta.Tactic.FVarSubst import Lean.Meta.Match.CaseValues import Lean.Meta.Tactic.Subst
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
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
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
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_mkArrayLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_introNCore(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_clear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_substCore(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assertExt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_caseValues(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0 = (const lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0_value),((lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__1 = (const lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default = (const lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_instInhabitedCaseArraySizesSubgoal = (const lean_object*)&l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_getArrayArgType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l_Lean_Meta_getArrayArgType___closed__0 = (const lean_object*)&l_Lean_Meta_getArrayArgType___closed__0_value;
static const lean_ctor_object l_Lean_Meta_getArrayArgType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getArrayArgType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_object* l_Lean_Meta_getArrayArgType___closed__1 = (const lean_object*)&l_Lean_Meta_getArrayArgType___closed__1_value;
static const lean_string_object l_Lean_Meta_getArrayArgType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "array expected"};
static const lean_object* l_Lean_Meta_getArrayArgType___closed__2 = (const lean_object*)&l_Lean_Meta_getArrayArgType___closed__2_value;
static lean_once_cell_t l_Lean_Meta_getArrayArgType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_getArrayArgType___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayArgType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayArgType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "getLit"};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getArrayArgType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(203, 31, 150, 206, 23, 239, 28, 61)}};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "toArrayLit_eq"};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getArrayArgType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__0_value),LEAN_SCALAR_PTR_LITERAL(59, 54, 254, 215, 42, 180, 33, 232)}};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "hEqALit"};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__2 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__2_value),LEAN_SCALAR_PTR_LITERAL(144, 218, 54, 212, 216, 192, 54, 198)}};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__3 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___closed__0 = (const lean_object*)&l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_caseArraySizes___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "aSize"};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_caseArraySizes___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(177, 102, 98, 152, 210, 104, 173, 219)}};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__1_value;
static const lean_string_object l_Lean_Meta_caseArraySizes___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_caseArraySizes___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_caseArraySizes___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__4;
static const lean_string_object l_Lean_Meta_caseArraySizes___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_caseArraySizes___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l_Lean_Meta_caseArraySizes___lam__0___closed__6 = (const lean_object*)&l_Lean_Meta_caseArraySizes___lam__0___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseArraySizes___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_caseArraySizes___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_caseArraySizes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "size"};
static const lean_object* l_Lean_Meta_caseArraySizes___closed__0 = (const lean_object*)&l_Lean_Meta_caseArraySizes___closed__0_value;
static const lean_ctor_object l_Lean_Meta_caseArraySizes___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_getArrayArgType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Meta_caseArraySizes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_caseArraySizes___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_caseArraySizes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(44, 164, 37, 176, 250, 127, 194, 229)}};
static const lean_object* l_Lean_Meta_caseArraySizes___closed__1 = (const lean_object*)&l_Lean_Meta_caseArraySizes___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseArraySizes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_caseArraySizes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0(lean_object* v_msgData_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
uint32_t v_idx_15_; lean_object* v_env_16_; uint8_t v___x_17_; lean_object* v_env_18_; lean_object* v___x_19_; lean_object* v_toCold_20_; lean_object* v_mctx_21_; lean_object* v_lctx_22_; lean_object* v_options_23_; lean_object* v___x_24_; lean_object* v___x_25_; uint8_t v_tag_26_; 
v_idx_15_ = 0;
v_env_16_ = lean_st_ref_get_field(v___y_13_, v_idx_15_);
v___x_17_ = 0;
v_env_18_ = l_Lean_Environment_setRecordingDeps(v_env_16_, v___x_17_);
v___x_19_ = lean_st_ref_get(v___y_11_);
v_toCold_20_ = lean_ctor_get(v___y_12_, 0);
v_mctx_21_ = lean_ctor_get(v___x_19_, 0);
lean_inc_ref(v_mctx_21_);
lean_dec(v___x_19_);
v_lctx_22_ = lean_ctor_get(v___y_10_, 2);
v_options_23_ = lean_ctor_get(v_toCold_20_, 2);
lean_inc_ref(v_options_23_);
lean_inc_ref(v_lctx_22_);
v___x_24_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_24_, 0, v_env_18_);
lean_ctor_set(v___x_24_, 1, v_mctx_21_);
lean_ctor_set(v___x_24_, 2, v_lctx_22_);
lean_ctor_set(v___x_24_, 3, v_options_23_);
v___x_25_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_24_);
lean_ctor_set(v___x_25_, 1, v_msgData_9_);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0___boxed(lean_object* v_msgData_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0(v_msgData_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v___y_31_);
lean_dec_ref(v___y_30_);
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg(lean_object* v_msg_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_ref_40_; lean_object* v___y_41_; uint8_t v___y_42_; lean_object* v___x_43_; uint8_t v_tag_44_; 
v_ref_40_ = lean_ctor_get(v___y_37_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0_spec__0(v_msg_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v___y_41_ = _res.v0;
v___y_42_ = _res.v1;
}
lean_inc(v_ref_40_);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v_ref_40_);
lean_ctor_set(v___x_43_, 1, v___y_41_);
v_tag_44_ = 1;
struct lean_results_1 _res = {v___x_43_, v_tag_44_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg___boxed(lean_object* v_msg_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg(v_msg_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
return v_res_51_;
}
}
static lean_object* _init_l_Lean_Meta_getArrayArgType___closed__3(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = ((lean_object*)(l_Lean_Meta_getArrayArgType___closed__2));
v___x_57_ = l_Lean_stringToMessageData(v___x_56_);
return v___x_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getArrayArgType(lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v___x_64_; 
lean_inc_ref(v_a_58_);
v___x_64_ = lean_infer_type(v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
if (lean_ptr_tag(v___x_64_) == 0)
{
lean_object* v_a_65_; lean_object* v___y_66_; uint8_t v___y_67_; 
v_a_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_a_65_);
lean_dec_ref_known(v___x_64_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_65_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
v___y_66_ = _res.v0;
v___y_67_ = _res.v1;
}
if (v___y_67_ == 0)
{
lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v___x_71_ = ((lean_object*)(l_Lean_Meta_getArrayArgType___closed__1));
v___x_72_ = lean_unsigned_to_nat(1u);
v___x_73_ = l_Lean_Expr_isAppOfArity(v___y_66_, v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___y_77_; uint8_t v___y_78_; uint8_t v_tag_79_; 
lean_dec(v___y_66_);
v___x_74_ = lean_obj_once(&l_Lean_Meta_getArrayArgType___closed__3, &l_Lean_Meta_getArrayArgType___closed__3_once, _init_l_Lean_Meta_getArrayArgType___closed__3);
v___x_75_ = l_Lean_indentExpr(v_a_58_);
v___x_76_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_74_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg(v___x_76_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
v_tag_79_ = 1;
struct lean_results_1 _res = {v___y_77_, v_tag_79_};
return _res;
}
else
{
lean_dec_ref(v_a_58_);
goto v___jp_68_;
}
v___jp_68_:
{
lean_object* v___x_69_; uint8_t v_tag_70_; 
v___x_69_ = l_Lean_Expr_appArg_x21(v___y_66_);
lean_dec(v___y_66_);
v_tag_70_ = 0;
struct lean_results_1 _res = {v___x_69_, v_tag_70_};
return _res;
}
}
else
{
lean_dec_ref(v_a_58_);
struct lean_results_1 _res = {v___y_66_, v___y_67_};
return _res;
}
}
else
{
lean_dec_ref(v_a_58_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_64_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_64_);
lean_dec_ref(v___x_64_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getArrayArgType___boxed(lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_Lean_Meta_getArrayArgType(v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
return v_res_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0(lean_object* v_00_u03b1_87_, lean_object* v_msg_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___redArg(v_msg_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0___boxed(lean_object* v_00_u03b1_96_, lean_object* v_msg_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_getArrayArgType_spec__0(v_00_u03b1_96_, v_msg_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit(lean_object* v_a_108_, lean_object* v_i_109_, lean_object* v_n_110_, lean_object* v_h_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___y_119_; uint8_t v___y_120_; 
v___x_117_ = l_Lean_mkRawNatLit(v_i_109_);
v___x_118_ = l_Lean_mkRawNatLit(v_n_110_);
lean_inc_ref(v___x_117_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLt(v___x_117_, v___x_118_, v_a_112_, v_a_113_, v_a_114_, v_a_115_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
lean_object* v___y_121_; uint8_t v___y_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v___y_119_, v_a_112_, v_a_113_, v_a_114_, v_a_115_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
if (v___y_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___closed__1));
v___x_124_ = lean_unsigned_to_nat(4u);
v___x_125_ = lean_mk_empty_array_with_capacity(v___x_124_);
v___x_126_ = lean_array_push(v___x_125_, v_a_108_);
v___x_127_ = lean_array_push(v___x_126_, v___x_117_);
v___x_128_ = lean_array_push(v___x_127_, v_h_111_);
v___x_129_ = lean_array_push(v___x_128_, v___y_121_);
return l_Lean_Meta_mkAppM(v___x_123_, v___x_129_, v_a_112_, v_a_113_, v_a_114_, v_a_115_);
}
else
{
lean_dec_ref(v___x_117_);
lean_dec_ref(v_h_111_);
lean_dec_ref(v_a_108_);
struct lean_results_1 _res = {v___y_121_, v___y_122_};
return _res;
}
}
else
{
lean_dec_ref(v___x_117_);
lean_dec_ref(v_h_111_);
lean_dec_ref(v_a_108_);
struct lean_results_1 _res = {v___y_119_, v___y_120_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit___boxed(lean_object* v_a_132_, lean_object* v_i_133_, lean_object* v_n_134_, lean_object* v_h_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_){
_start:
{
lean_object* v_res_141_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit(v_a_132_, v_i_133_, v_n_134_, v_h_135_, v_a_136_, v_a_137_, v_a_138_, v_a_139_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v_a_139_);
lean_dec_ref(v_a_138_);
lean_dec(v_a_137_);
lean_dec_ref(v_a_136_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0(lean_object* v_mvarId_142_, lean_object* v_xs_143_, uint8_t v___x_144_, lean_object* v_args_145_, lean_object* v_a_146_, lean_object* v_heq_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_){
_start:
{
lean_object* v___y_153_; uint8_t v___y_154_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_142_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
lean_object* v___x_155_; uint8_t v___x_156_; uint8_t v___x_157_; lean_object* v___y_158_; uint8_t v___y_159_; 
v___x_155_ = lean_array_push(v_xs_143_, v_heq_147_);
v___x_156_ = 1;
v___x_157_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v___x_155_, v___y_153_, v___x_144_, v___x_156_, v___x_156_, v___x_157_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v___y_158_ = _res.v0;
v___y_159_ = _res.v1;
}
lean_dec_ref(v___x_155_);
if (v___y_159_ == 0)
{
lean_object* v___x_160_; lean_object* v___x_161_; uint8_t v_tag_162_; 
v___x_160_ = lean_array_push(v_args_145_, v_a_146_);
v___x_161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_161_, 0, v___y_158_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
v_tag_162_ = 0;
struct lean_results_1 _res = {v___x_161_, v_tag_162_};
return _res;
}
else
{
uint8_t v_tag_163_; 
lean_dec_ref(v_a_146_);
lean_dec_ref(v_args_145_);
v_tag_163_ = 1;
struct lean_results_1 _res = {v___y_158_, v_tag_163_};
return _res;
}
}
else
{
uint8_t v_tag_164_; 
lean_dec_ref(v_heq_147_);
lean_dec_ref(v_a_146_);
lean_dec_ref(v_args_145_);
lean_dec_ref(v_xs_143_);
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_164_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0___boxed(lean_object* v_mvarId_165_, lean_object* v_xs_166_, lean_object* v___x_167_, lean_object* v_args_168_, lean_object* v_a_169_, lean_object* v_heq_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
uint8_t v___x_966__boxed_176_; lean_object* v_res_177_; 
v___x_966__boxed_176_ = lean_unbox(v___x_167_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0(v_mvarId_165_, v_xs_166_, v___x_966__boxed_176_, v_args_168_, v_a_169_, v_heq_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v_res_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_177_, 0, _res.v0);
}
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
return v_res_177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0(lean_object* v_k_178_, lean_object* v_b_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v___x_185_; 
lean_inc(v___y_183_);
lean_inc_ref(v___y_182_);
lean_inc(v___y_181_);
lean_inc_ref(v___y_180_);
v___x_185_ = lean_apply_6(v_k_178_, v_b_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_185_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_185_);
lean_dec_ref(v___x_185_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_186_, lean_object* v_b_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0(v_k_186_, v_b_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg(lean_object* v_name_194_, uint8_t v_bi_195_, lean_object* v_type_196_, lean_object* v_k_197_, uint8_t v_kind_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v___f_204_; lean_object* v___y_205_; uint8_t v___y_206_; 
v___f_204_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_204_, 0, v_k_197_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_194_, v_bi_195_, v_type_196_, v___f_204_, v_kind_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
uint8_t v_tag_207_; 
v_tag_207_ = 0;
struct lean_results_1 _res = {v___y_205_, v_tag_207_};
return _res;
}
else
{
uint8_t v_tag_208_; 
v_tag_208_ = 1;
struct lean_results_1 _res = {v___y_205_, v_tag_208_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg___boxed(lean_object* v_name_209_, lean_object* v_bi_210_, lean_object* v_type_211_, lean_object* v_k_212_, lean_object* v_kind_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_){
_start:
{
uint8_t v_bi_boxed_219_; uint8_t v_kind_boxed_220_; lean_object* v_res_221_; 
v_bi_boxed_219_ = lean_unbox(v_bi_210_);
v_kind_boxed_220_ = lean_unbox(v_kind_213_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg(v_name_209_, v_bi_boxed_219_, v_type_211_, v_k_212_, v_kind_boxed_220_, v___y_214_, v___y_215_, v___y_216_, v___y_217_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
lean_dec(v___y_215_);
lean_dec_ref(v___y_214_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(lean_object* v_name_222_, lean_object* v_type_223_, lean_object* v_k_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_){
_start:
{
uint8_t v___x_230_; uint8_t v___x_231_; 
v___x_230_ = 0;
v___x_231_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg(v_name_222_, v___x_230_, v_type_223_, v_k_224_, v___x_231_, v___y_225_, v___y_226_, v___y_227_, v___y_228_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg___boxed(lean_object* v_name_234_, lean_object* v_type_235_, lean_object* v_k_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(v_name_234_, v_type_235_, v_k_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v_res_242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_242_, 0, _res.v0);
}
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1___boxed(lean_object* v_xs_250_, lean_object* v_a_251_, lean_object* v_i_252_, lean_object* v_n_253_, lean_object* v_aSizeEqN_254_, lean_object* v_args_255_, lean_object* v_mvarId_256_, lean_object* v_xNamePrefix_257_, lean_object* v_00_u03b1_258_, lean_object* v___x_259_, lean_object* v_xi_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1(v_xs_250_, v_a_251_, v_i_252_, v_n_253_, v_aSizeEqN_254_, v_args_255_, v_mvarId_256_, v_xNamePrefix_257_, v_00_u03b1_258_, v___x_259_, v_xi_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop(lean_object* v_mvarId_267_, lean_object* v_a_268_, lean_object* v_n_269_, lean_object* v_xNamePrefix_270_, lean_object* v_aSizeEqN_271_, lean_object* v_00_u03b1_272_, lean_object* v_i_273_, lean_object* v_xs_274_, lean_object* v_args_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
uint8_t v___x_281_; 
v___x_281_ = lean_nat_dec_lt(v_i_273_, v_n_269_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
lean_dec(v_i_273_);
lean_dec(v_xNamePrefix_270_);
lean_inc_ref(v_xs_274_);
v___x_282_ = lean_array_to_list(v_xs_274_);
{
struct lean_results_1 _res = l_Lean_Meta_mkArrayLit(v_00_u03b1_272_, v___x_282_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_object* v___y_285_; uint8_t v___y_286_; 
lean_inc_ref(v_a_268_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_a_268_, v___y_283_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
if (v___y_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___y_294_; uint8_t v___y_295_; 
v___x_287_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__1));
v___x_288_ = l_Lean_mkRawNatLit(v_n_269_);
v___x_289_ = lean_unsigned_to_nat(3u);
v___x_290_ = lean_mk_empty_array_with_capacity(v___x_289_);
v___x_291_ = lean_array_push(v___x_290_, v_a_268_);
v___x_292_ = lean_array_push(v___x_291_, v___x_288_);
v___x_293_ = lean_array_push(v___x_292_, v_aSizeEqN_271_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_287_, v___x_293_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
v___y_294_ = _res.v0;
v___y_295_ = _res.v1;
}
if (v___y_295_ == 0)
{
lean_object* v___x_296_; lean_object* v___f_297_; lean_object* v___x_298_; 
v___x_296_ = lean_box(v___x_281_);
v___f_297_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__0___boxed), 11, 5);
lean_closure_set(v___f_297_, 0, v_mvarId_267_);
lean_closure_set(v___f_297_, 1, v_xs_274_);
lean_closure_set(v___f_297_, 2, v___x_296_);
lean_closure_set(v___f_297_, 3, v_args_275_);
lean_closure_set(v___f_297_, 4, v___y_294_);
v___x_298_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___closed__3));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(v___x_298_, v___y_285_, v___f_297_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
}
else
{
uint8_t v_tag_301_; 
lean_dec(v___y_285_);
lean_dec_ref(v_args_275_);
lean_dec_ref(v_xs_274_);
lean_dec(v_mvarId_267_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_294_, v_tag_301_};
return _res;
}
}
else
{
uint8_t v_tag_302_; 
lean_dec_ref(v_args_275_);
lean_dec_ref(v_xs_274_);
lean_dec_ref(v_aSizeEqN_271_);
lean_dec(v_n_269_);
lean_dec_ref(v_a_268_);
lean_dec(v_mvarId_267_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_302_};
return _res;
}
}
else
{
uint8_t v_tag_303_; 
lean_dec_ref(v_args_275_);
lean_dec_ref(v_xs_274_);
lean_dec_ref(v_aSizeEqN_271_);
lean_dec(v_n_269_);
lean_dec_ref(v_a_268_);
lean_dec(v_mvarId_267_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_303_};
return _res;
}
}
else
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___f_306_; lean_object* v___x_307_; 
v___x_304_ = lean_unsigned_to_nat(1u);
v___x_305_ = lean_nat_add(v_i_273_, v___x_304_);
lean_inc(v___x_305_);
lean_inc_ref(v_00_u03b1_272_);
lean_inc(v_xNamePrefix_270_);
v___f_306_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1___boxed), 16, 10);
lean_closure_set(v___f_306_, 0, v_xs_274_);
lean_closure_set(v___f_306_, 1, v_a_268_);
lean_closure_set(v___f_306_, 2, v_i_273_);
lean_closure_set(v___f_306_, 3, v_n_269_);
lean_closure_set(v___f_306_, 4, v_aSizeEqN_271_);
lean_closure_set(v___f_306_, 5, v_args_275_);
lean_closure_set(v___f_306_, 6, v_mvarId_267_);
lean_closure_set(v___f_306_, 7, v_xNamePrefix_270_);
lean_closure_set(v___f_306_, 8, v_00_u03b1_272_);
lean_closure_set(v___f_306_, 9, v___x_305_);
v___x_307_ = lean_name_append_index_after(v_xNamePrefix_270_, v___x_305_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(v___x_307_, v_00_u03b1_272_, v___f_306_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___lam__1(lean_object* v_xs_310_, lean_object* v_a_311_, lean_object* v_i_312_, lean_object* v_n_313_, lean_object* v_aSizeEqN_314_, lean_object* v_args_315_, lean_object* v_mvarId_316_, lean_object* v_xNamePrefix_317_, lean_object* v_00_u03b1_318_, lean_object* v___x_319_, lean_object* v_xi_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_xs_326_; lean_object* v___y_327_; uint8_t v___y_328_; 
v_xs_326_ = lean_array_push(v_xs_310_, v_xi_320_);
lean_inc_ref(v_aSizeEqN_314_);
lean_inc(v_n_313_);
lean_inc_ref(v_a_311_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_mkArrayGetLit(v_a_311_, v_i_312_, v_n_313_, v_aSizeEqN_314_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
v___y_327_ = _res.v0;
v___y_328_ = _res.v1;
}
if (v___y_328_ == 0)
{
lean_object* v___x_329_; 
v___x_329_ = lean_array_push(v_args_315_, v___y_327_);
return l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop(v_mvarId_316_, v_a_311_, v_n_313_, v_xNamePrefix_317_, v_aSizeEqN_314_, v_00_u03b1_318_, v___x_319_, v_xs_326_, v___x_329_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
}
else
{
uint8_t v_tag_332_; 
lean_dec_ref(v_xs_326_);
lean_dec(v___x_319_);
lean_dec_ref(v_00_u03b1_318_);
lean_dec(v_xNamePrefix_317_);
lean_dec(v_mvarId_316_);
lean_dec_ref(v_args_315_);
lean_dec_ref(v_aSizeEqN_314_);
lean_dec(v_n_313_);
lean_dec_ref(v_a_311_);
v_tag_332_ = 1;
struct lean_results_1 _res = {v___y_327_, v_tag_332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop___boxed(lean_object* v_mvarId_333_, lean_object* v_a_334_, lean_object* v_n_335_, lean_object* v_xNamePrefix_336_, lean_object* v_aSizeEqN_337_, lean_object* v_00_u03b1_338_, lean_object* v_i_339_, lean_object* v_xs_340_, lean_object* v_args_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop(v_mvarId_333_, v_a_334_, v_n_335_, v_xNamePrefix_336_, v_aSizeEqN_337_, v_00_u03b1_338_, v_i_339_, v_xs_340_, v_args_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
return v_res_347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0(lean_object* v_00_u03b1_348_, lean_object* v_name_349_, uint8_t v_bi_350_, lean_object* v_type_351_, lean_object* v_k_352_, uint8_t v_kind_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___redArg(v_name_349_, v_bi_350_, v_type_351_, v_k_352_, v_kind_353_, v___y_354_, v___y_355_, v___y_356_, v___y_357_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0___boxed(lean_object* v_00_u03b1_361_, lean_object* v_name_362_, lean_object* v_bi_363_, lean_object* v_type_364_, lean_object* v_k_365_, lean_object* v_kind_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
uint8_t v_bi_boxed_372_; uint8_t v_kind_boxed_373_; lean_object* v_res_374_; 
v_bi_boxed_372_ = lean_unbox(v_bi_363_);
v_kind_boxed_373_ = lean_unbox(v_kind_366_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0_spec__0(v_00_u03b1_361_, v_name_362_, v_bi_boxed_372_, v_type_364_, v_k_365_, v_kind_boxed_373_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
v_res_374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_374_, 0, _res.v0);
}
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
return v_res_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0(lean_object* v_00_u03b1_375_, lean_object* v_name_376_, lean_object* v_type_377_, lean_object* v_k_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___redArg(v_name_376_, v_type_377_, v_k_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0___boxed(lean_object* v_00_u03b1_386_, lean_object* v_name_387_, lean_object* v_type_388_, lean_object* v_k_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop_spec__0(v_00_u03b1_386_, v_name_387_, v_type_388_, v_k_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
v_res_395_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_395_, 0, _res.v0);
}
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec(v___y_391_);
lean_dec_ref(v___y_390_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_396_, lean_object* v_x_397_, lean_object* v_x_398_, lean_object* v_x_399_){
_start:
{
lean_object* v_ks_400_; lean_object* v_vs_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_425_; 
v_ks_400_ = lean_ctor_get(v_x_396_, 0);
v_vs_401_ = lean_ctor_get(v_x_396_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v_x_396_);
if (v_isSharedCheck_425_ == 0)
{
v___x_403_ = v_x_396_;
v_isShared_404_ = v_isSharedCheck_425_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_vs_401_);
lean_inc(v_ks_400_);
lean_dec(v_x_396_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_425_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; uint8_t v___x_406_; 
v___x_405_ = lean_array_get_size(v_ks_400_);
v___x_406_ = lean_nat_dec_lt(v_x_397_, v___x_405_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_410_; 
lean_dec(v_x_397_);
v___x_407_ = lean_array_push(v_ks_400_, v_x_398_);
v___x_408_ = lean_array_push(v_vs_401_, v_x_399_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v___x_408_);
lean_ctor_set(v___x_403_, 0, v___x_407_);
v___x_410_ = v___x_403_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
else
{
lean_object* v_k_x27_412_; uint8_t v___x_413_; 
v_k_x27_412_ = lean_array_fget_borrowed(v_ks_400_, v_x_397_);
v___x_413_ = l_Lean_instBEqMVarId_beq(v_x_398_, v_k_x27_412_);
if (v___x_413_ == 0)
{
lean_object* v___x_415_; 
if (v_isShared_404_ == 0)
{
v___x_415_ = v___x_403_;
goto v_reusejp_414_;
}
else
{
lean_object* v_reuseFailAlloc_419_; 
v_reuseFailAlloc_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_419_, 0, v_ks_400_);
lean_ctor_set(v_reuseFailAlloc_419_, 1, v_vs_401_);
v___x_415_ = v_reuseFailAlloc_419_;
goto v_reusejp_414_;
}
v_reusejp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = lean_unsigned_to_nat(1u);
v___x_417_ = lean_nat_add(v_x_397_, v___x_416_);
lean_dec(v_x_397_);
v_x_396_ = v___x_415_;
v_x_397_ = v___x_417_;
goto _start;
}
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_420_ = lean_array_fset(v_ks_400_, v_x_397_, v_x_398_);
v___x_421_ = lean_array_fset(v_vs_401_, v_x_397_, v_x_399_);
lean_dec(v_x_397_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v___x_421_);
lean_ctor_set(v___x_403_, 0, v___x_420_);
v___x_423_ = v___x_403_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_426_, lean_object* v_k_427_, lean_object* v_v_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_429_ = lean_unsigned_to_nat(0u);
v___x_430_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_426_, v___x_429_, v_k_427_, v_v_428_);
return v___x_430_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(lean_object* v_x_432_, size_t v_x_433_, size_t v_x_434_, lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
if (lean_ptr_tag(v_x_432_) == 0)
{
lean_object* v_es_437_; size_t v___x_438_; size_t v___x_439_; lean_object* v_j_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v_es_437_ = lean_ctor_get(v_x_432_, 0);
v___x_438_ = ((size_t)31ULL);
v___x_439_ = lean_usize_land(v_x_433_, v___x_438_);
v_j_440_ = lean_usize_to_nat(v___x_439_);
v___x_441_ = lean_array_get_size(v_es_437_);
v___x_442_ = lean_nat_dec_lt(v_j_440_, v___x_441_);
if (v___x_442_ == 0)
{
lean_dec(v_j_440_);
lean_dec(v_x_436_);
lean_dec(v_x_435_);
return v_x_432_;
}
else
{
lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_482_; 
lean_inc_ref(v_es_437_);
v_isSharedCheck_482_ = !lean_is_exclusive(v_x_432_);
if (v_isSharedCheck_482_ == 0)
{
lean_object* v_unused_483_; 
v_unused_483_ = lean_ctor_get(v_x_432_, 0);
lean_dec(v_unused_483_);
v___x_444_ = v_x_432_;
v_isShared_445_ = v_isSharedCheck_482_;
goto v_resetjp_443_;
}
else
{
lean_dec(v_x_432_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_482_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v_xs_446_; lean_object* v_v_447_; lean_object* v___x_448_; lean_object* v_xs_x27_449_; lean_object* v___y_451_; 
v_xs_446_ = lean_ensure_exclusive_array(v_es_437_);
v_v_447_ = lean_array_fget_borrowed(v_xs_446_, v_j_440_);
v___x_448_ = lean_box(0);
v_xs_x27_449_ = lean_array_fset_exclusive_no_dec(v_xs_446_, v_j_440_, v___x_448_);
switch(lean_obj_tag(v_v_447_))
{
case 0:
{
lean_object* v_key_456_; lean_object* v_val_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_467_; 
v_key_456_ = lean_ctor_get(v_v_447_, 0);
v_val_457_ = lean_ctor_get(v_v_447_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v_v_447_);
if (v_isSharedCheck_467_ == 0)
{
v___x_459_ = v_v_447_;
v_isShared_460_ = v_isSharedCheck_467_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_val_457_);
lean_inc(v_key_456_);
lean_dec(v_v_447_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_467_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
uint8_t v___x_461_; 
v___x_461_ = l_Lean_instBEqMVarId_beq(v_x_435_, v_key_456_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; 
lean_del_object(v___x_459_);
v___x_462_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_456_, v_val_457_, v_x_435_, v_x_436_);
v___x_463_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
v___y_451_ = v___x_463_;
goto v___jp_450_;
}
else
{
lean_object* v___x_465_; 
lean_dec(v_val_457_);
lean_dec(v_key_456_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 1, v_x_436_);
lean_ctor_set(v___x_459_, 0, v_x_435_);
v___x_465_ = v___x_459_;
goto v_reusejp_464_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v_x_435_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_x_436_);
v___x_465_ = v_reuseFailAlloc_466_;
goto v_reusejp_464_;
}
v_reusejp_464_:
{
v___y_451_ = v___x_465_;
goto v___jp_450_;
}
}
}
}
case 1:
{
lean_object* v_node_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_480_; 
v_node_468_ = lean_ctor_get(v_v_447_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v_v_447_);
if (v_isSharedCheck_480_ == 0)
{
v___x_470_ = v_v_447_;
v_isShared_471_ = v_isSharedCheck_480_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_node_468_);
lean_dec(v_v_447_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_480_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
size_t v___x_472_; size_t v___x_473_; size_t v___x_474_; size_t v___x_475_; lean_object* v___x_476_; lean_object* v___x_478_; 
v___x_472_ = ((size_t)5ULL);
v___x_473_ = lean_usize_shift_right(v_x_433_, v___x_472_);
v___x_474_ = ((size_t)1ULL);
v___x_475_ = lean_usize_add(v_x_434_, v___x_474_);
v___x_476_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(v_node_468_, v___x_473_, v___x_475_, v_x_435_, v_x_436_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 0, v___x_476_);
v___x_478_ = v___x_470_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v___x_476_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
v___y_451_ = v___x_478_;
goto v___jp_450_;
}
}
}
case 2:
{
lean_object* v___x_481_; 
v___x_481_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_481_, 0, v_x_435_);
lean_ctor_set(v___x_481_, 1, v_x_436_);
v___y_451_ = v___x_481_;
goto v___jp_450_;
}
default: LEAN_UNREACHABLE();
}
v___jp_450_:
{
lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_452_ = lean_array_fset(v_xs_x27_449_, v_j_440_, v___y_451_);
lean_dec(v_j_440_);
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v___x_452_);
v___x_454_ = v___x_444_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_452_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
}
}
else
{
lean_object* v_ks_484_; lean_object* v_vs_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_503_; 
v_ks_484_ = lean_ctor_get(v_x_432_, 0);
v_vs_485_ = lean_ctor_get(v_x_432_, 1);
v_isSharedCheck_503_ = !lean_is_exclusive(v_x_432_);
if (v_isSharedCheck_503_ == 0)
{
v___x_487_ = v_x_432_;
v_isShared_488_ = v_isSharedCheck_503_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_vs_485_);
lean_inc(v_ks_484_);
lean_dec(v_x_432_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_503_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_490_; 
if (v_isShared_488_ == 0)
{
v___x_490_ = v___x_487_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_ks_484_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_vs_485_);
v___x_490_ = v_reuseFailAlloc_502_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v_newNode_491_; size_t v___x_492_; uint8_t v___x_493_; 
v_newNode_491_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2___redArg(v___x_490_, v_x_435_, v_x_436_);
v___x_492_ = ((size_t)7ULL);
v___x_493_ = lean_usize_dec_le(v___x_492_, v_x_434_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
v___x_494_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_491_);
v___x_495_ = lean_unsigned_to_nat(4u);
v___x_496_ = lean_nat_dec_lt(v___x_494_, v___x_495_);
lean_dec(v___x_494_);
if (v___x_496_ == 0)
{
lean_object* v_ks_497_; lean_object* v_vs_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; 
v_ks_497_ = lean_ctor_get(v_newNode_491_, 0);
lean_inc_ref(v_ks_497_);
v_vs_498_ = lean_ctor_get(v_newNode_491_, 1);
lean_inc_ref(v_vs_498_);
lean_dec_ref(v_newNode_491_);
v___x_499_ = lean_unsigned_to_nat(0u);
v___x_500_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_501_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg(v_x_434_, v_ks_497_, v_vs_498_, v___x_499_, v___x_500_);
lean_dec_ref(v_vs_498_);
lean_dec_ref(v_ks_497_);
return v___x_501_;
}
else
{
return v_newNode_491_;
}
}
else
{
return v_newNode_491_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_504_, lean_object* v_keys_505_, lean_object* v_vals_506_, lean_object* v_i_507_, lean_object* v_entries_508_){
_start:
{
lean_object* v___x_509_; uint8_t v___x_510_; 
v___x_509_ = lean_array_get_size(v_keys_505_);
v___x_510_ = lean_nat_dec_lt(v_i_507_, v___x_509_);
if (v___x_510_ == 0)
{
lean_dec(v_i_507_);
return v_entries_508_;
}
else
{
lean_object* v_k_511_; lean_object* v_v_512_; uint64_t v___x_513_; size_t v_h_514_; size_t v___x_515_; lean_object* v___x_516_; size_t v___x_517_; size_t v___x_518_; size_t v___x_519_; size_t v_h_520_; lean_object* v___x_521_; lean_object* v___x_522_; 
v_k_511_ = lean_array_fget_borrowed(v_keys_505_, v_i_507_);
v_v_512_ = lean_array_fget_borrowed(v_vals_506_, v_i_507_);
v___x_513_ = l_Lean_instHashableMVarId_hash(v_k_511_);
v_h_514_ = lean_uint64_to_usize(v___x_513_);
v___x_515_ = ((size_t)5ULL);
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = ((size_t)1ULL);
v___x_518_ = lean_usize_sub(v_depth_504_, v___x_517_);
v___x_519_ = lean_usize_mul(v___x_515_, v___x_518_);
v_h_520_ = lean_usize_shift_right(v_h_514_, v___x_519_);
v___x_521_ = lean_nat_add(v_i_507_, v___x_516_);
lean_dec(v_i_507_);
lean_inc(v_v_512_);
lean_inc(v_k_511_);
v___x_522_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(v_entries_508_, v_h_520_, v_depth_504_, v_k_511_, v_v_512_);
v_i_507_ = v___x_521_;
v_entries_508_ = v___x_522_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_524_, lean_object* v_keys_525_, lean_object* v_vals_526_, lean_object* v_i_527_, lean_object* v_entries_528_){
_start:
{
size_t v_depth_boxed_529_; lean_object* v_res_530_; 
v_depth_boxed_529_ = lean_unbox_usize(v_depth_524_);
lean_dec(v_depth_524_);
v_res_530_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_529_, v_keys_525_, v_vals_526_, v_i_527_, v_entries_528_);
lean_dec_ref(v_vals_526_);
lean_dec_ref(v_keys_525_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_531_, lean_object* v_x_532_, lean_object* v_x_533_, lean_object* v_x_534_, lean_object* v_x_535_){
_start:
{
size_t v_x_894__boxed_536_; size_t v_x_895__boxed_537_; lean_object* v_res_538_; 
v_x_894__boxed_536_ = lean_unbox_usize(v_x_532_);
lean_dec(v_x_532_);
v_x_895__boxed_537_ = lean_unbox_usize(v_x_533_);
lean_dec(v_x_533_);
v_res_538_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(v_x_531_, v_x_894__boxed_536_, v_x_895__boxed_537_, v_x_534_, v_x_535_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0___redArg(lean_object* v_x_539_, lean_object* v_x_540_, lean_object* v_x_541_){
_start:
{
uint64_t v___x_542_; size_t v___x_543_; size_t v___x_544_; lean_object* v___x_545_; 
v___x_542_ = l_Lean_instHashableMVarId_hash(v_x_540_);
v___x_543_ = lean_uint64_to_usize(v___x_542_);
v___x_544_ = ((size_t)1ULL);
v___x_545_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(v_x_539_, v___x_543_, v___x_544_, v_x_540_, v_x_541_);
return v___x_545_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg(lean_object* v_mvarId_546_, lean_object* v_val_547_, lean_object* v___y_548_){
_start:
{
lean_object* v___x_550_; lean_object* v_mctx_551_; lean_object* v_cache_552_; lean_object* v_zetaDeltaFVarIds_553_; lean_object* v_postponed_554_; lean_object* v_diag_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_584_; 
v___x_550_ = lean_st_ref_take(v___y_548_);
v_mctx_551_ = lean_ctor_get(v___x_550_, 0);
v_cache_552_ = lean_ctor_get(v___x_550_, 1);
v_zetaDeltaFVarIds_553_ = lean_ctor_get(v___x_550_, 2);
v_postponed_554_ = lean_ctor_get(v___x_550_, 3);
v_diag_555_ = lean_ctor_get(v___x_550_, 4);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_550_);
if (v_isSharedCheck_584_ == 0)
{
v___x_557_ = v___x_550_;
v_isShared_558_ = v_isSharedCheck_584_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_diag_555_);
lean_inc(v_postponed_554_);
lean_inc(v_zetaDeltaFVarIds_553_);
lean_inc(v_cache_552_);
lean_inc(v_mctx_551_);
lean_dec(v___x_550_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_584_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v_depth_559_; lean_object* v_levelAssignDepth_560_; lean_object* v_lmvarCounter_561_; lean_object* v_mvarCounter_562_; lean_object* v_lDecls_563_; lean_object* v_decls_564_; lean_object* v_userNames_565_; lean_object* v_lAssignment_566_; lean_object* v_eAssignment_567_; lean_object* v_dAssignment_568_; lean_object* v_instanceTypedMVars_569_; lean_object* v___x_571_; uint8_t v_isShared_572_; uint8_t v_isSharedCheck_583_; 
v_depth_559_ = lean_ctor_get(v_mctx_551_, 0);
v_levelAssignDepth_560_ = lean_ctor_get(v_mctx_551_, 1);
v_lmvarCounter_561_ = lean_ctor_get(v_mctx_551_, 2);
v_mvarCounter_562_ = lean_ctor_get(v_mctx_551_, 3);
v_lDecls_563_ = lean_ctor_get(v_mctx_551_, 4);
v_decls_564_ = lean_ctor_get(v_mctx_551_, 5);
v_userNames_565_ = lean_ctor_get(v_mctx_551_, 6);
v_lAssignment_566_ = lean_ctor_get(v_mctx_551_, 7);
v_eAssignment_567_ = lean_ctor_get(v_mctx_551_, 8);
v_dAssignment_568_ = lean_ctor_get(v_mctx_551_, 9);
v_instanceTypedMVars_569_ = lean_ctor_get(v_mctx_551_, 10);
v_isSharedCheck_583_ = !lean_is_exclusive(v_mctx_551_);
if (v_isSharedCheck_583_ == 0)
{
v___x_571_ = v_mctx_551_;
v_isShared_572_ = v_isSharedCheck_583_;
goto v_resetjp_570_;
}
else
{
lean_inc(v_instanceTypedMVars_569_);
lean_inc(v_dAssignment_568_);
lean_inc(v_eAssignment_567_);
lean_inc(v_lAssignment_566_);
lean_inc(v_userNames_565_);
lean_inc(v_decls_564_);
lean_inc(v_lDecls_563_);
lean_inc(v_mvarCounter_562_);
lean_inc(v_lmvarCounter_561_);
lean_inc(v_levelAssignDepth_560_);
lean_inc(v_depth_559_);
lean_dec(v_mctx_551_);
v___x_571_ = lean_box(0);
v_isShared_572_ = v_isSharedCheck_583_;
goto v_resetjp_570_;
}
v_resetjp_570_:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_576_; 
v___x_573_ = lean_box(0);
v___x_574_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0___redArg(v_eAssignment_567_, v_mvarId_546_, v_val_547_);
if (v_isShared_572_ == 0)
{
lean_ctor_set(v___x_571_, 8, v___x_574_);
v___x_576_ = v___x_571_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_depth_559_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_levelAssignDepth_560_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_lmvarCounter_561_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_mvarCounter_562_);
lean_ctor_set(v_reuseFailAlloc_582_, 4, v_lDecls_563_);
lean_ctor_set(v_reuseFailAlloc_582_, 5, v_decls_564_);
lean_ctor_set(v_reuseFailAlloc_582_, 6, v_userNames_565_);
lean_ctor_set(v_reuseFailAlloc_582_, 7, v_lAssignment_566_);
lean_ctor_set(v_reuseFailAlloc_582_, 8, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_582_, 9, v_dAssignment_568_);
lean_ctor_set(v_reuseFailAlloc_582_, 10, v_instanceTypedMVars_569_);
v___x_576_ = v_reuseFailAlloc_582_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
lean_object* v___x_578_; 
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 0, v___x_576_);
v___x_578_ = v___x_557_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_576_);
lean_ctor_set(v_reuseFailAlloc_581_, 1, v_cache_552_);
lean_ctor_set(v_reuseFailAlloc_581_, 2, v_zetaDeltaFVarIds_553_);
lean_ctor_set(v_reuseFailAlloc_581_, 3, v_postponed_554_);
lean_ctor_set(v_reuseFailAlloc_581_, 4, v_diag_555_);
v___x_578_ = v_reuseFailAlloc_581_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_579_; uint8_t v_tag_580_; 
v___x_579_ = lean_st_ref_put(v___y_548_, v___x_578_);
v_tag_580_ = 0;
struct lean_results_1 _res = {v___x_573_, v_tag_580_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg___boxed(lean_object* v_mvarId_585_, lean_object* v_val_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v_res_589_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg(v_mvarId_585_, v_val_586_, v___y_587_);
v_res_589_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_589_, 0, _res.v0);
}
lean_dec(v___y_587_);
return v_res_589_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit(lean_object* v_mvarId_592_, lean_object* v_a_593_, lean_object* v_n_594_, lean_object* v_xNamePrefix_595_, lean_object* v_aSizeEqN_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
lean_object* v___y_602_; uint8_t v___y_603_; 
lean_inc_ref(v_a_593_);
{
struct lean_results_1 _res = l_Lean_Meta_getArrayArgType(v_a_593_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v___x_604_ = lean_unsigned_to_nat(0u);
v___x_605_ = ((lean_object*)(l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___closed__0));
lean_inc(v_mvarId_592_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_loop(v_mvarId_592_, v_a_593_, v_n_594_, v_xNamePrefix_595_, v_aSizeEqN_596_, v___y_602_, v___x_604_, v___x_605_, v___x_605_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v_fst_608_; lean_object* v_snd_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v_fst_608_ = lean_ctor_get(v___y_606_, 0);
lean_inc(v_fst_608_);
v_snd_609_ = lean_ctor_get(v___y_606_, 1);
lean_inc(v_snd_609_);
lean_dec(v___y_606_);
lean_inc(v_mvarId_592_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_592_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___y_612_; uint8_t v___y_613_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_fst_608_, v___y_610_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
if (v___y_613_ == 0)
{
lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; lean_object* v___x_617_; uint8_t v_tag_618_; 
lean_inc(v___y_612_);
v___x_614_ = l_Lean_mkAppN(v___y_612_, v_snd_609_);
lean_dec(v_snd_609_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg(v_mvarId_592_, v___x_614_, v_a_598_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
lean_dec(v___y_615_);
v___x_617_ = l_Lean_Expr_mvarId_x21(v___y_612_);
lean_dec(v___y_612_);
v_tag_618_ = 0;
struct lean_results_1 _res = {v___x_617_, v_tag_618_};
return _res;
}
else
{
uint8_t v_tag_619_; 
lean_dec(v_snd_609_);
lean_dec(v_mvarId_592_);
v_tag_619_ = 1;
struct lean_results_1 _res = {v___y_612_, v_tag_619_};
return _res;
}
}
else
{
uint8_t v_tag_620_; 
lean_dec(v_snd_609_);
lean_dec(v_fst_608_);
lean_dec(v_mvarId_592_);
v_tag_620_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_620_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_dec(v_mvarId_592_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_622_; 
lean_dec_ref(v_aSizeEqN_596_);
lean_dec(v_xNamePrefix_595_);
lean_dec(v_n_594_);
lean_dec_ref(v_a_593_);
lean_dec(v_mvarId_592_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_602_, v_tag_622_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit___boxed(lean_object* v_mvarId_623_, lean_object* v_a_624_, lean_object* v_n_625_, lean_object* v_xNamePrefix_626_, lean_object* v_aSizeEqN_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
lean_object* v_res_633_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit(v_mvarId_623_, v_a_624_, v_n_625_, v_xNamePrefix_626_, v_aSizeEqN_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_);
v_res_633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_633_, 0, _res.v0);
}
lean_dec(v_a_631_);
lean_dec_ref(v_a_630_);
lean_dec(v_a_629_);
lean_dec_ref(v_a_628_);
return v_res_633_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0(lean_object* v_mvarId_634_, lean_object* v_val_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___redArg(v_mvarId_634_, v_val_635_, v___y_637_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0___boxed(lean_object* v_mvarId_643_, lean_object* v_val_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v_res_650_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0(v_mvarId_643_, v_val_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0(lean_object* v_00_u03b2_651_, lean_object* v_x_652_, lean_object* v_x_653_, lean_object* v_x_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0___redArg(v_x_652_, v_x_653_, v_x_654_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_656_, lean_object* v_x_657_, size_t v_x_658_, size_t v_x_659_, lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___redArg(v_x_657_, v_x_658_, v_x_659_, v_x_660_, v_x_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_663_, lean_object* v_x_664_, lean_object* v_x_665_, lean_object* v_x_666_, lean_object* v_x_667_, lean_object* v_x_668_){
_start:
{
size_t v_x_1202__boxed_669_; size_t v_x_1203__boxed_670_; lean_object* v_res_671_; 
v_x_1202__boxed_669_ = lean_unbox_usize(v_x_665_);
lean_dec(v_x_665_);
v_x_1203__boxed_670_ = lean_unbox_usize(v_x_666_);
lean_dec(v_x_666_);
v_res_671_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1(v_00_u03b2_663_, v_x_664_, v_x_1202__boxed_669_, v_x_1203__boxed_670_, v_x_667_, v_x_668_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_672_, lean_object* v_n_673_, lean_object* v_k_674_, lean_object* v_v_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2___redArg(v_n_673_, v_k_674_, v_v_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_677_, size_t v_depth_678_, lean_object* v_keys_679_, lean_object* v_vals_680_, lean_object* v_heq_681_, lean_object* v_i_682_, lean_object* v_entries_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_678_, v_keys_679_, v_vals_680_, v_i_682_, v_entries_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_685_, lean_object* v_depth_686_, lean_object* v_keys_687_, lean_object* v_vals_688_, lean_object* v_heq_689_, lean_object* v_i_690_, lean_object* v_entries_691_){
_start:
{
size_t v_depth_boxed_692_; lean_object* v_res_693_; 
v_depth_boxed_692_ = lean_unbox_usize(v_depth_686_);
lean_dec(v_depth_686_);
v_res_693_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_685_, v_depth_boxed_692_, v_keys_687_, v_vals_688_, v_heq_689_, v_i_690_, v_entries_691_);
lean_dec_ref(v_vals_688_);
lean_dec_ref(v_keys_687_);
return v_res_693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_694_, lean_object* v_x_695_, lean_object* v_x_696_, lean_object* v_x_697_, lean_object* v_x_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_695_, v_x_696_, v_x_697_, v_x_698_);
return v___x_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(lean_object* v_mvarId_700_, lean_object* v_x_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_){
_start:
{
lean_object* v___y_707_; uint8_t v___y_708_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_700_, v_x_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
uint8_t v_tag_709_; 
v_tag_709_ = 0;
struct lean_results_1 _res = {v___y_707_, v_tag_709_};
return _res;
}
else
{
uint8_t v_tag_710_; 
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_710_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg___boxed(lean_object* v_mvarId_711_, lean_object* v_x_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(v_mvarId_711_, v_x_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2(lean_object* v_00_u03b1_719_, lean_object* v_mvarId_720_, lean_object* v_x_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(v_mvarId_720_, v_x_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___boxed(lean_object* v_00_u03b1_729_, lean_object* v_mvarId_730_, lean_object* v_x_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_){
_start:
{
lean_object* v_res_737_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2(v_00_u03b1_729_, v_mvarId_730_, v_x_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_);
v_res_737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_737_, 0, _res.v0);
}
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
return v_res_737_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0(size_t v_sz_738_, size_t v_i_739_, lean_object* v_bs_740_){
_start:
{
uint8_t v___x_741_; 
v___x_741_ = lean_usize_dec_lt(v_i_739_, v_sz_738_);
if (v___x_741_ == 0)
{
return v_bs_740_;
}
else
{
lean_object* v_v_742_; lean_object* v___x_743_; lean_object* v_bs_x27_744_; lean_object* v___x_745_; size_t v___x_746_; size_t v___x_747_; lean_object* v___x_748_; 
v_v_742_ = lean_array_uget(v_bs_740_, v_i_739_);
v___x_743_ = lean_unsigned_to_nat(0u);
v_bs_x27_744_ = lean_array_uset(v_bs_740_, v_i_739_, v___x_743_);
v___x_745_ = l_Lean_mkRawNatLit(v_v_742_);
v___x_746_ = ((size_t)1ULL);
v___x_747_ = lean_usize_add(v_i_739_, v___x_746_);
v___x_748_ = lean_array_uset(v_bs_x27_744_, v_i_739_, v___x_745_);
v_i_739_ = v___x_747_;
v_bs_740_ = v___x_748_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0___boxed(lean_object* v_sz_750_, lean_object* v_i_751_, lean_object* v_bs_752_){
_start:
{
size_t v_sz_boxed_753_; size_t v_i_boxed_754_; lean_object* v_res_755_; 
v_sz_boxed_753_ = lean_unbox_usize(v_sz_750_);
lean_dec(v_sz_750_);
v_i_boxed_754_ = lean_unbox_usize(v_i_751_);
lean_dec(v_i_751_);
v_res_755_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0(v_sz_boxed_753_, v_i_boxed_754_, v_bs_752_);
return v_res_755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0(lean_object* v___x_756_, lean_object* v_mvarId_757_, lean_object* v_a_758_, lean_object* v___x_759_, lean_object* v_xNamePrefix_760_, lean_object* v___x_761_, lean_object* v_subst_762_, uint8_t v___x_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v___y_769_; uint8_t v___y_770_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v___x_756_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_769_ = _res.v0;
v___y_770_ = _res.v1;
}
if (v___y_770_ == 0)
{
lean_object* v___y_771_; uint8_t v___y_772_; 
lean_inc(v___x_759_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_CaseArraySizes_0__Lean_Meta_introArrayLit(v_mvarId_757_, v_a_758_, v___x_759_, v_xNamePrefix_760_, v___y_769_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_771_ = _res.v0;
v___y_772_ = _res.v1;
}
if (v___y_772_ == 0)
{
lean_object* v___x_773_; uint8_t v___x_774_; lean_object* v___y_775_; uint8_t v___y_776_; 
v___x_773_ = lean_box(0);
v___x_774_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_introNCore(v___y_771_, v___x_759_, v___x_773_, v___x_774_, v___x_774_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
if (v___y_776_ == 0)
{
lean_object* v_fst_777_; lean_object* v_snd_778_; lean_object* v___y_779_; uint8_t v___y_780_; 
v_fst_777_ = lean_ctor_get(v___y_775_, 0);
lean_inc(v_fst_777_);
v_snd_778_ = lean_ctor_get(v___y_775_, 1);
lean_inc(v_snd_778_);
lean_dec(v___y_775_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_snd_778_, v___x_774_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_779_ = _res.v0;
v___y_780_ = _res.v1;
}
if (v___y_780_ == 0)
{
lean_object* v_fst_781_; lean_object* v_snd_782_; lean_object* v___y_783_; uint8_t v___y_784_; 
v_fst_781_ = lean_ctor_get(v___y_779_, 0);
lean_inc(v_fst_781_);
v_snd_782_ = lean_ctor_get(v___y_779_, 1);
lean_inc(v_snd_782_);
lean_dec(v___y_779_);
{
struct lean_results_1 _res = l_Lean_MVarId_clear(v_snd_782_, v___x_761_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_783_ = _res.v0;
v___y_784_ = _res.v1;
}
if (v___y_784_ == 0)
{
lean_object* v___y_785_; uint8_t v___y_786_; 
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v___y_783_, v_fst_781_, v___x_774_, v_subst_762_, v___x_763_, v___x_774_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_785_ = _res.v0;
v___y_786_ = _res.v1;
}
if (v___y_786_ == 0)
{
lean_object* v_fst_787_; lean_object* v_snd_788_; lean_object* v___x_789_; lean_object* v___x_790_; uint8_t v_tag_791_; 
v_fst_787_ = lean_ctor_get(v___y_785_, 0);
lean_inc(v_fst_787_);
v_snd_788_ = lean_ctor_get(v___y_785_, 1);
lean_inc(v_snd_788_);
lean_dec(v___y_785_);
v___x_789_ = ((lean_object*)(l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0));
v___x_790_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_790_, 0, v_snd_788_);
lean_ctor_set(v___x_790_, 1, v_fst_777_);
lean_ctor_set(v___x_790_, 2, v___x_789_);
lean_ctor_set(v___x_790_, 3, v_fst_787_);
v_tag_791_ = 0;
struct lean_results_1 _res = {v___x_790_, v_tag_791_};
return _res;
}
else
{
uint8_t v_tag_792_; 
lean_dec(v_fst_777_);
v_tag_792_ = 1;
struct lean_results_1 _res = {v___y_785_, v_tag_792_};
return _res;
}
}
else
{
uint8_t v_tag_793_; 
lean_dec(v_fst_781_);
lean_dec(v_fst_777_);
lean_dec(v_subst_762_);
v_tag_793_ = 1;
struct lean_results_1 _res = {v___y_783_, v_tag_793_};
return _res;
}
}
else
{
uint8_t v_tag_794_; 
lean_dec(v_fst_777_);
lean_dec(v_subst_762_);
lean_dec(v___x_761_);
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_779_, v_tag_794_};
return _res;
}
}
else
{
uint8_t v_tag_795_; 
lean_dec(v_subst_762_);
lean_dec(v___x_761_);
v_tag_795_ = 1;
struct lean_results_1 _res = {v___y_775_, v_tag_795_};
return _res;
}
}
else
{
uint8_t v_tag_796_; 
lean_dec(v_subst_762_);
lean_dec(v___x_761_);
lean_dec(v___x_759_);
v_tag_796_ = 1;
struct lean_results_1 _res = {v___y_771_, v_tag_796_};
return _res;
}
}
else
{
uint8_t v_tag_797_; 
lean_dec(v_subst_762_);
lean_dec(v___x_761_);
lean_dec(v_xNamePrefix_760_);
lean_dec(v___x_759_);
lean_dec_ref(v_a_758_);
lean_dec(v_mvarId_757_);
v_tag_797_ = 1;
struct lean_results_1 _res = {v___y_769_, v_tag_797_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0___boxed(lean_object* v___x_798_, lean_object* v_mvarId_799_, lean_object* v_a_800_, lean_object* v___x_801_, lean_object* v_xNamePrefix_802_, lean_object* v___x_803_, lean_object* v_subst_804_, lean_object* v___x_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_){
_start:
{
uint8_t v___x_3277__boxed_811_; lean_object* v_res_812_; 
v___x_3277__boxed_811_ = lean_unbox(v___x_805_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0(v___x_798_, v_mvarId_799_, v_a_800_, v___x_801_, v_xNamePrefix_802_, v___x_803_, v_subst_804_, v___x_3277__boxed_811_, v___y_806_, v___y_807_, v___y_808_, v___y_809_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec(v___y_807_);
lean_dec_ref(v___y_806_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1(lean_object* v_fst_813_, size_t v_sz_814_, size_t v_i_815_, lean_object* v_bs_816_){
_start:
{
uint8_t v___x_817_; 
v___x_817_ = lean_usize_dec_lt(v_i_815_, v_sz_814_);
if (v___x_817_ == 0)
{
return v_bs_816_;
}
else
{
lean_object* v_v_818_; lean_object* v___x_819_; lean_object* v_bs_x27_820_; lean_object* v___x_821_; lean_object* v___x_822_; size_t v___x_823_; size_t v___x_824_; lean_object* v___x_825_; 
v_v_818_ = lean_array_uget(v_bs_816_, v_i_815_);
v___x_819_ = lean_unsigned_to_nat(0u);
v_bs_x27_820_ = lean_array_uset(v_bs_816_, v_i_815_, v___x_819_);
v___x_821_ = l_Lean_Meta_FVarSubst_get(v_fst_813_, v_v_818_);
v___x_822_ = l_Lean_Expr_fvarId_x21(v___x_821_);
lean_dec_ref(v___x_821_);
v___x_823_ = ((size_t)1ULL);
v___x_824_ = lean_usize_add(v_i_815_, v___x_823_);
v___x_825_ = lean_array_uset(v_bs_x27_820_, v_i_815_, v___x_822_);
v_i_815_ = v___x_824_;
v_bs_816_ = v___x_825_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1___boxed(lean_object* v_fst_827_, lean_object* v_sz_828_, lean_object* v_i_829_, lean_object* v_bs_830_){
_start:
{
size_t v_sz_boxed_831_; size_t v_i_boxed_832_; lean_object* v_res_833_; 
v_sz_boxed_831_ = lean_unbox_usize(v_sz_828_);
lean_dec(v_sz_828_);
v_i_boxed_832_ = lean_unbox_usize(v_i_829_);
lean_dec(v_i_829_);
v_res_833_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1(v_fst_827_, v_sz_boxed_831_, v_i_boxed_832_, v_bs_830_);
lean_dec(v_fst_827_);
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg(lean_object* v_sizes_834_, lean_object* v_fst_835_, lean_object* v_a_836_, lean_object* v_xNamePrefix_837_, size_t v_sz_838_, size_t v_i_839_, lean_object* v_bs_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_){
_start:
{
uint8_t v___x_846_; 
v___x_846_ = lean_usize_dec_lt(v_i_839_, v_sz_838_);
if (v___x_846_ == 0)
{
uint8_t v_tag_847_; 
lean_dec(v_xNamePrefix_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_fst_835_);
v_tag_847_ = 0;
struct lean_results_1 _res = {v_bs_840_, v_tag_847_};
return _res;
}
else
{
lean_object* v_v_848_; lean_object* v_mvarId_849_; lean_object* v_newHs_850_; lean_object* v_subst_851_; lean_object* v___x_852_; lean_object* v_bs_x27_853_; lean_object* v_a_855_; lean_object* v___x_861_; lean_object* v___x_862_; uint8_t v___x_863_; 
v_v_848_ = lean_array_uget_borrowed(v_bs_840_, v_i_839_);
v_mvarId_849_ = lean_ctor_get(v_v_848_, 0);
lean_inc(v_mvarId_849_);
v_newHs_850_ = lean_ctor_get(v_v_848_, 1);
lean_inc_ref(v_newHs_850_);
v_subst_851_ = lean_ctor_get(v_v_848_, 2);
lean_inc(v_subst_851_);
v___x_852_ = lean_unsigned_to_nat(0u);
v_bs_x27_853_ = lean_array_uset(v_bs_840_, v_i_839_, v___x_852_);
v___x_861_ = lean_usize_to_nat(v_i_839_);
v___x_862_ = lean_array_get_size(v_sizes_834_);
v___x_863_ = lean_nat_dec_lt(v___x_861_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___y_864_; uint8_t v___y_865_; 
lean_dec(v___x_861_);
lean_inc(v_fst_835_);
{
struct lean_results_1 _res = l_Lean_Meta_substCore(v_mvarId_849_, v_fst_835_, v___x_863_, v_subst_851_, v___x_846_, v___x_863_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
v___y_864_ = _res.v0;
v___y_865_ = _res.v1;
}
if (v___y_865_ == 0)
{
lean_object* v_fst_866_; lean_object* v_snd_867_; size_t v_sz_868_; size_t v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v_fst_866_ = lean_ctor_get(v___y_864_, 0);
lean_inc(v_fst_866_);
v_snd_867_ = lean_ctor_get(v___y_864_, 1);
lean_inc(v_snd_867_);
lean_dec(v___y_864_);
v_sz_868_ = lean_array_size(v_newHs_850_);
v___x_869_ = ((size_t)0ULL);
v___x_870_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__1(v_fst_866_, v_sz_868_, v___x_869_, v_newHs_850_);
v___x_871_ = ((lean_object*)(l_Lean_Meta_instInhabitedCaseArraySizesSubgoal_default___closed__0));
v___x_872_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_872_, 0, v_snd_867_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
lean_ctor_set(v___x_872_, 2, v___x_870_);
lean_ctor_set(v___x_872_, 3, v_fst_866_);
v_a_855_ = v___x_872_;
goto v___jp_854_;
}
else
{
uint8_t v_tag_873_; 
lean_dec_ref(v_bs_x27_853_);
lean_dec_ref(v_newHs_850_);
lean_dec(v_xNamePrefix_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_fst_835_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_864_, v_tag_873_};
return _res;
}
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___f_879_; lean_object* v___y_880_; uint8_t v___y_881_; 
lean_dec_ref(v_newHs_850_);
lean_inc(v_fst_835_);
v___x_874_ = l_Lean_Meta_FVarSubst_get(v_subst_851_, v_fst_835_);
v___x_875_ = l_Lean_Expr_fvarId_x21(v___x_874_);
lean_dec_ref(v___x_874_);
v___x_876_ = lean_array_fget_borrowed(v_sizes_834_, v___x_861_);
lean_dec(v___x_861_);
lean_inc(v___x_875_);
v___x_877_ = l_Lean_mkFVar(v___x_875_);
v___x_878_ = lean_box(v___x_846_);
lean_inc(v_xNamePrefix_837_);
lean_inc(v___x_876_);
lean_inc_ref(v_a_836_);
lean_inc(v_mvarId_849_);
v___f_879_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___lam__0___boxed), 13, 8);
lean_closure_set(v___f_879_, 0, v___x_877_);
lean_closure_set(v___f_879_, 1, v_mvarId_849_);
lean_closure_set(v___f_879_, 2, v_a_836_);
lean_closure_set(v___f_879_, 3, v___x_876_);
lean_closure_set(v___f_879_, 4, v_xNamePrefix_837_);
lean_closure_set(v___f_879_, 5, v___x_875_);
lean_closure_set(v___f_879_, 6, v_subst_851_);
lean_closure_set(v___f_879_, 7, v___x_878_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(v_mvarId_849_, v___f_879_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
v___y_880_ = _res.v0;
v___y_881_ = _res.v1;
}
if (v___y_881_ == 0)
{
v_a_855_ = v___y_880_;
goto v___jp_854_;
}
else
{
uint8_t v_tag_882_; 
lean_dec_ref(v_bs_x27_853_);
lean_dec(v_xNamePrefix_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_fst_835_);
v_tag_882_ = 1;
struct lean_results_1 _res = {v___y_880_, v_tag_882_};
return _res;
}
}
v___jp_854_:
{
size_t v___x_856_; size_t v___x_857_; lean_object* v___x_858_; 
v___x_856_ = ((size_t)1ULL);
v___x_857_ = lean_usize_add(v_i_839_, v___x_856_);
v___x_858_ = lean_array_uset(v_bs_x27_853_, v_i_839_, v_a_855_);
v_i_839_ = v___x_857_;
v_bs_840_ = v___x_858_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg___boxed(lean_object* v_sizes_883_, lean_object* v_fst_884_, lean_object* v_a_885_, lean_object* v_xNamePrefix_886_, lean_object* v_sz_887_, lean_object* v_i_888_, lean_object* v_bs_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
size_t v_sz_boxed_895_; size_t v_i_boxed_896_; lean_object* v_res_897_; 
v_sz_boxed_895_ = lean_unbox_usize(v_sz_887_);
lean_dec(v_sz_887_);
v_i_boxed_896_ = lean_unbox_usize(v_i_888_);
lean_dec(v_i_888_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg(v_sizes_883_, v_fst_884_, v_a_885_, v_xNamePrefix_886_, v_sz_boxed_895_, v_i_boxed_896_, v_bs_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
v_res_897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_897_, 0, _res.v0);
}
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
lean_dec_ref(v_sizes_883_);
return v_res_897_;
}
}
static lean_object* _init_l_Lean_Meta_caseArraySizes___lam__0___closed__4(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; 
v___x_904_ = lean_box(0);
v___x_905_ = ((lean_object*)(l_Lean_Meta_caseArraySizes___lam__0___closed__3));
v___x_906_ = l_Lean_mkConst(v___x_905_, v___x_904_);
return v___x_906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseArraySizes___lam__0(lean_object* v___x_910_, lean_object* v___x_911_, lean_object* v_mvarId_912_, lean_object* v_sizes_913_, lean_object* v_hNamePrefix_914_, lean_object* v_a_915_, lean_object* v_xNamePrefix_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_){
_start:
{
lean_object* v___y_922_; uint8_t v___y_923_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_910_, v___x_911_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_922_ = _res.v0;
v___y_923_ = _res.v1;
}
if (v___y_923_ == 0)
{
lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___y_927_; uint8_t v___y_928_; 
v___x_924_ = ((lean_object*)(l_Lean_Meta_caseArraySizes___lam__0___closed__1));
v___x_925_ = lean_obj_once(&l_Lean_Meta_caseArraySizes___lam__0___closed__4, &l_Lean_Meta_caseArraySizes___lam__0___closed__4_once, _init_l_Lean_Meta_caseArraySizes___lam__0___closed__4);
v___x_926_ = ((lean_object*)(l_Lean_Meta_caseArraySizes___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_MVarId_assertExt(v_mvarId_912_, v___x_924_, v___x_925_, v___y_922_, v___x_926_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_927_ = _res.v0;
v___y_928_ = _res.v1;
}
if (v___y_928_ == 0)
{
uint8_t v___x_929_; lean_object* v___y_930_; uint8_t v___y_931_; 
v___x_929_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v___y_927_, v___x_929_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_930_ = _res.v0;
v___y_931_ = _res.v1;
}
if (v___y_931_ == 0)
{
lean_object* v_fst_932_; lean_object* v_snd_933_; lean_object* v___y_934_; uint8_t v___y_935_; 
v_fst_932_ = lean_ctor_get(v___y_930_, 0);
lean_inc(v_fst_932_);
v_snd_933_ = lean_ctor_get(v___y_930_, 1);
lean_inc(v_snd_933_);
lean_dec(v___y_930_);
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_snd_933_, v___x_929_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
if (v___y_935_ == 0)
{
lean_object* v_fst_936_; lean_object* v_snd_937_; size_t v_sz_938_; size_t v___x_939_; lean_object* v___x_940_; uint8_t v___x_941_; lean_object* v___y_942_; uint8_t v___y_943_; 
v_fst_936_ = lean_ctor_get(v___y_934_, 0);
lean_inc(v_fst_936_);
v_snd_937_ = lean_ctor_get(v___y_934_, 1);
lean_inc(v_snd_937_);
lean_dec(v___y_934_);
v_sz_938_ = lean_array_size(v_sizes_913_);
v___x_939_ = ((size_t)0ULL);
lean_inc_ref(v_sizes_913_);
v___x_940_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__0(v_sz_938_, v___x_939_, v_sizes_913_);
v___x_941_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_caseValues(v_snd_937_, v_fst_932_, v___x_940_, v_hNamePrefix_914_, v___x_941_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_942_ = _res.v0;
v___y_943_ = _res.v1;
}
if (v___y_943_ == 0)
{
size_t v_sz_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v_sz_944_ = lean_array_size(v___y_942_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg(v_sizes_913_, v_fst_936_, v_a_915_, v_xNamePrefix_916_, v_sz_944_, v___x_939_, v___y_942_, v___y_917_, v___y_918_, v___y_919_, v___y_920_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
lean_dec_ref(v_sizes_913_);
struct lean_results_1 _res = {v___y_945_, v___y_946_};
return _res;
}
else
{
uint8_t v_tag_947_; 
lean_dec(v_fst_936_);
lean_dec(v_xNamePrefix_916_);
lean_dec_ref(v_a_915_);
lean_dec_ref(v_sizes_913_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_942_, v_tag_947_};
return _res;
}
}
else
{
uint8_t v_tag_948_; 
lean_dec(v_fst_932_);
lean_dec(v_xNamePrefix_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_hNamePrefix_914_);
lean_dec_ref(v_sizes_913_);
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_934_, v_tag_948_};
return _res;
}
}
else
{
uint8_t v_tag_949_; 
lean_dec(v_xNamePrefix_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_hNamePrefix_914_);
lean_dec_ref(v_sizes_913_);
v_tag_949_ = 1;
struct lean_results_1 _res = {v___y_930_, v_tag_949_};
return _res;
}
}
else
{
uint8_t v_tag_950_; 
lean_dec(v_xNamePrefix_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_hNamePrefix_914_);
lean_dec_ref(v_sizes_913_);
v_tag_950_ = 1;
struct lean_results_1 _res = {v___y_927_, v_tag_950_};
return _res;
}
}
else
{
uint8_t v_tag_951_; 
lean_dec(v_xNamePrefix_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_hNamePrefix_914_);
lean_dec_ref(v_sizes_913_);
lean_dec(v_mvarId_912_);
v_tag_951_ = 1;
struct lean_results_1 _res = {v___y_922_, v_tag_951_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_caseArraySizes___lam__0___boxed(lean_object* v___x_952_, lean_object* v___x_953_, lean_object* v_mvarId_954_, lean_object* v_sizes_955_, lean_object* v_hNamePrefix_956_, lean_object* v_a_957_, lean_object* v_xNamePrefix_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_){
_start:
{
lean_object* v_res_964_; 
{
struct lean_results_1 _res = l_Lean_Meta_caseArraySizes___lam__0(v___x_952_, v___x_953_, v_mvarId_954_, v_sizes_955_, v_hNamePrefix_956_, v_a_957_, v_xNamePrefix_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
return v_res_964_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_caseArraySizes(lean_object* v_mvarId_969_, lean_object* v_fvarId_970_, lean_object* v_sizes_971_, lean_object* v_xNamePrefix_972_, lean_object* v_hNamePrefix_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_){
_start:
{
lean_object* v_a_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___f_984_; 
v_a_979_ = l_Lean_mkFVar(v_fvarId_970_);
v___x_980_ = ((lean_object*)(l_Lean_Meta_caseArraySizes___closed__1));
v___x_981_ = lean_unsigned_to_nat(1u);
v___x_982_ = lean_mk_empty_array_with_capacity(v___x_981_);
lean_inc_ref(v_a_979_);
v___x_983_ = lean_array_push(v___x_982_, v_a_979_);
lean_inc(v_mvarId_969_);
v___f_984_ = lean_alloc_closure((void*)(l_Lean_Meta_caseArraySizes___lam__0___boxed), 12, 7);
lean_closure_set(v___f_984_, 0, v___x_980_);
lean_closure_set(v___f_984_, 1, v___x_983_);
lean_closure_set(v___f_984_, 2, v_mvarId_969_);
lean_closure_set(v___f_984_, 3, v_sizes_971_);
lean_closure_set(v___f_984_, 4, v_hNamePrefix_973_);
lean_closure_set(v___f_984_, 5, v_a_979_);
lean_closure_set(v___f_984_, 6, v_xNamePrefix_972_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_caseArraySizes_spec__2___redArg(v_mvarId_969_, v___f_984_, v_a_974_, v_a_975_, v_a_976_, v_a_977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_caseArraySizes___boxed(lean_object* v_mvarId_987_, lean_object* v_fvarId_988_, lean_object* v_sizes_989_, lean_object* v_xNamePrefix_990_, lean_object* v_hNamePrefix_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_){
_start:
{
lean_object* v_res_997_; 
{
struct lean_results_1 _res = l_Lean_Meta_caseArraySizes(v_mvarId_987_, v_fvarId_988_, v_sizes_989_, v_xNamePrefix_990_, v_hNamePrefix_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_);
v_res_997_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_997_, 0, _res.v0);
}
lean_dec(v_a_995_);
lean_dec_ref(v_a_994_);
lean_dec(v_a_993_);
lean_dec_ref(v_a_992_);
return v_res_997_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3(lean_object* v_sizes_998_, lean_object* v_fst_999_, lean_object* v_a_1000_, lean_object* v_xNamePrefix_1001_, lean_object* v_as_1002_, size_t v_sz_1003_, size_t v_i_1004_, lean_object* v_bs_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___redArg(v_sizes_998_, v_fst_999_, v_a_1000_, v_xNamePrefix_1001_, v_sz_1003_, v_i_1004_, v_bs_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3___boxed(lean_object* v_sizes_1013_, lean_object* v_fst_1014_, lean_object* v_a_1015_, lean_object* v_xNamePrefix_1016_, lean_object* v_as_1017_, lean_object* v_sz_1018_, lean_object* v_i_1019_, lean_object* v_bs_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_){
_start:
{
size_t v_sz_boxed_1026_; size_t v_i_boxed_1027_; lean_object* v_res_1028_; 
v_sz_boxed_1026_ = lean_unbox_usize(v_sz_1018_);
lean_dec(v_sz_1018_);
v_i_boxed_1027_ = lean_unbox_usize(v_i_1019_);
lean_dec(v_i_1019_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Meta_caseArraySizes_spec__3(v_sizes_1013_, v_fst_1014_, v_a_1015_, v_xNamePrefix_1016_, v_as_1017_, v_sz_boxed_1026_, v_i_boxed_1027_, v_bs_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v___y_1024_);
lean_dec_ref(v___y_1023_);
lean_dec(v___y_1022_);
lean_dec_ref(v___y_1021_);
lean_dec_ref(v_as_1017_);
lean_dec_ref(v_sizes_1013_);
return v_res_1028_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_CaseValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_CaseArraySizes(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_CaseValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_CaseArraySizes(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_CaseValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Subst(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_CaseArraySizes(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_CaseValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Subst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_CaseArraySizes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_CaseArraySizes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_CaseArraySizes(builtin);
}
#ifdef __cplusplus
}
#endif
