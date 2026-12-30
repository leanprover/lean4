// Lean compiler output
// Module: Lean.Meta.Sym.Apply
// Imports: public import Lean.Meta.Sym.Pattern import Lean.Util.FindMVar import Init.Data.Range.Polymorphic.Iterators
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset_exclusive_no_dec(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_expr_instantiate_rev_range(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Pattern_unify_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_instantiateLevelParams(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_List_reverse___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_FindMVar_main(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkPatternFromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkPatternFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__0_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__4_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__5 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__5_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__6 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__6_value;
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "_private.Lean.Meta.Sym.Apply.0.Lean.Meta.Sym.markMatchedVars"};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.Meta.Sym.Apply"};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_sym_pre"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(219, 124, 57, 118, 127, 154, 73, 9)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__0_value),((lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value),((lean_object*)&l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "rule is not applicable to goal"};
static const lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1;
static const lean_string_object l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rule:"};
static const lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Array_instInhabited___redArg();
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(lean_object* v_msg_9_){
_start:
{
lean_object* v___f_10_; lean_object* v___f_11_; lean_object* v___f_12_; lean_object* v___f_13_; lean_object* v___f_14_; lean_object* v___f_15_; lean_object* v___f_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; 
v___f_10_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__0));
v___f_11_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__1));
v___f_12_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__2));
v___f_13_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__3));
v___f_14_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__4));
v___f_15_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__5));
v___f_16_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__6));
v___x_17_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_17_, 0, v___f_10_);
lean_ctor_set(v___x_17_, 1, v___f_11_);
v___x_18_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_18_, 0, v___x_17_);
lean_ctor_set(v___x_18_, 1, v___f_12_);
lean_ctor_set(v___x_18_, 2, v___f_13_);
lean_ctor_set(v___x_18_, 3, v___f_14_);
lean_ctor_set(v___x_18_, 4, v___f_15_);
v___x_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___f_16_);
v___x_20_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7, &l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7_once, _init_l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2___closed__7);
v___x_21_ = l_instInhabitedOfMonad___redArg(v___x_19_, v___x_20_);
v___x_22_ = lean_panic_fn_borrowed(v___x_21_, v_msg_9_);
lean_dec(v___x_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(lean_object* v_a_23_, lean_object* v_x_24_){
_start:
{
if (!lean_is_scalar(v_x_24_))
{
lean_object* v_key_26_; lean_object* v_value_27_; lean_object* v_tail_28_; uint8_t v___x_29_; 
v_key_26_ = lean_ctor_get(v_x_24_, 0);
v_value_27_ = lean_ctor_get(v_x_24_, 1);
v_tail_28_ = lean_ctor_get(v_x_24_, 2);
v___x_29_ = lean_name_eq(v_key_26_, v_a_23_);
if (v___x_29_ == 0)
{
v_x_24_ = v_tail_28_;
goto _start;
}
else
{
lean_object* v___x_31_; 
lean_inc(v_value_27_);
v___x_31_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_31_, 0, v_value_27_);
return v___x_31_;
}
}
else
{
lean_object* v___x_25_; 
v___x_25_ = lean_box(0);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg___boxed(lean_object* v_a_32_, lean_object* v_x_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(v_a_32_, v_x_33_);
lean_dec(v_x_33_);
lean_dec(v_a_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(lean_object* v___y_35_, lean_object* v_pattern_36_, lean_object* v_offset_37_, lean_object* v_upperBound_38_, lean_object* v___y_39_, lean_object* v_a_40_, lean_object* v_b_41_){
_start:
{
lean_object* v_a_43_; lean_object* v___y_48_; uint8_t v___x_51_; 
v___x_51_ = lean_nat_dec_lt(v_a_40_, v_upperBound_38_);
if (v___x_51_ == 0)
{
lean_dec(v_a_40_);
lean_dec(v_offset_37_);
return v_b_41_;
}
else
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_instInhabitedExpr;
if (lean_obj_tag(v___y_39_) == 1)
{
lean_object* v_val_56_; lean_object* v___x_57_; uint8_t v___x_58_; 
v_val_56_ = lean_ctor_get(v___y_39_, 0);
v___x_57_ = lean_array_get_size(v_val_56_);
v___x_58_ = lean_nat_dec_lt(v_a_40_, v___x_57_);
if (v___x_58_ == 0)
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_box(0);
lean_inc(v_offset_37_);
v___x_60_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_52_, v___y_35_, v_a_40_, v_pattern_36_, v_offset_37_, v_b_41_, v___x_59_);
v___y_48_ = v___x_60_;
goto v___jp_47_;
}
else
{
lean_object* v___x_61_; uint8_t v_isProof_62_; 
v___x_61_ = lean_array_fget_borrowed(v_val_56_, v_a_40_);
v_isProof_62_ = lean_ctor_get_uint8(v___x_61_, 0);
if (v_isProof_62_ == 0)
{
goto v___jp_53_;
}
else
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = lean_nat_dec_eq(v_offset_37_, v___x_63_);
if (v___x_64_ == 0)
{
v_a_43_ = v_b_41_;
goto v___jp_42_;
}
else
{
lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_65_ = lean_array_get_borrowed(v___x_52_, v___y_35_, v_a_40_);
v___x_66_ = l_Lean_Expr_isBVar(v___x_65_);
if (v___x_66_ == 0)
{
v_a_43_ = v_b_41_;
goto v___jp_42_;
}
else
{
goto v___jp_53_;
}
}
}
}
}
else
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = lean_box(0);
lean_inc(v_offset_37_);
v___x_68_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_52_, v___y_35_, v_a_40_, v_pattern_36_, v_offset_37_, v_b_41_, v___x_67_);
v___y_48_ = v___x_68_;
goto v___jp_47_;
}
v___jp_53_:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_box(0);
lean_inc(v_offset_37_);
v___x_55_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_52_, v___y_35_, v_a_40_, v_pattern_36_, v_offset_37_, v_b_41_, v___x_54_);
v___y_48_ = v___x_55_;
goto v___jp_47_;
}
}
v___jp_42_:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_unsigned_to_nat(1u);
v___x_45_ = lean_nat_add(v_a_40_, v___x_44_);
lean_dec(v_a_40_);
v_a_40_ = v___x_45_;
v_b_41_ = v_a_43_;
goto _start;
}
v___jp_47_:
{
if (lean_ptr_tag(v___y_48_) == 0)
{
lean_object* v_a_49_; 
lean_dec(v_a_40_);
lean_dec(v_offset_37_);
v_a_49_ = lean_ctor_get(v___y_48_, 0);
lean_inc(v_a_49_);
lean_dec_ref_known(v___y_48_, 1);
return v_a_49_;
}
else
{
lean_object* v_a_50_; 
v_a_50_ = lean_ctor_get(v___y_48_, 0);
lean_inc(v_a_50_);
lean_dec_ref_known(v___y_48_, 1);
v_a_43_ = v_a_50_;
goto v___jp_42_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4(void){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_74_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__3));
v___x_75_ = lean_unsigned_to_nat(27u);
v___x_76_ = lean_unsigned_to_nat(73u);
v___x_77_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__2));
v___x_78_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__1));
v___x_79_ = l_mkPanicMessageWithDecl(v___x_78_, v___x_77_, v___x_76_, v___x_75_, v___x_74_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(lean_object* v_pattern_80_, lean_object* v_e_81_, lean_object* v_offset_82_, lean_object* v_found_83_){
_start:
{
lean_object* v_d_85_; lean_object* v_b_86_; uint8_t v___x_91_; 
v___x_91_ = l_Lean_Expr_hasLooseBVars(v_e_81_);
if (v___x_91_ == 0)
{
lean_dec(v_offset_82_);
return v_found_83_;
}
else
{
switch(lean_ptr_tag(v_e_81_))
{
case 0:
{
lean_object* v_deBruijnIndex_92_; uint8_t v___x_93_; 
v_deBruijnIndex_92_ = lean_ctor_get(v_e_81_, 0);
v___x_93_ = lean_nat_dec_le(v_offset_82_, v_deBruijnIndex_92_);
if (v___x_93_ == 0)
{
lean_dec(v_offset_82_);
return v_found_83_;
}
else
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_94_ = lean_array_get_size(v_found_83_);
v___x_95_ = lean_nat_sub(v_deBruijnIndex_92_, v_offset_82_);
lean_dec(v_offset_82_);
v___x_96_ = lean_nat_sub(v___x_94_, v___x_95_);
lean_dec(v___x_95_);
v___x_97_ = lean_unsigned_to_nat(1u);
v___x_98_ = lean_nat_sub(v___x_96_, v___x_97_);
lean_dec(v___x_96_);
v___x_99_ = lean_box(v___x_93_);
v___x_100_ = lean_array_set(v_found_83_, v___x_98_, v___x_99_);
lean_dec(v___x_98_);
return v___x_100_;
}
}
case 5:
{
lean_object* v_f_101_; lean_object* v___y_103_; lean_object* v___y_104_; lean_object* v___y_110_; uint8_t v___x_116_; 
v_f_101_ = l_Lean_Expr_getAppFn(v_e_81_);
v___x_116_ = l_Lean_Expr_isApp(v_e_81_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; 
v___x_117_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__0));
v___y_110_ = v___x_117_;
goto v___jp_109_;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = l_Lean_Expr_getAppNumArgs(v_e_81_);
v___x_119_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_118_, v_e_81_);
lean_dec(v___x_118_);
v___y_110_ = v___x_119_;
goto v___jp_109_;
}
v___jp_102_:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v_found_107_; lean_object* v___x_108_; 
v___x_105_ = lean_array_get_size(v___y_103_);
v___x_106_ = lean_unsigned_to_nat(0u);
lean_inc(v_offset_82_);
v_found_107_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_80_, v_f_101_, v_offset_82_, v_found_83_);
lean_dec_ref(v_f_101_);
v___x_108_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v___y_103_, v_pattern_80_, v_offset_82_, v___x_105_, v___y_104_, v___x_106_, v_found_107_);
lean_dec(v___y_104_);
lean_dec_ref(v___y_103_);
return v___x_108_;
}
v___jp_109_:
{
lean_object* v___x_111_; 
v___x_111_ = l_Lean_Expr_constName_x3f(v_f_101_);
if (!lean_is_scalar(v___x_111_))
{
lean_object* v_val_113_; lean_object* v_fnInfos_114_; lean_object* v___x_115_; 
v_val_113_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_val_113_);
lean_dec_ref_known(v___x_111_, 1);
v_fnInfos_114_ = lean_ctor_get(v_pattern_80_, 4);
v___x_115_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(v_val_113_, v_fnInfos_114_);
lean_dec(v_val_113_);
v___y_103_ = v___y_110_;
v___y_104_ = v___x_115_;
goto v___jp_102_;
}
else
{
lean_object* v___x_112_; 
v___x_112_ = lean_box(0);
v___y_103_ = v___y_110_;
v___y_104_ = v___x_112_;
goto v___jp_102_;
}
}
}
case 7:
{
lean_object* v_binderType_120_; lean_object* v_body_121_; 
v_binderType_120_ = lean_ctor_get(v_e_81_, 1);
v_body_121_ = lean_ctor_get(v_e_81_, 2);
v_d_85_ = v_binderType_120_;
v_b_86_ = v_body_121_;
goto v___jp_84_;
}
case 6:
{
lean_object* v_binderType_122_; lean_object* v_body_123_; 
v_binderType_122_ = lean_ctor_get(v_e_81_, 1);
v_body_123_ = lean_ctor_get(v_e_81_, 2);
v_d_85_ = v_binderType_122_;
v_b_86_ = v_body_123_;
goto v___jp_84_;
}
case 10:
{
lean_object* v_expr_124_; 
v_expr_124_ = lean_ctor_get(v_e_81_, 1);
v_e_81_ = v_expr_124_;
goto _start;
}
case 8:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec_ref(v_found_83_);
lean_dec(v_offset_82_);
v___x_126_ = lean_obj_once(&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4, &l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4_once, _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4);
v___x_127_ = l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(v___x_126_);
return v___x_127_;
}
case 11:
{
lean_object* v___x_128_; lean_object* v___x_129_; 
lean_dec_ref(v_found_83_);
lean_dec(v_offset_82_);
v___x_128_ = lean_obj_once(&l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4, &l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4_once, _init_l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___closed__4);
v___x_129_ = l_panic___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__2(v___x_128_);
return v___x_129_;
}
default: 
{
lean_dec(v_offset_82_);
return v_found_83_;
}
}
}
v___jp_84_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_add(v_offset_82_, v___x_87_);
v___x_89_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_80_, v_d_85_, v_offset_82_, v_found_83_);
v_e_81_ = v_b_86_;
v_offset_82_ = v___x_88_;
v_found_83_ = v___x_89_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(lean_object* v___x_130_, lean_object* v___y_131_, lean_object* v_a_132_, lean_object* v_pattern_133_, lean_object* v_offset_134_, lean_object* v_b_135_, lean_object* v_____r_136_){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = lean_array_get_borrowed(v___x_130_, v___y_131_, v_a_132_);
v___x_138_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_133_, v___x_137_, v_offset_134_, v_b_135_);
v___x_139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0___boxed(lean_object* v___x_140_, lean_object* v___y_141_, lean_object* v_a_142_, lean_object* v_pattern_143_, lean_object* v_offset_144_, lean_object* v_b_145_, lean_object* v_____r_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___lam__0(v___x_140_, v___y_141_, v_a_142_, v_pattern_143_, v_offset_144_, v_b_145_, v_____r_146_);
lean_dec_ref(v_pattern_143_);
lean_dec(v_a_142_);
lean_dec_ref(v___y_141_);
lean_dec_ref(v___x_140_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg___boxed(lean_object* v___y_148_, lean_object* v_pattern_149_, lean_object* v_offset_150_, lean_object* v_upperBound_151_, lean_object* v___y_152_, lean_object* v_a_153_, lean_object* v_b_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v___y_148_, v_pattern_149_, v_offset_150_, v_upperBound_151_, v___y_152_, v_a_153_, v_b_154_);
lean_dec(v___y_152_);
lean_dec(v_upperBound_151_);
lean_dec_ref(v_pattern_149_);
lean_dec_ref(v___y_148_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars___boxed(lean_object* v_pattern_156_, lean_object* v_e_157_, lean_object* v_offset_158_, lean_object* v_found_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_156_, v_e_157_, v_offset_158_, v_found_159_);
lean_dec_ref(v_e_157_);
lean_dec_ref(v_pattern_156_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0(lean_object* v___y_161_, lean_object* v_pattern_162_, lean_object* v_offset_163_, lean_object* v_upperBound_164_, lean_object* v___y_165_, lean_object* v_inst_166_, lean_object* v_R_167_, lean_object* v_a_168_, lean_object* v_b_169_, lean_object* v_c_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___redArg(v___y_161_, v_pattern_162_, v_offset_163_, v_upperBound_164_, v___y_165_, v_a_168_, v_b_169_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0___boxed(lean_object* v___y_172_, lean_object* v_pattern_173_, lean_object* v_offset_174_, lean_object* v_upperBound_175_, lean_object* v___y_176_, lean_object* v_inst_177_, lean_object* v_R_178_, lean_object* v_a_179_, lean_object* v_b_180_, lean_object* v_c_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__0(v___y_172_, v_pattern_173_, v_offset_174_, v_upperBound_175_, v___y_176_, v_inst_177_, v_R_178_, v_a_179_, v_b_180_, v_c_181_);
lean_dec(v___y_176_);
lean_dec(v_upperBound_175_);
lean_dec_ref(v_pattern_173_);
lean_dec_ref(v___y_172_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1(lean_object* v_00_u03b2_183_, lean_object* v_a_184_, lean_object* v_x_185_){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___redArg(v_a_184_, v_x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1___boxed(lean_object* v_00_u03b2_187_, lean_object* v_a_188_, lean_object* v_x_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Lean_AssocList_find_x3f___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars_spec__1(v_00_u03b2_187_, v_a_188_, v_x_189_);
lean_dec(v_x_189_);
lean_dec(v_a_188_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(size_t v_sz_191_, size_t v_i_192_, lean_object* v_bs_193_){
_start:
{
uint8_t v___x_194_; 
v___x_194_ = lean_usize_dec_lt(v_i_192_, v_sz_191_);
if (v___x_194_ == 0)
{
return v_bs_193_;
}
else
{
lean_object* v_v_195_; uint8_t v_isInstance_196_; lean_object* v___x_197_; lean_object* v_bs_x27_198_; size_t v___x_199_; size_t v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v_v_195_ = lean_array_uget_borrowed(v_bs_193_, v_i_192_);
v_isInstance_196_ = lean_ctor_get_uint8(v_v_195_, 1);
v___x_197_ = lean_unsigned_to_nat(0u);
v_bs_x27_198_ = lean_array_uset(v_bs_193_, v_i_192_, v___x_197_);
v___x_199_ = ((size_t)1ULL);
v___x_200_ = lean_usize_add(v_i_192_, v___x_199_);
v___x_201_ = lean_box(v_isInstance_196_);
v___x_202_ = lean_array_uset(v_bs_x27_198_, v_i_192_, v___x_201_);
v_i_192_ = v___x_200_;
v_bs_193_ = v___x_202_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4___boxed(lean_object* v_sz_204_, lean_object* v_i_205_, lean_object* v_bs_206_){
_start:
{
size_t v_sz_boxed_207_; size_t v_i_boxed_208_; lean_object* v_res_209_; 
v_sz_boxed_207_ = lean_unbox_usize(v_sz_204_);
lean_dec(v_sz_204_);
v_i_boxed_208_ = lean_unbox_usize(v_i_205_);
lean_dec(v_i_205_);
v_res_209_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(v_sz_boxed_207_, v_i_boxed_208_, v_bs_206_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(size_t v_sz_213_, size_t v_i_214_, lean_object* v_bs_215_){
_start:
{
uint8_t v___x_216_; 
v___x_216_ = lean_usize_dec_lt(v_i_214_, v_sz_213_);
if (v___x_216_ == 0)
{
return v_bs_215_;
}
else
{
lean_object* v_auxPrefix_217_; lean_object* v___x_218_; lean_object* v_bs_x27_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; size_t v___x_223_; size_t v___x_224_; lean_object* v___x_225_; 
v_auxPrefix_217_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___closed__1));
v___x_218_ = lean_unsigned_to_nat(0u);
v_bs_x27_219_ = lean_array_uset(v_bs_215_, v_i_214_, v___x_218_);
v___x_220_ = lean_usize_to_nat(v_i_214_);
v___x_221_ = l_Lean_Name_num___override(v_auxPrefix_217_, v___x_220_);
v___x_222_ = l_Lean_mkFVar(v___x_221_);
v___x_223_ = ((size_t)1ULL);
v___x_224_ = lean_usize_add(v_i_214_, v___x_223_);
v___x_225_ = lean_array_uset(v_bs_x27_219_, v_i_214_, v___x_222_);
v_i_214_ = v___x_224_;
v_bs_215_ = v___x_225_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg___boxed(lean_object* v_sz_227_, lean_object* v_i_228_, lean_object* v_bs_229_){
_start:
{
size_t v_sz_boxed_230_; size_t v_i_boxed_231_; lean_object* v_res_232_; 
v_sz_boxed_230_ = lean_unbox_usize(v_sz_227_);
lean_dec(v_sz_227_);
v_i_boxed_231_ = lean_unbox_usize(v_i_228_);
lean_dec(v_i_228_);
v_res_232_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_boxed_230_, v_i_boxed_231_, v_bs_229_);
return v_res_232_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(lean_object* v_upperBound_233_, lean_object* v_found_234_, lean_object* v_argTypes_235_, lean_object* v___x_236_, lean_object* v_next_237_, lean_object* v_upperBound_238_, lean_object* v_a_239_, uint8_t v_b_240_){
_start:
{
uint8_t v_a_242_; uint8_t v___x_246_; 
v___x_246_ = lean_nat_dec_lt(v_a_239_, v_upperBound_233_);
if (v___x_246_ == 0)
{
lean_dec(v_a_239_);
return v_b_240_;
}
else
{
uint8_t v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_247_ = 0;
v___x_248_ = lean_box(v___x_247_);
v___x_249_ = lean_array_get(v___x_248_, v_found_234_, v_a_239_);
lean_dec(v___x_248_);
v___x_250_ = lean_unbox(v___x_249_);
lean_dec(v___x_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_251_ = l_Lean_instInhabitedExpr;
v___x_252_ = lean_array_get_borrowed(v___x_251_, v_argTypes_235_, v_a_239_);
v___x_253_ = l_Lean_Expr_fvarId_x21(v___x_236_);
v___x_254_ = l_Lean_Expr_containsFVar(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
v_a_242_ = v_b_240_;
goto v___jp_241_;
}
else
{
uint8_t v___x_255_; 
lean_dec(v_a_239_);
v___x_255_ = lean_nat_dec_lt(v_next_237_, v_upperBound_238_);
return v___x_255_;
}
}
else
{
v_a_242_ = v_b_240_;
goto v___jp_241_;
}
}
v___jp_241_:
{
lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = lean_nat_add(v_a_239_, v___x_243_);
lean_dec(v_a_239_);
v_a_239_ = v___x_244_;
v_b_240_ = v_a_242_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg___boxed(lean_object* v_upperBound_256_, lean_object* v_found_257_, lean_object* v_argTypes_258_, lean_object* v___x_259_, lean_object* v_next_260_, lean_object* v_upperBound_261_, lean_object* v_a_262_, lean_object* v_b_263_){
_start:
{
uint8_t v_b_boxed_264_; uint8_t v_res_265_; lean_object* v_r_266_; 
v_b_boxed_264_ = lean_unbox(v_b_263_);
v_res_265_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_upperBound_256_, v_found_257_, v_argTypes_258_, v___x_259_, v_next_260_, v_upperBound_261_, v_a_262_, v_b_boxed_264_);
lean_dec(v_upperBound_261_);
lean_dec(v_next_260_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v_argTypes_258_);
lean_dec_ref(v_found_257_);
lean_dec(v_upperBound_256_);
v_r_266_ = lean_box(v_res_265_);
return v_r_266_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(lean_object* v_upperBound_267_, lean_object* v_found_268_, lean_object* v_numArgs_269_, lean_object* v_auxVars_270_, lean_object* v_argTypes_271_, lean_object* v_a_272_, lean_object* v_b_273_){
_start:
{
lean_object* v_a_275_; uint8_t v___x_279_; 
v___x_279_ = lean_nat_dec_lt(v_a_272_, v_upperBound_267_);
if (v___x_279_ == 0)
{
lean_dec(v_a_272_);
return v_b_273_;
}
else
{
lean_object* v_fst_280_; lean_object* v_snd_281_; lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_306_; 
v_fst_280_ = lean_ctor_get(v_b_273_, 0);
v_snd_281_ = lean_ctor_get(v_b_273_, 1);
v_isSharedCheck_306_ = !lean_is_exclusive(v_b_273_);
if (v_isSharedCheck_306_ == 0)
{
v___x_283_ = v_b_273_;
v_isShared_284_ = v_isSharedCheck_306_;
goto v_resetjp_282_;
}
else
{
lean_inc(v_snd_281_);
lean_inc(v_fst_280_);
lean_dec(v_b_273_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_306_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_285_ = 0;
v___x_286_ = lean_box(v___x_285_);
v___x_287_ = lean_array_get(v___x_286_, v_found_268_, v_a_272_);
lean_dec(v___x_286_);
v___x_288_ = lean_unbox(v___x_287_);
if (v___x_288_ == 0)
{
lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; uint8_t v___x_293_; uint8_t v___x_294_; 
v___x_289_ = l_Lean_instInhabitedExpr;
v___x_290_ = lean_unsigned_to_nat(1u);
v___x_291_ = lean_nat_add(v_a_272_, v___x_290_);
v___x_292_ = lean_array_get_borrowed(v___x_289_, v_auxVars_270_, v_a_272_);
v___x_293_ = lean_unbox(v___x_287_);
lean_dec(v___x_287_);
v___x_294_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_numArgs_269_, v_found_268_, v_argTypes_271_, v___x_292_, v_a_272_, v_upperBound_267_, v___x_291_, v___x_293_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_297_; 
lean_inc(v_a_272_);
v___x_295_ = lean_array_push(v_snd_281_, v_a_272_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_295_);
v___x_297_ = v___x_283_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_fst_280_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
v_a_275_ = v___x_297_;
goto v___jp_274_;
}
}
else
{
lean_object* v___x_299_; lean_object* v___x_301_; 
lean_inc(v_a_272_);
v___x_299_ = lean_array_push(v_fst_280_, v_a_272_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v___x_299_);
v___x_301_ = v___x_283_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_302_; 
v_reuseFailAlloc_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_302_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_302_, 1, v_snd_281_);
v___x_301_ = v_reuseFailAlloc_302_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
v_a_275_ = v___x_301_;
goto v___jp_274_;
}
}
}
else
{
lean_object* v___x_304_; 
lean_dec(v___x_287_);
if (v_isShared_284_ == 0)
{
v___x_304_ = v___x_283_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_305_; 
v_reuseFailAlloc_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_305_, 0, v_fst_280_);
lean_ctor_set(v_reuseFailAlloc_305_, 1, v_snd_281_);
v___x_304_ = v_reuseFailAlloc_305_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
v_a_275_ = v___x_304_;
goto v___jp_274_;
}
}
}
}
v___jp_274_:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = lean_unsigned_to_nat(1u);
v___x_277_ = lean_nat_add(v_a_272_, v___x_276_);
lean_dec(v_a_272_);
v_a_272_ = v___x_277_;
v_b_273_ = v_a_275_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg___boxed(lean_object* v_upperBound_307_, lean_object* v_found_308_, lean_object* v_numArgs_309_, lean_object* v_auxVars_310_, lean_object* v_argTypes_311_, lean_object* v_a_312_, lean_object* v_b_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_upperBound_307_, v_found_308_, v_numArgs_309_, v_auxVars_310_, v_argTypes_311_, v_a_312_, v_b_313_);
lean_dec_ref(v_argTypes_311_);
lean_dec_ref(v_auxVars_310_);
lean_dec(v_numArgs_309_);
lean_dec_ref(v_found_308_);
lean_dec(v_upperBound_307_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(lean_object* v_auxVars_315_, size_t v_sz_316_, size_t v_i_317_, lean_object* v_bs_318_){
_start:
{
uint8_t v___x_319_; 
v___x_319_ = lean_usize_dec_lt(v_i_317_, v_sz_316_);
if (v___x_319_ == 0)
{
return v_bs_318_;
}
else
{
lean_object* v___x_320_; lean_object* v_xs_321_; lean_object* v_v_322_; lean_object* v_bs_x27_323_; lean_object* v___x_324_; lean_object* v___x_325_; size_t v___x_326_; size_t v___x_327_; lean_object* v___x_328_; 
v___x_320_ = lean_unsigned_to_nat(0u);
v_xs_321_ = lean_ensure_exclusive_array(v_bs_318_);
v_v_322_ = lean_array_uget_borrowed(v_xs_321_, v_i_317_);
v_bs_x27_323_ = lean_array_uset_exclusive_no_dec(v_xs_321_, v_i_317_, v___x_320_);
v___x_324_ = lean_usize_to_nat(v_i_317_);
v___x_325_ = lean_expr_instantiate_rev_range(v_v_322_, v___x_320_, v___x_324_, v_auxVars_315_);
lean_dec(v___x_324_);
lean_dec(v_v_322_);
v___x_326_ = ((size_t)1ULL);
v___x_327_ = lean_usize_add(v_i_317_, v___x_326_);
v___x_328_ = lean_array_uset(v_bs_x27_323_, v_i_317_, v___x_325_);
v_i_317_ = v___x_327_;
v_bs_318_ = v___x_328_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg___boxed(lean_object* v_auxVars_330_, lean_object* v_sz_331_, lean_object* v_i_332_, lean_object* v_bs_333_){
_start:
{
size_t v_sz_boxed_334_; size_t v_i_boxed_335_; lean_object* v_res_336_; 
v_sz_boxed_334_ = lean_unbox_usize(v_sz_331_);
lean_dec(v_sz_331_);
v_i_boxed_335_ = lean_unbox_usize(v_i_332_);
lean_dec(v_i_332_);
v_res_336_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_330_, v_sz_boxed_334_, v_i_boxed_335_, v_bs_333_);
lean_dec_ref(v_auxVars_330_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(lean_object* v_pattern_341_){
_start:
{
lean_object* v_varTypes_342_; lean_object* v_varInfos_x3f_343_; lean_object* v_pattern_344_; lean_object* v_numArgs_345_; lean_object* v___y_347_; 
v_varTypes_342_ = lean_ctor_get(v_pattern_341_, 1);
lean_inc_ref(v_varTypes_342_);
v_varInfos_x3f_343_ = lean_ctor_get(v_pattern_341_, 2);
v_pattern_344_ = lean_ctor_get(v_pattern_341_, 3);
lean_inc_ref(v_pattern_344_);
v_numArgs_345_ = lean_array_get_size(v_varTypes_342_);
if (lean_obj_tag(v_varInfos_x3f_343_) == 1)
{
lean_object* v_val_360_; size_t v_sz_361_; size_t v___x_362_; lean_object* v___x_363_; 
v_val_360_ = lean_ctor_get(v_varInfos_x3f_343_, 0);
v_sz_361_ = lean_array_size(v_val_360_);
v___x_362_ = ((size_t)0ULL);
lean_inc(v_val_360_);
v___x_363_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__4(v_sz_361_, v___x_362_, v_val_360_);
v___y_347_ = v___x_363_;
goto v___jp_346_;
}
else
{
uint8_t v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_364_ = 0;
v___x_365_ = lean_box(v___x_364_);
v___x_366_ = lean_mk_array(v_numArgs_345_, v___x_365_);
v___y_347_ = v___x_366_;
goto v___jp_346_;
}
v___jp_346_:
{
size_t v_sz_348_; size_t v___x_349_; lean_object* v_auxVars_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v_found_353_; lean_object* v_argTypes_354_; lean_object* v___x_355_; lean_object* v_fst_356_; lean_object* v_snd_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v_sz_348_ = lean_array_size(v_varTypes_342_);
v___x_349_ = ((size_t)0ULL);
lean_inc_ref(v_varTypes_342_);
v_auxVars_350_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_348_, v___x_349_, v_varTypes_342_);
v___x_351_ = lean_unsigned_to_nat(0u);
v___x_352_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos___closed__1));
v_found_353_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_markMatchedVars(v_pattern_341_, v_pattern_344_, v___x_351_, v___y_347_);
lean_dec_ref(v_pattern_344_);
lean_dec_ref(v_pattern_341_);
v_argTypes_354_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_350_, v_sz_348_, v___x_349_, v_varTypes_342_);
v___x_355_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_numArgs_345_, v_found_353_, v_numArgs_345_, v_auxVars_350_, v_argTypes_354_, v___x_351_, v___x_352_);
lean_dec_ref(v_argTypes_354_);
lean_dec_ref(v_auxVars_350_);
lean_dec_ref(v_found_353_);
v_fst_356_ = lean_ctor_get(v___x_355_, 0);
lean_inc(v_fst_356_);
v_snd_357_ = lean_ctor_get(v___x_355_, 1);
lean_inc(v_snd_357_);
lean_dec_ref(v___x_355_);
v___x_358_ = l_Array_append___redArg(v_snd_357_, v_fst_356_);
lean_dec(v_fst_356_);
v___x_359_ = lean_array_to_list(v___x_358_);
return v___x_359_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(lean_object* v_as_367_, size_t v_sz_368_, size_t v_i_369_, lean_object* v_bs_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___redArg(v_sz_368_, v_i_369_, v_bs_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0___boxed(lean_object* v_as_372_, lean_object* v_sz_373_, lean_object* v_i_374_, lean_object* v_bs_375_){
_start:
{
size_t v_sz_boxed_376_; size_t v_i_boxed_377_; lean_object* v_res_378_; 
v_sz_boxed_376_ = lean_unbox_usize(v_sz_373_);
lean_dec(v_sz_373_);
v_i_boxed_377_ = lean_unbox_usize(v_i_374_);
lean_dec(v_i_374_);
v_res_378_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__0(v_as_372_, v_sz_boxed_376_, v_i_boxed_377_, v_bs_375_);
lean_dec_ref(v_as_372_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(lean_object* v_auxVars_379_, lean_object* v_as_380_, size_t v_sz_381_, size_t v_i_382_, lean_object* v_bs_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___redArg(v_auxVars_379_, v_sz_381_, v_i_382_, v_bs_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1___boxed(lean_object* v_auxVars_385_, lean_object* v_as_386_, lean_object* v_sz_387_, lean_object* v_i_388_, lean_object* v_bs_389_){
_start:
{
size_t v_sz_boxed_390_; size_t v_i_boxed_391_; lean_object* v_res_392_; 
v_sz_boxed_390_ = lean_unbox_usize(v_sz_387_);
lean_dec(v_sz_387_);
v_i_boxed_391_ = lean_unbox_usize(v_i_388_);
lean_dec(v_i_388_);
v_res_392_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__1(v_auxVars_385_, v_as_386_, v_sz_boxed_390_, v_i_boxed_391_, v_bs_389_);
lean_dec_ref(v_as_386_);
lean_dec_ref(v_auxVars_385_);
return v_res_392_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(lean_object* v_upperBound_393_, lean_object* v_found_394_, lean_object* v_argTypes_395_, lean_object* v___x_396_, lean_object* v_next_397_, lean_object* v_upperBound_398_, lean_object* v_inst_399_, lean_object* v_R_400_, lean_object* v_a_401_, uint8_t v_b_402_, lean_object* v_c_403_){
_start:
{
uint8_t v___x_404_; 
v___x_404_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___redArg(v_upperBound_393_, v_found_394_, v_argTypes_395_, v___x_396_, v_next_397_, v_upperBound_398_, v_a_401_, v_b_402_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2___boxed(lean_object* v_upperBound_405_, lean_object* v_found_406_, lean_object* v_argTypes_407_, lean_object* v___x_408_, lean_object* v_next_409_, lean_object* v_upperBound_410_, lean_object* v_inst_411_, lean_object* v_R_412_, lean_object* v_a_413_, lean_object* v_b_414_, lean_object* v_c_415_){
_start:
{
uint8_t v_b_boxed_416_; uint8_t v_res_417_; lean_object* v_r_418_; 
v_b_boxed_416_ = lean_unbox(v_b_414_);
v_res_417_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__2(v_upperBound_405_, v_found_406_, v_argTypes_407_, v___x_408_, v_next_409_, v_upperBound_410_, v_inst_411_, v_R_412_, v_a_413_, v_b_boxed_416_, v_c_415_);
lean_dec(v_upperBound_410_);
lean_dec(v_next_409_);
lean_dec_ref(v___x_408_);
lean_dec_ref(v_argTypes_407_);
lean_dec_ref(v_found_406_);
lean_dec(v_upperBound_405_);
v_r_418_ = lean_box(v_res_417_);
return v_r_418_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(lean_object* v_upperBound_419_, lean_object* v_found_420_, lean_object* v_numArgs_421_, lean_object* v_auxVars_422_, lean_object* v_argTypes_423_, lean_object* v_inst_424_, lean_object* v_R_425_, lean_object* v_a_426_, lean_object* v_b_427_, lean_object* v_c_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___redArg(v_upperBound_419_, v_found_420_, v_numArgs_421_, v_auxVars_422_, v_argTypes_423_, v_a_426_, v_b_427_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3___boxed(lean_object* v_upperBound_430_, lean_object* v_found_431_, lean_object* v_numArgs_432_, lean_object* v_auxVars_433_, lean_object* v_argTypes_434_, lean_object* v_inst_435_, lean_object* v_R_436_, lean_object* v_a_437_, lean_object* v_b_438_, lean_object* v_c_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos_spec__3(v_upperBound_430_, v_found_431_, v_numArgs_432_, v_auxVars_433_, v_argTypes_434_, v_inst_435_, v_R_436_, v_a_437_, v_b_438_, v_c_439_);
lean_dec_ref(v_argTypes_434_);
lean_dec_ref(v_auxVars_433_);
lean_dec(v_numArgs_432_);
lean_dec_ref(v_found_431_);
lean_dec(v_upperBound_430_);
return v_res_440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkBackwardRuleFromDecl(lean_object* v_declName_441_, lean_object* v_num_x3f_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v___y_448_; uint8_t v___y_449_; 
lean_inc(v_declName_441_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkPatternFromDecl(v_declName_441_, v_num_x3f_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v_tag_454_; 
lean_inc(v___y_448_);
v___x_450_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v___y_448_);
v___x_451_ = lean_box(0);
v___x_452_ = l_Lean_mkConst(v_declName_441_, v___x_451_);
v___x_453_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
lean_ctor_set(v___x_453_, 1, v___y_448_);
lean_ctor_set(v___x_453_, 2, v___x_450_);
v_tag_454_ = 0;
struct lean_results_1 _res = {v___x_453_, v_tag_454_};
return _res;
}
else
{
uint8_t v_tag_455_; 
lean_dec(v_declName_441_);
v_tag_455_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_455_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromDecl___boxed(lean_object* v_declName_456_, lean_object* v_num_x3f_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkBackwardRuleFromDecl(v_declName_456_, v_num_x3f_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
v_res_463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_463_, 0, _res.v0);
}
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
if (!lean_is_scalar(v_a_464_))
{
lean_object* v_head_467_; lean_object* v_tail_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_477_; 
v_head_467_ = lean_ctor_get(v_a_464_, 0);
v_tail_468_ = lean_ctor_get(v_a_464_, 1);
v_isSharedCheck_477_ = !lean_is_exclusive(v_a_464_);
if (v_isSharedCheck_477_ == 0)
{
v___x_470_ = v_a_464_;
v_isShared_471_ = v_isSharedCheck_477_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_tail_468_);
lean_inc(v_head_467_);
lean_dec(v_a_464_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_477_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
lean_object* v___x_472_; lean_object* v___x_474_; 
v___x_472_ = l_Lean_mkLevelParam(v_head_467_);
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 1, v_a_465_);
lean_ctor_set(v___x_470_, 0, v___x_472_);
v___x_474_ = v___x_470_;
goto v_reusejp_473_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_472_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v_a_465_);
v___x_474_ = v_reuseFailAlloc_476_;
goto v_reusejp_473_;
}
v_reusejp_473_:
{
v_a_464_ = v_tail_468_;
v_a_465_ = v___x_474_;
goto _start;
}
}
}
else
{
lean_object* v___x_466_; 
v___x_466_ = l_List_reverse___redArg(v_a_465_);
return v___x_466_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_mkBackwardRuleFromExpr(lean_object* v_e_478_, lean_object* v_levelParams_479_, lean_object* v_num_x3f_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___y_486_; uint8_t v___y_487_; 
lean_inc_ref(v_e_478_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkPatternFromExpr(v_e_478_, v_levelParams_479_, v_num_x3f_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_object* v_levelParams_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v_tag_494_; 
v_levelParams_488_ = lean_ctor_get(v___y_486_, 0);
lean_inc(v___y_486_);
v___x_489_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkResultPos(v___y_486_);
v___x_490_ = lean_box(0);
lean_inc(v_levelParams_488_);
v___x_491_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_mkBackwardRuleFromExpr_spec__0(v_levelParams_488_, v___x_490_);
v___x_492_ = l_Lean_Expr_instantiateLevelParams(v_e_478_, v_levelParams_479_, v___x_491_);
lean_dec(v___x_491_);
lean_dec_ref(v_e_478_);
v___x_493_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v___y_486_);
lean_ctor_set(v___x_493_, 2, v___x_489_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___x_493_, v_tag_494_};
return _res;
}
else
{
uint8_t v_tag_495_; 
lean_dec_ref(v_e_478_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_486_, v_tag_495_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_mkBackwardRuleFromExpr___boxed(lean_object* v_e_496_, lean_object* v_levelParams_497_, lean_object* v_num_x3f_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkBackwardRuleFromExpr(v_e_496_, v_levelParams_497_, v_num_x3f_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec(v_levelParams_497_);
return v_res_504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(lean_object* v_expr_505_, lean_object* v_pattern_506_, lean_object* v_result_507_){
_start:
{
if (lean_ptr_tag(v_expr_505_) == 4)
{
lean_object* v_us_514_; 
v_us_514_ = lean_ctor_get(v_expr_505_, 1);
if (lean_obj_tag(v_us_514_) == 0)
{
lean_object* v_declName_515_; lean_object* v_us_516_; lean_object* v_args_517_; lean_object* v___x_518_; lean_object* v___x_519_; 
v_declName_515_ = lean_ctor_get(v_expr_505_, 0);
lean_inc(v_declName_515_);
lean_dec_ref_known(v_expr_505_, 2);
v_us_516_ = lean_ctor_get(v_result_507_, 0);
lean_inc(v_us_516_);
v_args_517_ = lean_ctor_get(v_result_507_, 1);
lean_inc_ref(v_args_517_);
lean_dec_ref(v_result_507_);
v___x_518_ = l_Lean_mkConst(v_declName_515_, v_us_516_);
v___x_519_ = l_Lean_mkAppN(v___x_518_, v_args_517_);
lean_dec_ref(v_args_517_);
return v___x_519_;
}
else
{
goto v___jp_508_;
}
}
else
{
goto v___jp_508_;
}
v___jp_508_:
{
lean_object* v_levelParams_509_; lean_object* v_us_510_; lean_object* v_args_511_; lean_object* v___x_512_; lean_object* v___x_513_; 
v_levelParams_509_ = lean_ctor_get(v_pattern_506_, 0);
v_us_510_ = lean_ctor_get(v_result_507_, 0);
lean_inc(v_us_510_);
v_args_511_ = lean_ctor_get(v_result_507_, 1);
lean_inc_ref(v_args_511_);
lean_dec_ref(v_result_507_);
v___x_512_ = l_Lean_Expr_instantiateLevelParams(v_expr_505_, v_levelParams_509_, v_us_510_);
lean_dec(v_us_510_);
lean_dec_ref(v_expr_505_);
v___x_513_ = l_Lean_mkAppN(v___x_512_, v_args_511_);
lean_dec_ref(v_args_511_);
return v___x_513_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue___boxed(lean_object* v_expr_520_, lean_object* v_pattern_521_, lean_object* v_result_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_520_, v_pattern_521_, v_result_522_);
lean_dec_ref(v_pattern_521_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(lean_object* v_x_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = lean_obj_tag_nat(v_x_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl___boxed(lean_object* v_x_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Lean_Meta_Sym_ApplyResult_ctorIdx___impl(v_x_526_);
lean_dec(v_x_526_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(lean_object* v_t_528_, lean_object* v_k_529_){
_start:
{
if (!lean_is_scalar(v_t_528_))
{
lean_object* v_mvarIds_530_; lean_object* v___x_531_; 
v_mvarIds_530_ = lean_ctor_get(v_t_528_, 0);
lean_inc(v_mvarIds_530_);
lean_dec_ref_known(v_t_528_, 1);
v___x_531_ = lean_apply_1(v_k_529_, v_mvarIds_530_);
return v___x_531_;
}
else
{
return v_k_529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim(lean_object* v_motive_532_, lean_object* v_ctorIdx_533_, lean_object* v_t_534_, lean_object* v_h_535_, lean_object* v_k_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_534_, v_k_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_ctorElim___boxed(lean_object* v_motive_538_, lean_object* v_ctorIdx_539_, lean_object* v_t_540_, lean_object* v_h_541_, lean_object* v_k_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_Meta_Sym_ApplyResult_ctorElim(v_motive_538_, v_ctorIdx_539_, v_t_540_, v_h_541_, v_k_542_);
lean_dec(v_ctorIdx_539_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim___redArg(lean_object* v_t_544_, lean_object* v_failed_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_544_, v_failed_545_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_failed_elim(lean_object* v_motive_547_, lean_object* v_t_548_, lean_object* v_h_549_, lean_object* v_failed_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_548_, v_failed_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim___redArg(lean_object* v_t_552_, lean_object* v_goals_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_552_, v_goals_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_ApplyResult_goals_elim(lean_object* v_motive_555_, lean_object* v_t_556_, lean_object* v_h_557_, lean_object* v_goals_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_Lean_Meta_Sym_ApplyResult_ctorElim___redArg(v_t_556_, v_goals_558_);
return v___x_559_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_560_, lean_object* v_k_561_, uint8_t v_miss_562_, size_t v_i_563_){
_start:
{
size_t v___x_564_; uint8_t v___x_565_; 
v___x_564_ = lean_array_size(v_keys_560_);
v___x_565_ = lean_usize_dec_lt(v_i_563_, v___x_564_);
if (v___x_565_ == 0)
{
return v_miss_562_;
}
else
{
lean_object* v_key_566_; uint8_t v___x_567_; 
v_key_566_ = lean_array_uget_borrowed(v_keys_560_, v_i_563_);
v___x_567_ = l_Lean_instBEqMVarId_beq(v_k_561_, v_key_566_);
if (v___x_567_ == 0)
{
size_t v___x_568_; size_t v___x_569_; 
v___x_568_ = ((size_t)1ULL);
v___x_569_ = lean_usize_add(v_i_563_, v___x_568_);
v_i_563_ = v___x_569_;
goto _start;
}
else
{
return v___x_567_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_571_, lean_object* v_k_572_, lean_object* v_miss_573_, lean_object* v_i_574_){
_start:
{
uint8_t v_miss_boxed_575_; size_t v_i_boxed_576_; uint8_t v_res_577_; lean_object* v_r_578_; 
v_miss_boxed_575_ = lean_unbox(v_miss_573_);
v_i_boxed_576_ = lean_unbox_usize(v_i_574_);
lean_dec(v_i_574_);
v_res_577_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_571_, v_k_572_, v_miss_boxed_575_, v_i_boxed_576_);
lean_dec(v_k_572_);
lean_dec_ref(v_keys_571_);
v_r_578_ = lean_box(v_res_577_);
return v_r_578_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_x_579_, size_t v_x_580_, lean_object* v_x_581_){
_start:
{
if (lean_ptr_tag(v_x_579_) == 0)
{
lean_object* v_es_582_; lean_object* v___x_583_; size_t v___x_584_; size_t v___x_585_; lean_object* v_j_586_; lean_object* v___x_587_; 
v_es_582_ = lean_ctor_get(v_x_579_, 0);
v___x_583_ = lean_box(2);
v___x_584_ = ((size_t)31ULL);
v___x_585_ = lean_usize_land(v_x_580_, v___x_584_);
v_j_586_ = lean_usize_to_nat(v___x_585_);
v___x_587_ = lean_array_get_borrowed(v___x_583_, v_es_582_, v_j_586_);
lean_dec(v_j_586_);
switch(lean_obj_tag(v___x_587_))
{
case 0:
{
lean_object* v_key_588_; uint8_t v___x_589_; 
v_key_588_ = lean_ctor_get(v___x_587_, 0);
v___x_589_ = l_Lean_instBEqMVarId_beq(v_x_581_, v_key_588_);
return v___x_589_;
}
case 1:
{
lean_object* v_node_590_; size_t v___x_591_; size_t v___x_592_; 
v_node_590_ = lean_ctor_get(v___x_587_, 0);
v___x_591_ = ((size_t)5ULL);
v___x_592_ = lean_usize_shift_right(v_x_580_, v___x_591_);
v_x_579_ = v_node_590_;
v_x_580_ = v___x_592_;
goto _start;
}
case 2:
{
uint8_t v___x_594_; 
v___x_594_ = 0;
return v___x_594_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_595_; uint8_t v___x_596_; size_t v_i_597_; uint8_t v___x_598_; 
v_ks_595_ = lean_ctor_get(v_x_579_, 0);
v___x_596_ = 0;
v_i_597_ = ((size_t)0ULL);
v___x_598_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_595_, v_x_581_, v___x_596_, v_i_597_);
return v___x_598_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_599_, lean_object* v_x_600_, lean_object* v_x_601_){
_start:
{
size_t v_x_664__boxed_602_; uint8_t v_res_603_; lean_object* v_r_604_; 
v_x_664__boxed_602_ = lean_unbox_usize(v_x_600_);
lean_dec(v_x_600_);
v_res_603_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_599_, v_x_664__boxed_602_, v_x_601_);
lean_dec(v_x_601_);
lean_dec_ref(v_x_599_);
v_r_604_ = lean_box(v_res_603_);
return v_r_604_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(lean_object* v_x_605_, lean_object* v_x_606_){
_start:
{
uint64_t v___x_607_; size_t v___x_608_; uint8_t v___x_609_; 
v___x_607_ = l_Lean_instHashableMVarId_hash(v_x_606_);
v___x_608_ = lean_uint64_to_usize(v___x_607_);
v___x_609_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_605_, v___x_608_, v_x_606_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_610_, lean_object* v_x_611_){
_start:
{
uint8_t v_res_612_; lean_object* v_r_613_; 
v_res_612_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_610_, v_x_611_);
lean_dec(v_x_611_);
lean_dec_ref(v_x_610_);
v_r_613_ = lean_box(v_res_612_);
return v_r_613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(lean_object* v_mvarId_614_, lean_object* v___y_615_){
_start:
{
lean_object* v___x_617_; lean_object* v_mctx_618_; lean_object* v_eAssignment_619_; uint8_t v___x_620_; uint8_t v_tag_621_; lean_object* v___x_622_; 
v___x_617_ = lean_st_ref_get(v___y_615_);
v_mctx_618_ = lean_ctor_get(v___x_617_, 0);
lean_inc_ref(v_mctx_618_);
lean_dec(v___x_617_);
v_eAssignment_619_ = lean_ctor_get(v_mctx_618_, 8);
lean_inc_ref(v_eAssignment_619_);
lean_dec_ref(v_mctx_618_);
v___x_620_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_eAssignment_619_, v_mvarId_614_);
lean_dec_ref(v_eAssignment_619_);
v_tag_621_ = 0;
v___x_622_ = lean_box(v___x_620_);
struct lean_results_1 _res = {v___x_622_, v_tag_621_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_res_626_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_623_, v___y_624_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_624_);
lean_dec(v_mvarId_623_);
return v_res_626_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(lean_object* v_arg_627_, lean_object* v_mvarCounter_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_){
_start:
{
if (lean_ptr_tag(v_arg_627_) == 2)
{
lean_object* v_mvarId_634_; lean_object* v___y_635_; uint8_t v___y_636_; lean_object* v___y_637_; uint8_t v___y_638_; 
v_mvarId_634_ = lean_ctor_get(v_arg_627_, 0);
lean_inc_n(v_mvarId_634_, 2);
lean_dec_ref_known(v_arg_627_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_634_, v_a_630_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_634_, v_a_629_, v_a_630_, v_a_631_, v_a_632_);
v___y_637_ = _res.v0;
v___y_638_ = _res.v1;
}
if (v___y_638_ == 0)
{
uint8_t v___x_642_; 
v___x_642_ = lean_unbox(v___y_635_);
lean_dec(v___y_635_);
if (v___x_642_ == 0)
{
lean_object* v_index_643_; uint8_t v___x_644_; 
v_index_643_ = lean_ctor_get(v___y_637_, 6);
lean_inc(v_index_643_);
lean_dec(v___y_637_);
v___x_644_ = lean_nat_dec_lt(v_index_643_, v_mvarCounter_628_);
lean_dec(v_index_643_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; uint8_t v_tag_646_; 
v___x_645_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_645_, 0, v_mvarId_634_);
v_tag_646_ = 0;
struct lean_results_1 _res = {v___x_645_, v_tag_646_};
return _res;
}
else
{
lean_dec(v_mvarId_634_);
goto v___jp_639_;
}
}
else
{
lean_dec(v___y_637_);
lean_dec(v_mvarId_634_);
goto v___jp_639_;
}
v___jp_639_:
{
lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_640_ = lean_box(0);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
}
else
{
uint8_t v_tag_647_; 
lean_dec(v___y_635_);
lean_dec(v_mvarId_634_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_637_, v_tag_647_};
return _res;
}
}
else
{
lean_object* v___x_648_; uint8_t v_tag_649_; 
lean_dec_ref(v_arg_627_);
v___x_648_ = lean_box(0);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f___boxed(lean_object* v_arg_650_, lean_object* v_mvarCounter_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_){
_start:
{
lean_object* v_res_657_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v_arg_650_, v_mvarCounter_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v_res_657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_657_, 0, _res.v0);
}
lean_dec(v_a_655_);
lean_dec_ref(v_a_654_);
lean_dec(v_a_653_);
lean_dec_ref(v_a_652_);
lean_dec(v_mvarCounter_651_);
return v_res_657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(lean_object* v_mvarId_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___redArg(v_mvarId_658_, v___y_660_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0___boxed(lean_object* v_mvarId_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
lean_object* v_res_672_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0(v_mvarId_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
v_res_672_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_672_, 0, _res.v0);
}
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
lean_dec(v_mvarId_666_);
return v_res_672_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(lean_object* v_00_u03b2_673_, lean_object* v_x_674_, lean_object* v_x_675_){
_start:
{
uint8_t v___x_676_; 
v___x_676_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___redArg(v_x_674_, v_x_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_677_, lean_object* v_x_678_, lean_object* v_x_679_){
_start:
{
uint8_t v_res_680_; lean_object* v_r_681_; 
v_res_680_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0(v_00_u03b2_677_, v_x_678_, v_x_679_);
lean_dec(v_x_679_);
lean_dec_ref(v_x_678_);
v_r_681_ = lean_box(v_res_680_);
return v_r_681_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_682_, lean_object* v_x_683_, size_t v_x_684_, lean_object* v_x_685_){
_start:
{
uint8_t v___x_686_; 
v___x_686_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___redArg(v_x_683_, v_x_684_, v_x_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_687_, lean_object* v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
size_t v_x_802__boxed_691_; uint8_t v_res_692_; lean_object* v_r_693_; 
v_x_802__boxed_691_ = lean_unbox_usize(v_x_689_);
lean_dec(v_x_689_);
v_res_692_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1(v_00_u03b2_687_, v_x_688_, v_x_802__boxed_691_, v_x_690_);
lean_dec(v_x_690_);
lean_dec_ref(v_x_688_);
v_r_693_ = lean_box(v_res_692_);
return v_r_693_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_694_, lean_object* v_keys_695_, lean_object* v_vals_696_, lean_object* v_heq_697_, lean_object* v_k_698_, uint8_t v_miss_699_, size_t v_i_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_695_, v_k_698_, v_miss_699_, v_i_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_702_, lean_object* v_keys_703_, lean_object* v_vals_704_, lean_object* v_heq_705_, lean_object* v_k_706_, lean_object* v_miss_707_, lean_object* v_i_708_){
_start:
{
uint8_t v_miss_boxed_709_; size_t v_i_boxed_710_; uint8_t v_res_711_; lean_object* v_r_712_; 
v_miss_boxed_709_ = lean_unbox(v_miss_707_);
v_i_boxed_710_ = lean_unbox_usize(v_i_708_);
lean_dec(v_i_708_);
v_res_711_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_702_, v_keys_703_, v_vals_704_, v_heq_705_, v_k_706_, v_miss_boxed_709_, v_i_boxed_710_);
lean_dec(v_k_706_);
lean_dec_ref(v_vals_704_);
lean_dec_ref(v_keys_703_);
v_r_712_ = lean_box(v_res_711_);
return v_r_712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(lean_object* v_mvarCounter_713_, lean_object* v_as_714_, size_t v_i_715_, size_t v_stop_716_, lean_object* v_b_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_a_724_; uint8_t v___x_729_; 
v___x_729_ = lean_usize_dec_eq(v_i_715_, v_stop_716_);
if (v___x_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___y_731_; uint8_t v___y_732_; 
v___x_730_ = lean_array_uget_borrowed(v_as_714_, v_i_715_);
lean_inc(v___x_730_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_getNewGoal_x3f(v___x_730_, v_mvarCounter_713_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v___y_731_ = _res.v0;
v___y_732_ = _res.v1;
}
if (v___y_732_ == 0)
{
if (!lean_is_scalar(v___y_731_))
{
lean_object* v_val_733_; lean_object* v___x_734_; 
v_val_733_ = lean_ctor_get(v___y_731_, 0);
lean_inc(v_val_733_);
lean_dec_ref_known(v___y_731_, 1);
v___x_734_ = lean_array_push(v_b_717_, v_val_733_);
v_a_724_ = v___x_734_;
goto v___jp_723_;
}
else
{
v_a_724_ = v_b_717_;
goto v___jp_723_;
}
}
else
{
uint8_t v_tag_735_; 
lean_dec_ref(v_b_717_);
v_tag_735_ = 1;
struct lean_results_1 _res = {v___y_731_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_736_; 
v_tag_736_ = 0;
struct lean_results_1 _res = {v_b_717_, v_tag_736_};
return _res;
}
v___jp_723_:
{
size_t v___x_725_; size_t v___x_726_; 
v___x_725_ = ((size_t)1ULL);
v___x_726_ = lean_usize_add(v_i_715_, v___x_725_);
v_i_715_ = v___x_726_;
v_b_717_ = v_a_724_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg___boxed(lean_object* v_mvarCounter_737_, lean_object* v_as_738_, lean_object* v_i_739_, lean_object* v_stop_740_, lean_object* v_b_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_){
_start:
{
size_t v_i_boxed_747_; size_t v_stop_boxed_748_; lean_object* v_res_749_; 
v_i_boxed_747_ = lean_unbox_usize(v_i_739_);
lean_dec(v_i_739_);
v_stop_boxed_748_ = lean_unbox_usize(v_stop_740_);
lean_dec(v_stop_740_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_737_, v_as_738_, v_i_boxed_747_, v_stop_boxed_748_, v_b_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
lean_dec_ref(v_as_738_);
lean_dec(v_mvarCounter_737_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(lean_object* v_mvarCounter_752_, lean_object* v_as_753_, lean_object* v_start_754_, lean_object* v_stop_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = ((lean_object*)(l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___closed__0));
v___x_764_ = lean_nat_dec_lt(v_start_754_, v_stop_755_);
if (v___x_764_ == 0)
{
uint8_t v_tag_765_; 
v_tag_765_ = 0;
struct lean_results_1 _res = {v___x_763_, v_tag_765_};
return _res;
}
else
{
lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_766_ = lean_array_get_size(v_as_753_);
v___x_767_ = lean_nat_dec_le(v_stop_755_, v___x_766_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; 
v___x_768_ = lean_nat_dec_lt(v_start_754_, v___x_766_);
if (v___x_768_ == 0)
{
uint8_t v_tag_769_; 
v_tag_769_ = 0;
struct lean_results_1 _res = {v___x_763_, v_tag_769_};
return _res;
}
else
{
size_t v___x_770_; size_t v___x_771_; 
v___x_770_ = lean_usize_of_nat(v_start_754_);
v___x_771_ = lean_usize_of_nat(v___x_766_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_752_, v_as_753_, v___x_770_, v___x_771_, v___x_763_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
}
}
else
{
size_t v___x_774_; size_t v___x_775_; 
v___x_774_ = lean_usize_of_nat(v_start_754_);
v___x_775_ = lean_usize_of_nat(v_stop_755_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_752_, v_as_753_, v___x_774_, v___x_775_, v___x_763_, v___y_758_, v___y_759_, v___y_760_, v___y_761_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0___boxed(lean_object* v_mvarCounter_778_, lean_object* v_as_779_, lean_object* v_start_780_, lean_object* v_stop_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_){
_start:
{
lean_object* v_res_789_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_778_, v_as_779_, v_start_780_, v_stop_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_, v___y_787_);
v_res_789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_789_, 0, _res.v0);
}
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v_stop_781_);
lean_dec(v_start_780_);
lean_dec_ref(v_as_779_);
lean_dec(v_mvarCounter_778_);
return v_res_789_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(size_t v_sz_790_, size_t v_i_791_, lean_object* v_bs_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
uint8_t v___x_798_; 
v___x_798_ = lean_usize_dec_lt(v_i_791_, v_sz_790_);
if (v___x_798_ == 0)
{
uint8_t v_tag_799_; 
v_tag_799_ = 0;
struct lean_results_1 _res = {v_bs_792_, v_tag_799_};
return _res;
}
else
{
lean_object* v_v_800_; lean_object* v___x_801_; lean_object* v_bs_x27_802_; lean_object* v___y_803_; uint8_t v___y_804_; 
v_v_800_ = lean_array_uget(v_bs_792_, v_i_791_);
v___x_801_ = lean_unsigned_to_nat(0u);
v_bs_x27_802_ = lean_array_uset(v_bs_792_, v_i_791_, v___x_801_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_v_800_, v___y_793_, v___y_794_, v___y_795_, v___y_796_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
lean_object* v_type_805_; size_t v___x_806_; size_t v___x_807_; lean_object* v___x_808_; 
v_type_805_ = lean_ctor_get(v___y_803_, 2);
lean_inc_ref(v_type_805_);
lean_dec(v___y_803_);
v___x_806_ = ((size_t)1ULL);
v___x_807_ = lean_usize_add(v_i_791_, v___x_806_);
v___x_808_ = lean_array_uset(v_bs_x27_802_, v_i_791_, v_type_805_);
v_i_791_ = v___x_807_;
v_bs_792_ = v___x_808_;
goto _start;
}
else
{
uint8_t v_tag_811_; 
lean_dec_ref(v_bs_x27_802_);
v_tag_811_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_811_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg___boxed(lean_object* v_sz_812_, lean_object* v_i_813_, lean_object* v_bs_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_){
_start:
{
size_t v_sz_boxed_820_; size_t v_i_boxed_821_; lean_object* v_res_822_; 
v_sz_boxed_820_ = lean_unbox_usize(v_sz_812_);
lean_dec(v_sz_812_);
v_i_boxed_821_ = lean_unbox_usize(v_i_813_);
lean_dec(v_i_813_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_boxed_820_, v_i_boxed_821_, v_bs_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
return v_res_822_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(lean_object* v_a_823_, lean_object* v_x_824_){
_start:
{
uint8_t v___x_825_; 
v___x_825_ = l_Lean_instBEqMVarId_beq(v_x_824_, v_a_823_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed(lean_object* v_a_826_, lean_object* v_x_827_){
_start:
{
uint8_t v_res_828_; lean_object* v_r_829_; 
v_res_828_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0(v_a_826_, v_x_827_);
lean_dec(v_x_827_);
lean_dec(v_a_826_);
v_r_829_ = lean_box(v_res_828_);
return v_r_829_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(lean_object* v_a_830_, lean_object* v_as_831_, size_t v_i_832_, size_t v_stop_833_){
_start:
{
uint8_t v___x_834_; 
v___x_834_ = lean_usize_dec_eq(v_i_832_, v_stop_833_);
if (v___x_834_ == 0)
{
lean_object* v___f_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
lean_inc(v_a_830_);
v___f_835_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_835_, 0, v_a_830_);
v___x_836_ = lean_array_uget_borrowed(v_as_831_, v_i_832_);
v___x_837_ = lean_box(0);
lean_inc(v___x_836_);
v___x_838_ = l_Lean_FindMVar_main(v___f_835_, v___x_836_, v___x_837_);
if (!lean_is_scalar(v___x_838_))
{
uint8_t v___x_842_; 
lean_dec_ref_known(v___x_838_, 1);
lean_dec(v_a_830_);
v___x_842_ = 1;
return v___x_842_;
}
else
{
size_t v___x_839_; size_t v___x_840_; 
v___x_839_ = ((size_t)1ULL);
v___x_840_ = lean_usize_add(v_i_832_, v___x_839_);
v_i_832_ = v___x_840_;
goto _start;
}
}
else
{
uint8_t v___x_843_; 
lean_dec(v_a_830_);
v___x_843_ = 0;
return v___x_843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2___boxed(lean_object* v_a_844_, lean_object* v_as_845_, lean_object* v_i_846_, lean_object* v_stop_847_){
_start:
{
size_t v_i_boxed_848_; size_t v_stop_boxed_849_; uint8_t v_res_850_; lean_object* v_r_851_; 
v_i_boxed_848_ = lean_unbox_usize(v_i_846_);
lean_dec(v_i_846_);
v_stop_boxed_849_ = lean_unbox_usize(v_stop_847_);
lean_dec(v_stop_847_);
v_res_850_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_844_, v_as_845_, v_i_boxed_848_, v_stop_boxed_849_);
lean_dec_ref(v_as_845_);
v_r_851_ = lean_box(v_res_850_);
return v_r_851_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(lean_object* v_a_852_, lean_object* v_as_853_, size_t v_sz_854_, size_t v_i_855_, lean_object* v_b_856_){
_start:
{
lean_object* v_a_859_; uint8_t v___x_864_; 
v___x_864_ = lean_usize_dec_lt(v_i_855_, v_sz_854_);
if (v___x_864_ == 0)
{
uint8_t v_tag_865_; 
v_tag_865_ = 0;
struct lean_results_1 _res = {v_b_856_, v_tag_865_};
return _res;
}
else
{
lean_object* v_fst_866_; lean_object* v_snd_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_885_; 
v_fst_866_ = lean_ctor_get(v_b_856_, 0);
v_snd_867_ = lean_ctor_get(v_b_856_, 1);
v_isSharedCheck_885_ = !lean_is_exclusive(v_b_856_);
if (v_isSharedCheck_885_ == 0)
{
v___x_869_ = v_b_856_;
v_isShared_870_ = v_isSharedCheck_885_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_snd_867_);
lean_inc(v_fst_866_);
lean_dec(v_b_856_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_885_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_871_; lean_object* v_a_872_; lean_object* v___x_878_; uint8_t v___x_879_; 
v___x_871_ = lean_unsigned_to_nat(0u);
v_a_872_ = lean_array_uget_borrowed(v_as_853_, v_i_855_);
v___x_878_ = lean_array_get_size(v_a_852_);
v___x_879_ = lean_nat_dec_lt(v___x_871_, v___x_878_);
if (v___x_879_ == 0)
{
goto v___jp_873_;
}
else
{
if (v___x_879_ == 0)
{
goto v___jp_873_;
}
else
{
size_t v___x_880_; size_t v___x_881_; uint8_t v___x_882_; 
v___x_880_ = ((size_t)0ULL);
v___x_881_ = lean_usize_of_nat(v___x_878_);
lean_inc(v_a_872_);
v___x_882_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__2(v_a_872_, v_a_852_, v___x_880_, v___x_881_);
if (v___x_882_ == 0)
{
goto v___jp_873_;
}
else
{
lean_object* v___x_883_; lean_object* v___x_884_; 
lean_del_object(v___x_869_);
lean_inc(v_a_872_);
v___x_883_ = lean_array_push(v_snd_867_, v_a_872_);
v___x_884_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_884_, 0, v_fst_866_);
lean_ctor_set(v___x_884_, 1, v___x_883_);
v_a_859_ = v___x_884_;
goto v___jp_858_;
}
}
}
v___jp_873_:
{
lean_object* v___x_874_; lean_object* v___x_876_; 
lean_inc(v_a_872_);
v___x_874_ = lean_array_push(v_fst_866_, v_a_872_);
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 0, v___x_874_);
v___x_876_ = v___x_869_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_877_; 
v_reuseFailAlloc_877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_877_, 0, v___x_874_);
lean_ctor_set(v_reuseFailAlloc_877_, 1, v_snd_867_);
v___x_876_ = v_reuseFailAlloc_877_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
v_a_859_ = v___x_876_;
goto v___jp_858_;
}
}
}
}
v___jp_858_:
{
size_t v___x_860_; size_t v___x_861_; 
v___x_860_ = ((size_t)1ULL);
v___x_861_ = lean_usize_add(v_i_855_, v___x_860_);
v_i_855_ = v___x_861_;
v_b_856_ = v_a_859_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg___boxed(lean_object* v_a_886_, lean_object* v_as_887_, lean_object* v_sz_888_, lean_object* v_i_889_, lean_object* v_b_890_, lean_object* v___y_891_){
_start:
{
size_t v_sz_boxed_892_; size_t v_i_boxed_893_; lean_object* v_res_894_; 
v_sz_boxed_892_ = lean_unbox_usize(v_sz_888_);
lean_dec(v_sz_888_);
v_i_boxed_893_ = lean_unbox_usize(v_i_889_);
lean_dec(v_i_889_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_886_, v_as_887_, v_sz_boxed_892_, v_i_boxed_893_, v_b_890_);
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
lean_dec_ref(v_as_887_);
lean_dec_ref(v_a_886_);
return v_res_894_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(lean_object* v_args_897_, lean_object* v_mvarCounter_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___y_908_; uint8_t v___y_909_; 
v___x_906_ = lean_unsigned_to_nat(0u);
v___x_907_ = lean_array_get_size(v_args_897_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0(v_mvarCounter_898_, v_args_897_, v___x_906_, v___x_907_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
if (v___y_909_ == 0)
{
size_t v_sz_910_; size_t v___x_911_; lean_object* v___y_912_; uint8_t v___y_913_; 
v_sz_910_ = lean_array_size(v___y_908_);
v___x_911_ = ((size_t)0ULL);
lean_inc(v___y_908_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_910_, v___x_911_, v___y_908_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v___y_912_ = _res.v0;
v___y_913_ = _res.v1;
}
if (v___y_913_ == 0)
{
lean_object* v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v___x_914_ = ((lean_object*)(l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___closed__0));
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v___y_912_, v___y_908_, v_sz_910_, v___x_911_, v___x_914_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
lean_dec(v___y_908_);
lean_dec(v___y_912_);
if (v___y_916_ == 0)
{
lean_object* v_fst_917_; lean_object* v_snd_918_; lean_object* v___x_919_; lean_object* v___x_920_; uint8_t v_tag_921_; 
v_fst_917_ = lean_ctor_get(v___y_915_, 0);
lean_inc(v_fst_917_);
v_snd_918_ = lean_ctor_get(v___y_915_, 1);
lean_inc(v_snd_918_);
lean_dec(v___y_915_);
v___x_919_ = l_Array_append___redArg(v_fst_917_, v_snd_918_);
lean_dec(v_snd_918_);
v___x_920_ = lean_array_to_list(v___x_919_);
v_tag_921_ = 0;
struct lean_results_1 _res = {v___x_920_, v_tag_921_};
return _res;
}
else
{
uint8_t v_tag_922_; 
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_915_, v_tag_922_};
return _res;
}
}
else
{
uint8_t v_tag_923_; 
lean_dec(v___y_908_);
v_tag_923_ = 1;
struct lean_results_1 _res = {v___y_912_, v_tag_923_};
return _res;
}
}
else
{
uint8_t v_tag_924_; 
v_tag_924_ = 1;
struct lean_results_1 _res = {v___y_908_, v_tag_924_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals___boxed(lean_object* v_args_925_, lean_object* v_mvarCounter_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_){
_start:
{
lean_object* v_res_934_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_925_, v_mvarCounter_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_, v_a_931_, v_a_932_);
v_res_934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_934_, 0, _res.v0);
}
lean_dec(v_a_932_);
lean_dec_ref(v_a_931_);
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec(v_a_928_);
lean_dec_ref(v_a_927_);
lean_dec(v_mvarCounter_926_);
lean_dec_ref(v_args_925_);
return v_res_934_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(size_t v_sz_935_, size_t v_i_936_, lean_object* v_bs_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___redArg(v_sz_935_, v_i_936_, v_bs_937_, v___y_940_, v___y_941_, v___y_942_, v___y_943_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1___boxed(lean_object* v_sz_947_, lean_object* v_i_948_, lean_object* v_bs_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
size_t v_sz_boxed_957_; size_t v_i_boxed_958_; lean_object* v_res_959_; 
v_sz_boxed_957_ = lean_unbox_usize(v_sz_947_);
lean_dec(v_sz_947_);
v_i_boxed_958_ = lean_unbox_usize(v_i_948_);
lean_dec(v_i_948_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__1(v_sz_boxed_957_, v_i_boxed_958_, v_bs_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_959_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec(v___y_951_);
lean_dec_ref(v___y_950_);
return v_res_959_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(lean_object* v_a_960_, lean_object* v_as_961_, size_t v_sz_962_, size_t v_i_963_, lean_object* v_b_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___redArg(v_a_960_, v_as_961_, v_sz_962_, v_i_963_, v_b_964_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3___boxed(lean_object* v_a_974_, lean_object* v_as_975_, lean_object* v_sz_976_, lean_object* v_i_977_, lean_object* v_b_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
size_t v_sz_boxed_986_; size_t v_i_boxed_987_; lean_object* v_res_988_; 
v_sz_boxed_986_ = lean_unbox_usize(v_sz_976_);
lean_dec(v_sz_976_);
v_i_boxed_987_ = lean_unbox_usize(v_i_977_);
lean_dec(v_i_977_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__3(v_a_974_, v_as_975_, v_sz_boxed_986_, v_i_boxed_987_, v_b_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
v_res_988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_988_, 0, _res.v0);
}
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec_ref(v_as_975_);
lean_dec_ref(v_a_974_);
return v_res_988_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(lean_object* v_mvarCounter_989_, lean_object* v_as_990_, size_t v_i_991_, size_t v_stop_992_, lean_object* v_b_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___redArg(v_mvarCounter_989_, v_as_990_, v_i_991_, v_stop_992_, v_b_993_, v___y_996_, v___y_997_, v___y_998_, v___y_999_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0___boxed(lean_object* v_mvarCounter_1003_, lean_object* v_as_1004_, lean_object* v_i_1005_, lean_object* v_stop_1006_, lean_object* v_b_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
size_t v_i_boxed_1015_; size_t v_stop_boxed_1016_; lean_object* v_res_1017_; 
v_i_boxed_1015_ = lean_unbox_usize(v_i_1005_);
lean_dec(v_i_1005_);
v_stop_boxed_1016_ = lean_unbox_usize(v_stop_1006_);
lean_dec(v_stop_1006_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00__private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals_spec__0_spec__0(v_mvarCounter_1003_, v_as_1004_, v_i_boxed_1015_, v_stop_boxed_1016_, v_b_1007_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v___y_1013_);
lean_dec_ref(v___y_1012_);
lean_dec(v___y_1011_);
lean_dec_ref(v___y_1010_);
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v_as_1004_);
lean_dec(v_mvarCounter_1003_);
return v_res_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(lean_object* v_x_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___x_1026_; 
lean_inc(v___y_1020_);
lean_inc_ref(v___y_1019_);
v___x_1026_ = lean_apply_7(v_x_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1026_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1026_);
lean_dec_ref(v___x_1026_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed(lean_object* v_x_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0(v_x_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_);
v_res_1035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1035_, 0, _res.v0);
}
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
return v_res_1035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(lean_object* v_mvarId_1036_, lean_object* v_x_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v___f_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
lean_inc(v___y_1039_);
lean_inc_ref(v___y_1038_);
v___f_1045_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1045_, 0, v_x_1037_);
lean_closure_set(v___f_1045_, 1, v___y_1038_);
lean_closure_set(v___f_1045_, 2, v___y_1039_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1036_, v___f_1045_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
struct lean_results_1 _res = {v___y_1046_, v___y_1047_};
return _res;
}
else
{
uint8_t v_tag_1048_; 
v_tag_1048_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1048_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg___boxed(lean_object* v_mvarId_1049_, lean_object* v_x_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v_res_1058_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1049_, v_x_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1058_, 0, _res.v0);
}
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(lean_object* v_00_u03b1_1059_, lean_object* v_mvarId_1060_, lean_object* v_x_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1060_, v_x_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___boxed(lean_object* v_00_u03b1_1071_, lean_object* v_mvarId_1072_, lean_object* v_x_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2(v_00_u03b1_1071_, v_mvarId_1072_, v_x_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
v_res_1081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1081_, 0, _res.v0);
}
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1081_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(lean_object* v_val_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_){
_start:
{
if (!lean_is_scalar(v_a_1083_))
{
lean_object* v_head_1086_; lean_object* v_tail_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1099_; 
v_head_1086_ = lean_ctor_get(v_a_1083_, 0);
v_tail_1087_ = lean_ctor_get(v_a_1083_, 1);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_a_1083_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1089_ = v_a_1083_;
v_isShared_1090_ = v_isSharedCheck_1099_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_tail_1087_);
lean_inc(v_head_1086_);
lean_dec(v_a_1083_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1099_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v_args_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1096_; 
v_args_1091_ = lean_ctor_get(v_val_1082_, 1);
v___x_1092_ = l_Lean_instInhabitedExpr;
v___x_1093_ = lean_array_get_borrowed(v___x_1092_, v_args_1091_, v_head_1086_);
lean_dec(v_head_1086_);
v___x_1094_ = l_Lean_Expr_mvarId_x21(v___x_1093_);
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 1, v_a_1084_);
lean_ctor_set(v___x_1089_, 0, v___x_1094_);
v___x_1096_ = v___x_1089_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1098_; 
v_reuseFailAlloc_1098_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1098_, 0, v___x_1094_);
lean_ctor_set(v_reuseFailAlloc_1098_, 1, v_a_1084_);
v___x_1096_ = v_reuseFailAlloc_1098_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
v_a_1083_ = v_tail_1087_;
v_a_1084_ = v___x_1096_;
goto _start;
}
}
}
else
{
lean_object* v___x_1085_; 
v___x_1085_ = l_List_reverse___redArg(v_a_1084_);
return v___x_1085_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1___boxed(lean_object* v_val_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_res_1103_; 
v_res_1103_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1100_, v_a_1101_, v_a_1102_);
lean_dec_ref(v_val_1100_);
return v_res_1103_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_1104_, lean_object* v_x_1105_, lean_object* v_x_1106_, lean_object* v_x_1107_){
_start:
{
lean_object* v_ks_1108_; lean_object* v_vs_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1133_; 
v_ks_1108_ = lean_ctor_get(v_x_1104_, 0);
v_vs_1109_ = lean_ctor_get(v_x_1104_, 1);
v_isSharedCheck_1133_ = !lean_is_exclusive(v_x_1104_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1111_ = v_x_1104_;
v_isShared_1112_ = v_isSharedCheck_1133_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_vs_1109_);
lean_inc(v_ks_1108_);
lean_dec(v_x_1104_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1133_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1113_ = lean_array_get_size(v_ks_1108_);
v___x_1114_ = lean_nat_dec_lt(v_x_1105_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1118_; 
lean_dec(v_x_1105_);
v___x_1115_ = lean_array_push(v_ks_1108_, v_x_1106_);
v___x_1116_ = lean_array_push(v_vs_1109_, v_x_1107_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1116_);
lean_ctor_set(v___x_1111_, 0, v___x_1115_);
v___x_1118_ = v___x_1111_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1115_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v___x_1116_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
else
{
lean_object* v_k_x27_1120_; uint8_t v___x_1121_; 
v_k_x27_1120_ = lean_array_fget_borrowed(v_ks_1108_, v_x_1105_);
v___x_1121_ = l_Lean_instBEqMVarId_beq(v_x_1106_, v_k_x27_1120_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1123_; 
if (v_isShared_1112_ == 0)
{
v___x_1123_ = v___x_1111_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_ks_1108_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v_vs_1109_);
v___x_1123_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; 
v___x_1124_ = lean_unsigned_to_nat(1u);
v___x_1125_ = lean_nat_add(v_x_1105_, v___x_1124_);
lean_dec(v_x_1105_);
v_x_1104_ = v___x_1123_;
v_x_1105_ = v___x_1125_;
goto _start;
}
}
else
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1131_; 
v___x_1128_ = lean_array_fset(v_ks_1108_, v_x_1105_, v_x_1106_);
v___x_1129_ = lean_array_fset(v_vs_1109_, v_x_1105_, v_x_1107_);
lean_dec(v_x_1105_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1129_);
lean_ctor_set(v___x_1111_, 0, v___x_1128_);
v___x_1131_ = v___x_1111_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1128_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_n_1134_, lean_object* v_k_1135_, lean_object* v_v_1136_){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1137_ = lean_unsigned_to_nat(0u);
v___x_1138_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_n_1134_, v___x_1137_, v_k_1135_, v_v_1136_);
return v___x_1138_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1139_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(lean_object* v_x_1140_, size_t v_x_1141_, size_t v_x_1142_, lean_object* v_x_1143_, lean_object* v_x_1144_){
_start:
{
if (lean_ptr_tag(v_x_1140_) == 0)
{
lean_object* v_es_1145_; size_t v___x_1146_; size_t v___x_1147_; lean_object* v_j_1148_; lean_object* v___x_1149_; uint8_t v___x_1150_; 
v_es_1145_ = lean_ctor_get(v_x_1140_, 0);
v___x_1146_ = ((size_t)31ULL);
v___x_1147_ = lean_usize_land(v_x_1141_, v___x_1146_);
v_j_1148_ = lean_usize_to_nat(v___x_1147_);
v___x_1149_ = lean_array_get_size(v_es_1145_);
v___x_1150_ = lean_nat_dec_lt(v_j_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_dec(v_j_1148_);
lean_dec(v_x_1144_);
lean_dec(v_x_1143_);
return v_x_1140_;
}
else
{
lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1190_; 
lean_inc_ref(v_es_1145_);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_x_1140_);
if (v_isSharedCheck_1190_ == 0)
{
lean_object* v_unused_1191_; 
v_unused_1191_ = lean_ctor_get(v_x_1140_, 0);
lean_dec(v_unused_1191_);
v___x_1152_ = v_x_1140_;
v_isShared_1153_ = v_isSharedCheck_1190_;
goto v_resetjp_1151_;
}
else
{
lean_dec(v_x_1140_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1190_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v_xs_1154_; lean_object* v_v_1155_; lean_object* v___x_1156_; lean_object* v_xs_x27_1157_; lean_object* v___y_1159_; 
v_xs_1154_ = lean_ensure_exclusive_array(v_es_1145_);
v_v_1155_ = lean_array_fget_borrowed(v_xs_1154_, v_j_1148_);
v___x_1156_ = lean_box(0);
v_xs_x27_1157_ = lean_array_fset_exclusive_no_dec(v_xs_1154_, v_j_1148_, v___x_1156_);
switch(lean_obj_tag(v_v_1155_))
{
case 0:
{
lean_object* v_key_1164_; lean_object* v_val_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1175_; 
v_key_1164_ = lean_ctor_get(v_v_1155_, 0);
v_val_1165_ = lean_ctor_get(v_v_1155_, 1);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_v_1155_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1167_ = v_v_1155_;
v_isShared_1168_ = v_isSharedCheck_1175_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_val_1165_);
lean_inc(v_key_1164_);
lean_dec(v_v_1155_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1175_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
uint8_t v___x_1169_; 
v___x_1169_ = l_Lean_instBEqMVarId_beq(v_x_1143_, v_key_1164_);
if (v___x_1169_ == 0)
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
lean_del_object(v___x_1167_);
v___x_1170_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1164_, v_val_1165_, v_x_1143_, v_x_1144_);
v___x_1171_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
v___y_1159_ = v___x_1171_;
goto v___jp_1158_;
}
else
{
lean_object* v___x_1173_; 
lean_dec(v_val_1165_);
lean_dec(v_key_1164_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 1, v_x_1144_);
lean_ctor_set(v___x_1167_, 0, v_x_1143_);
v___x_1173_ = v___x_1167_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_x_1143_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v_x_1144_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
v___y_1159_ = v___x_1173_;
goto v___jp_1158_;
}
}
}
}
case 1:
{
lean_object* v_node_1176_; lean_object* v___x_1178_; uint8_t v_isShared_1179_; uint8_t v_isSharedCheck_1188_; 
v_node_1176_ = lean_ctor_get(v_v_1155_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v_v_1155_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1178_ = v_v_1155_;
v_isShared_1179_ = v_isSharedCheck_1188_;
goto v_resetjp_1177_;
}
else
{
lean_inc(v_node_1176_);
lean_dec(v_v_1155_);
v___x_1178_ = lean_box(0);
v_isShared_1179_ = v_isSharedCheck_1188_;
goto v_resetjp_1177_;
}
v_resetjp_1177_:
{
size_t v___x_1180_; size_t v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1186_; 
v___x_1180_ = ((size_t)5ULL);
v___x_1181_ = lean_usize_shift_right(v_x_1141_, v___x_1180_);
v___x_1182_ = ((size_t)1ULL);
v___x_1183_ = lean_usize_add(v_x_1142_, v___x_1182_);
v___x_1184_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_node_1176_, v___x_1181_, v___x_1183_, v_x_1143_, v_x_1144_);
if (v_isShared_1179_ == 0)
{
lean_ctor_set(v___x_1178_, 0, v___x_1184_);
v___x_1186_ = v___x_1178_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1184_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
v___y_1159_ = v___x_1186_;
goto v___jp_1158_;
}
}
}
case 2:
{
lean_object* v___x_1189_; 
v___x_1189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1189_, 0, v_x_1143_);
lean_ctor_set(v___x_1189_, 1, v_x_1144_);
v___y_1159_ = v___x_1189_;
goto v___jp_1158_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1158_:
{
lean_object* v___x_1160_; lean_object* v___x_1162_; 
v___x_1160_ = lean_array_fset(v_xs_x27_1157_, v_j_1148_, v___y_1159_);
lean_dec(v_j_1148_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 0, v___x_1160_);
v___x_1162_ = v___x_1152_;
goto v_reusejp_1161_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v___x_1160_);
v___x_1162_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1161_;
}
v_reusejp_1161_:
{
return v___x_1162_;
}
}
}
}
}
else
{
lean_object* v_ks_1192_; lean_object* v_vs_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1211_; 
v_ks_1192_ = lean_ctor_get(v_x_1140_, 0);
v_vs_1193_ = lean_ctor_get(v_x_1140_, 1);
v_isSharedCheck_1211_ = !lean_is_exclusive(v_x_1140_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1195_ = v_x_1140_;
v_isShared_1196_ = v_isSharedCheck_1211_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_vs_1193_);
lean_inc(v_ks_1192_);
lean_dec(v_x_1140_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1211_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v_ks_1192_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_vs_1193_);
v___x_1198_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v_newNode_1199_; size_t v___x_1200_; uint8_t v___x_1201_; 
v_newNode_1199_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v___x_1198_, v_x_1143_, v_x_1144_);
v___x_1200_ = ((size_t)7ULL);
v___x_1201_ = lean_usize_dec_le(v___x_1200_, v_x_1142_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1202_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1199_);
v___x_1203_ = lean_unsigned_to_nat(4u);
v___x_1204_ = lean_nat_dec_lt(v___x_1202_, v___x_1203_);
lean_dec(v___x_1202_);
if (v___x_1204_ == 0)
{
lean_object* v_ks_1205_; lean_object* v_vs_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v_ks_1205_ = lean_ctor_get(v_newNode_1199_, 0);
lean_inc_ref(v_ks_1205_);
v_vs_1206_ = lean_ctor_get(v_newNode_1199_, 1);
lean_inc_ref(v_vs_1206_);
lean_dec_ref(v_newNode_1199_);
v___x_1207_ = lean_unsigned_to_nat(0u);
v___x_1208_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_1209_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_x_1142_, v_ks_1205_, v_vs_1206_, v___x_1207_, v___x_1208_);
lean_dec_ref(v_vs_1206_);
lean_dec_ref(v_ks_1205_);
return v___x_1209_;
}
else
{
return v_newNode_1199_;
}
}
else
{
return v_newNode_1199_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(size_t v_depth_1212_, lean_object* v_keys_1213_, lean_object* v_vals_1214_, lean_object* v_i_1215_, lean_object* v_entries_1216_){
_start:
{
lean_object* v___x_1217_; uint8_t v___x_1218_; 
v___x_1217_ = lean_array_get_size(v_keys_1213_);
v___x_1218_ = lean_nat_dec_lt(v_i_1215_, v___x_1217_);
if (v___x_1218_ == 0)
{
lean_dec(v_i_1215_);
return v_entries_1216_;
}
else
{
lean_object* v_k_1219_; lean_object* v_v_1220_; uint64_t v___x_1221_; size_t v_h_1222_; size_t v___x_1223_; lean_object* v___x_1224_; size_t v___x_1225_; size_t v___x_1226_; size_t v___x_1227_; size_t v_h_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; 
v_k_1219_ = lean_array_fget_borrowed(v_keys_1213_, v_i_1215_);
v_v_1220_ = lean_array_fget_borrowed(v_vals_1214_, v_i_1215_);
v___x_1221_ = l_Lean_instHashableMVarId_hash(v_k_1219_);
v_h_1222_ = lean_uint64_to_usize(v___x_1221_);
v___x_1223_ = ((size_t)5ULL);
v___x_1224_ = lean_unsigned_to_nat(1u);
v___x_1225_ = ((size_t)1ULL);
v___x_1226_ = lean_usize_sub(v_depth_1212_, v___x_1225_);
v___x_1227_ = lean_usize_mul(v___x_1223_, v___x_1226_);
v_h_1228_ = lean_usize_shift_right(v_h_1222_, v___x_1227_);
v___x_1229_ = lean_nat_add(v_i_1215_, v___x_1224_);
lean_dec(v_i_1215_);
lean_inc(v_v_1220_);
lean_inc(v_k_1219_);
v___x_1230_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_entries_1216_, v_h_1228_, v_depth_1212_, v_k_1219_, v_v_1220_);
v_i_1215_ = v___x_1229_;
v_entries_1216_ = v___x_1230_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_depth_1232_, lean_object* v_keys_1233_, lean_object* v_vals_1234_, lean_object* v_i_1235_, lean_object* v_entries_1236_){
_start:
{
size_t v_depth_boxed_1237_; lean_object* v_res_1238_; 
v_depth_boxed_1237_ = lean_unbox_usize(v_depth_1232_);
lean_dec(v_depth_1232_);
v_res_1238_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_boxed_1237_, v_keys_1233_, v_vals_1234_, v_i_1235_, v_entries_1236_);
lean_dec_ref(v_vals_1234_);
lean_dec_ref(v_keys_1233_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_1239_, lean_object* v_x_1240_, lean_object* v_x_1241_, lean_object* v_x_1242_, lean_object* v_x_1243_){
_start:
{
size_t v_x_4196__boxed_1244_; size_t v_x_4197__boxed_1245_; lean_object* v_res_1246_; 
v_x_4196__boxed_1244_ = lean_unbox_usize(v_x_1240_);
lean_dec(v_x_1240_);
v_x_4197__boxed_1245_ = lean_unbox_usize(v_x_1241_);
lean_dec(v_x_1241_);
v_res_1246_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1239_, v_x_4196__boxed_1244_, v_x_4197__boxed_1245_, v_x_1242_, v_x_1243_);
return v_res_1246_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(lean_object* v_x_1247_, lean_object* v_x_1248_, lean_object* v_x_1249_){
_start:
{
uint64_t v___x_1250_; size_t v___x_1251_; size_t v___x_1252_; lean_object* v___x_1253_; 
v___x_1250_ = l_Lean_instHashableMVarId_hash(v_x_1248_);
v___x_1251_ = lean_uint64_to_usize(v___x_1250_);
v___x_1252_ = ((size_t)1ULL);
v___x_1253_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1247_, v___x_1251_, v___x_1252_, v_x_1248_, v_x_1249_);
return v___x_1253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(lean_object* v_mvarId_1254_, lean_object* v_val_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v___x_1258_; lean_object* v_mctx_1259_; lean_object* v_cache_1260_; lean_object* v_zetaDeltaFVarIds_1261_; lean_object* v_postponed_1262_; lean_object* v_diag_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1292_; 
v___x_1258_ = lean_st_ref_take(v___y_1256_);
v_mctx_1259_ = lean_ctor_get(v___x_1258_, 0);
v_cache_1260_ = lean_ctor_get(v___x_1258_, 1);
v_zetaDeltaFVarIds_1261_ = lean_ctor_get(v___x_1258_, 2);
v_postponed_1262_ = lean_ctor_get(v___x_1258_, 3);
v_diag_1263_ = lean_ctor_get(v___x_1258_, 4);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___x_1258_);
if (v_isSharedCheck_1292_ == 0)
{
v___x_1265_ = v___x_1258_;
v_isShared_1266_ = v_isSharedCheck_1292_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_diag_1263_);
lean_inc(v_postponed_1262_);
lean_inc(v_zetaDeltaFVarIds_1261_);
lean_inc(v_cache_1260_);
lean_inc(v_mctx_1259_);
lean_dec(v___x_1258_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1292_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v_depth_1267_; lean_object* v_levelAssignDepth_1268_; lean_object* v_lmvarCounter_1269_; lean_object* v_mvarCounter_1270_; lean_object* v_lDecls_1271_; lean_object* v_decls_1272_; lean_object* v_userNames_1273_; lean_object* v_lAssignment_1274_; lean_object* v_eAssignment_1275_; lean_object* v_dAssignment_1276_; lean_object* v_instanceTypedMVars_1277_; lean_object* v___x_1279_; uint8_t v_isShared_1280_; uint8_t v_isSharedCheck_1291_; 
v_depth_1267_ = lean_ctor_get(v_mctx_1259_, 0);
v_levelAssignDepth_1268_ = lean_ctor_get(v_mctx_1259_, 1);
v_lmvarCounter_1269_ = lean_ctor_get(v_mctx_1259_, 2);
v_mvarCounter_1270_ = lean_ctor_get(v_mctx_1259_, 3);
v_lDecls_1271_ = lean_ctor_get(v_mctx_1259_, 4);
v_decls_1272_ = lean_ctor_get(v_mctx_1259_, 5);
v_userNames_1273_ = lean_ctor_get(v_mctx_1259_, 6);
v_lAssignment_1274_ = lean_ctor_get(v_mctx_1259_, 7);
v_eAssignment_1275_ = lean_ctor_get(v_mctx_1259_, 8);
v_dAssignment_1276_ = lean_ctor_get(v_mctx_1259_, 9);
v_instanceTypedMVars_1277_ = lean_ctor_get(v_mctx_1259_, 10);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_mctx_1259_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1279_ = v_mctx_1259_;
v_isShared_1280_ = v_isSharedCheck_1291_;
goto v_resetjp_1278_;
}
else
{
lean_inc(v_instanceTypedMVars_1277_);
lean_inc(v_dAssignment_1276_);
lean_inc(v_eAssignment_1275_);
lean_inc(v_lAssignment_1274_);
lean_inc(v_userNames_1273_);
lean_inc(v_decls_1272_);
lean_inc(v_lDecls_1271_);
lean_inc(v_mvarCounter_1270_);
lean_inc(v_lmvarCounter_1269_);
lean_inc(v_levelAssignDepth_1268_);
lean_inc(v_depth_1267_);
lean_dec(v_mctx_1259_);
v___x_1279_ = lean_box(0);
v_isShared_1280_ = v_isSharedCheck_1291_;
goto v_resetjp_1278_;
}
v_resetjp_1278_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1281_ = lean_box(0);
v___x_1282_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_eAssignment_1275_, v_mvarId_1254_, v_val_1255_);
if (v_isShared_1280_ == 0)
{
lean_ctor_set(v___x_1279_, 8, v___x_1282_);
v___x_1284_ = v___x_1279_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v_depth_1267_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_levelAssignDepth_1268_);
lean_ctor_set(v_reuseFailAlloc_1290_, 2, v_lmvarCounter_1269_);
lean_ctor_set(v_reuseFailAlloc_1290_, 3, v_mvarCounter_1270_);
lean_ctor_set(v_reuseFailAlloc_1290_, 4, v_lDecls_1271_);
lean_ctor_set(v_reuseFailAlloc_1290_, 5, v_decls_1272_);
lean_ctor_set(v_reuseFailAlloc_1290_, 6, v_userNames_1273_);
lean_ctor_set(v_reuseFailAlloc_1290_, 7, v_lAssignment_1274_);
lean_ctor_set(v_reuseFailAlloc_1290_, 8, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1290_, 9, v_dAssignment_1276_);
lean_ctor_set(v_reuseFailAlloc_1290_, 10, v_instanceTypedMVars_1277_);
v___x_1284_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
lean_object* v___x_1286_; 
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v___x_1284_);
v___x_1286_ = v___x_1265_;
goto v_reusejp_1285_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v___x_1284_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_cache_1260_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_zetaDeltaFVarIds_1261_);
lean_ctor_set(v_reuseFailAlloc_1289_, 3, v_postponed_1262_);
lean_ctor_set(v_reuseFailAlloc_1289_, 4, v_diag_1263_);
v___x_1286_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1285_;
}
v_reusejp_1285_:
{
lean_object* v___x_1287_; uint8_t v_tag_1288_; 
v___x_1287_ = lean_st_ref_put(v___y_1256_, v___x_1286_);
v_tag_1288_ = 0;
struct lean_results_1 _res = {v___x_1281_, v_tag_1288_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg___boxed(lean_object* v_mvarId_1293_, lean_object* v_val_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
lean_object* v_res_1297_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1293_, v_val_1294_, v___y_1295_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v___y_1295_);
return v_res_1297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply___lam__0(lean_object* v_mvarId_1298_, lean_object* v_rule_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
lean_object* v___y_1307_; uint8_t v___y_1308_; 
lean_inc(v_mvarId_1298_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_1298_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1307_ = _res.v0;
v___y_1308_ = _res.v1;
}
if (v___y_1308_ == 0)
{
lean_object* v___x_1309_; lean_object* v_mctx_1310_; lean_object* v___y_1312_; lean_object* v_expr_1329_; lean_object* v_pattern_1330_; lean_object* v_resultPos_1331_; lean_object* v_type_1332_; uint8_t v___x_1333_; lean_object* v___y_1334_; uint8_t v___y_1335_; 
v___x_1309_ = lean_st_ref_get(v___y_1303_);
v_mctx_1310_ = lean_ctor_get(v___x_1309_, 0);
lean_inc_ref(v_mctx_1310_);
lean_dec(v___x_1309_);
v_expr_1329_ = lean_ctor_get(v_rule_1299_, 0);
lean_inc_ref(v_expr_1329_);
v_pattern_1330_ = lean_ctor_get(v_rule_1299_, 1);
lean_inc_ref_n(v_pattern_1330_, 2);
v_resultPos_1331_ = lean_ctor_get(v_rule_1299_, 2);
lean_inc(v_resultPos_1331_);
lean_dec_ref(v_rule_1299_);
v_type_1332_ = lean_ctor_get(v___y_1307_, 2);
lean_inc_ref(v_type_1332_);
lean_dec(v___y_1307_);
v___x_1333_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Pattern_unify_x3f(v_pattern_1330_, v_type_1332_, v___x_1333_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1334_ = _res.v0;
v___y_1335_ = _res.v1;
}
if (v___y_1335_ == 0)
{
if (lean_obj_tag(v___y_1334_) == 1)
{
lean_object* v_val_1336_; lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1363_; 
v_val_1336_ = lean_ctor_get(v___y_1334_, 0);
v_isSharedCheck_1363_ = !lean_is_exclusive(v___y_1334_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1338_ = v___y_1334_;
v_isShared_1339_ = v_isSharedCheck_1363_;
goto v_resetjp_1337_;
}
else
{
lean_inc(v_val_1336_);
lean_dec(v___y_1334_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1363_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v_args_1340_; uint8_t v_assignedOld_1341_; lean_object* v_unresolvedInsts_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_args_1340_ = lean_ctor_get(v_val_1336_, 1);
v_assignedOld_1341_ = lean_ctor_get_uint8(v_val_1336_, sizeof(void*)*3);
v_unresolvedInsts_1342_ = lean_ctor_get(v_val_1336_, 2);
v___x_1343_ = lean_array_get_size(v_unresolvedInsts_1342_);
v___x_1344_ = lean_unsigned_to_nat(0u);
v___x_1345_ = lean_nat_dec_eq(v___x_1343_, v___x_1344_);
if (v___x_1345_ == 0)
{
lean_del_object(v___x_1338_);
lean_dec(v_val_1336_);
lean_dec(v_resultPos_1331_);
lean_dec_ref(v_pattern_1330_);
lean_dec_ref(v_expr_1329_);
lean_dec(v_mvarId_1298_);
v___y_1312_ = v___y_1303_;
goto v___jp_1311_;
}
else
{
lean_object* v___x_1346_; lean_object* v___y_1347_; uint8_t v___y_1348_; 
lean_inc(v_val_1336_);
v___x_1346_ = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_mkValue(v_expr_1329_, v_pattern_1330_, v_val_1336_);
lean_dec_ref(v_pattern_1330_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1298_, v___x_1346_, v___y_1303_);
v___y_1347_ = _res.v0;
v___y_1348_ = _res.v1;
}
lean_dec(v___y_1347_);
if (v_assignedOld_1341_ == 0)
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1352_; 
lean_dec_ref(v_mctx_1310_);
v___x_1349_ = lean_box(0);
v___x_1350_ = l_List_mapTR_loop___at___00Lean_Meta_Sym_BackwardRule_apply_spec__1(v_val_1336_, v_resultPos_1331_, v___x_1349_);
lean_dec(v_val_1336_);
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 0, v___x_1350_);
v___x_1352_ = v___x_1338_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v___x_1350_);
v___x_1352_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
uint8_t v_tag_1353_; 
v_tag_1353_ = 0;
struct lean_results_1 _res = {v___x_1352_, v_tag_1353_};
return _res;
}
}
else
{
lean_object* v_mvarCounter_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; 
lean_inc_ref(v_args_1340_);
lean_dec(v_val_1336_);
lean_dec(v_resultPos_1331_);
v_mvarCounter_1355_ = lean_ctor_get(v_mctx_1310_, 3);
lean_inc(v_mvarCounter_1355_);
lean_dec_ref(v_mctx_1310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Apply_0__Lean_Meta_Sym_collectNewGoals(v_args_1340_, v_mvarCounter_1355_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
lean_dec(v_mvarCounter_1355_);
lean_dec_ref(v_args_1340_);
if (v___y_1357_ == 0)
{
lean_object* v___x_1359_; 
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 0, v___y_1356_);
v___x_1359_ = v___x_1338_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v___y_1356_);
v___x_1359_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
uint8_t v_tag_1360_; 
v_tag_1360_ = 0;
struct lean_results_1 _res = {v___x_1359_, v_tag_1360_};
return _res;
}
}
else
{
uint8_t v_tag_1362_; 
lean_del_object(v___x_1338_);
v_tag_1362_ = 1;
struct lean_results_1 _res = {v___y_1356_, v_tag_1362_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1334_);
lean_dec(v_resultPos_1331_);
lean_dec_ref(v_pattern_1330_);
lean_dec_ref(v_expr_1329_);
lean_dec(v_mvarId_1298_);
v___y_1312_ = v___y_1303_;
goto v___jp_1311_;
}
}
else
{
uint8_t v_tag_1364_; 
lean_dec(v_resultPos_1331_);
lean_dec_ref(v_pattern_1330_);
lean_dec_ref(v_expr_1329_);
lean_dec_ref(v_mctx_1310_);
lean_dec(v_mvarId_1298_);
v_tag_1364_ = 1;
struct lean_results_1 _res = {v___y_1334_, v_tag_1364_};
return _res;
}
v___jp_1311_:
{
lean_object* v___x_1313_; lean_object* v_cache_1314_; lean_object* v_zetaDeltaFVarIds_1315_; lean_object* v_postponed_1316_; lean_object* v_diag_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1327_; 
v___x_1313_ = lean_st_ref_take(v___y_1312_);
v_cache_1314_ = lean_ctor_get(v___x_1313_, 1);
v_zetaDeltaFVarIds_1315_ = lean_ctor_get(v___x_1313_, 2);
v_postponed_1316_ = lean_ctor_get(v___x_1313_, 3);
v_diag_1317_ = lean_ctor_get(v___x_1313_, 4);
v_isSharedCheck_1327_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1327_ == 0)
{
lean_object* v_unused_1328_; 
v_unused_1328_ = lean_ctor_get(v___x_1313_, 0);
lean_dec(v_unused_1328_);
v___x_1319_ = v___x_1313_;
v_isShared_1320_ = v_isSharedCheck_1327_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_diag_1317_);
lean_inc(v_postponed_1316_);
lean_inc(v_zetaDeltaFVarIds_1315_);
lean_inc(v_cache_1314_);
lean_dec(v___x_1313_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1327_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
lean_object* v___x_1322_; 
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 0, v_mctx_1310_);
v___x_1322_ = v___x_1319_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_mctx_1310_);
lean_ctor_set(v_reuseFailAlloc_1326_, 1, v_cache_1314_);
lean_ctor_set(v_reuseFailAlloc_1326_, 2, v_zetaDeltaFVarIds_1315_);
lean_ctor_set(v_reuseFailAlloc_1326_, 3, v_postponed_1316_);
lean_ctor_set(v_reuseFailAlloc_1326_, 4, v_diag_1317_);
v___x_1322_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; uint8_t v_tag_1325_; 
v___x_1323_ = lean_st_ref_put(v___y_1312_, v___x_1322_);
v___x_1324_ = lean_box(0);
v_tag_1325_ = 0;
struct lean_results_1 _res = {v___x_1324_, v_tag_1325_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1365_; 
lean_dec_ref(v_rule_1299_);
lean_dec(v_mvarId_1298_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1307_, v_tag_1365_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed(lean_object* v_mvarId_1366_, lean_object* v_rule_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply___lam__0(v_mvarId_1366_, v_rule_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply(lean_object* v_mvarId_1376_, lean_object* v_rule_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v___f_1385_; 
lean_inc(v_mvarId_1376_);
v___f_1385_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_BackwardRule_apply___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1385_, 0, v_mvarId_1376_);
lean_closure_set(v___f_1385_, 1, v_rule_1377_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Sym_BackwardRule_apply_spec__2___redArg(v_mvarId_1376_, v___f_1385_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply___boxed(lean_object* v_mvarId_1388_, lean_object* v_rule_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v_res_1397_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1388_, v_rule_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_);
v_res_1397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1397_, 0, _res.v0);
}
lean_dec(v_a_1395_);
lean_dec_ref(v_a_1394_);
lean_dec(v_a_1393_);
lean_dec_ref(v_a_1392_);
lean_dec(v_a_1391_);
lean_dec_ref(v_a_1390_);
return v_res_1397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(lean_object* v_mvarId_1398_, lean_object* v_val_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___redArg(v_mvarId_1398_, v_val_1399_, v___y_1403_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0___boxed(lean_object* v_mvarId_1409_, lean_object* v_val_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0(v_mvarId_1409_, v_val_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_);
v_res_1418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1418_, 0, _res.v0);
}
lean_dec(v___y_1416_);
lean_dec_ref(v___y_1415_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0(lean_object* v_00_u03b2_1419_, lean_object* v_x_1420_, lean_object* v_x_1421_, lean_object* v_x_1422_){
_start:
{
lean_object* v___x_1423_; 
v___x_1423_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0___redArg(v_x_1420_, v_x_1421_, v_x_1422_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1424_, lean_object* v_x_1425_, size_t v_x_1426_, size_t v_x_1427_, lean_object* v_x_1428_, lean_object* v_x_1429_){
_start:
{
lean_object* v___x_1430_; 
v___x_1430_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___redArg(v_x_1425_, v_x_1426_, v_x_1427_, v_x_1428_, v_x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1431_, lean_object* v_x_1432_, lean_object* v_x_1433_, lean_object* v_x_1434_, lean_object* v_x_1435_, lean_object* v_x_1436_){
_start:
{
size_t v_x_4582__boxed_1437_; size_t v_x_4583__boxed_1438_; lean_object* v_res_1439_; 
v_x_4582__boxed_1437_ = lean_unbox_usize(v_x_1433_);
lean_dec(v_x_1433_);
v_x_4583__boxed_1438_ = lean_unbox_usize(v_x_1434_);
lean_dec(v_x_1434_);
v_res_1439_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2(v_00_u03b2_1431_, v_x_1432_, v_x_4582__boxed_1437_, v_x_4583__boxed_1438_, v_x_1435_, v_x_1436_);
return v_res_1439_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1440_, lean_object* v_n_1441_, lean_object* v_k_1442_, lean_object* v_v_1443_){
_start:
{
lean_object* v___x_1444_; 
v___x_1444_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4___redArg(v_n_1441_, v_k_1442_, v_v_1443_);
return v___x_1444_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1445_, size_t v_depth_1446_, lean_object* v_keys_1447_, lean_object* v_vals_1448_, lean_object* v_heq_1449_, lean_object* v_i_1450_, lean_object* v_entries_1451_){
_start:
{
lean_object* v___x_1452_; 
v___x_1452_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___redArg(v_depth_1446_, v_keys_1447_, v_vals_1448_, v_i_1450_, v_entries_1451_);
return v___x_1452_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1453_, lean_object* v_depth_1454_, lean_object* v_keys_1455_, lean_object* v_vals_1456_, lean_object* v_heq_1457_, lean_object* v_i_1458_, lean_object* v_entries_1459_){
_start:
{
size_t v_depth_boxed_1460_; lean_object* v_res_1461_; 
v_depth_boxed_1460_ = lean_unbox_usize(v_depth_1454_);
lean_dec(v_depth_1454_);
v_res_1461_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__5(v_00_u03b2_1453_, v_depth_boxed_1460_, v_keys_1455_, v_vals_1456_, v_heq_1457_, v_i_1458_, v_entries_1459_);
lean_dec_ref(v_vals_1456_);
lean_dec_ref(v_keys_1455_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1462_, lean_object* v_x_1463_, lean_object* v_x_1464_, lean_object* v_x_1465_, lean_object* v_x_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Sym_BackwardRule_apply_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_1463_, v_x_1464_, v_x_1465_, v_x_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(lean_object* v_msgData_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v___x_1474_; lean_object* v_env_1475_; uint8_t v___x_1476_; lean_object* v_env_1477_; lean_object* v___x_1478_; lean_object* v_toCold_1479_; lean_object* v_mctx_1480_; lean_object* v_lctx_1481_; lean_object* v_options_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; uint8_t v_tag_1485_; 
v___x_1474_ = lean_st_ref_get(v___y_1472_);
v_env_1475_ = lean_ctor_get(v___x_1474_, 0);
lean_inc_ref(v_env_1475_);
lean_dec(v___x_1474_);
v___x_1476_ = 0;
v_env_1477_ = l_Lean_Environment_setRecordingDeps(v_env_1475_, v___x_1476_);
v___x_1478_ = lean_st_ref_get(v___y_1470_);
v_toCold_1479_ = lean_ctor_get(v___y_1471_, 0);
v_mctx_1480_ = lean_ctor_get(v___x_1478_, 0);
lean_inc_ref(v_mctx_1480_);
lean_dec(v___x_1478_);
v_lctx_1481_ = lean_ctor_get(v___y_1469_, 2);
v_options_1482_ = lean_ctor_get(v_toCold_1479_, 2);
lean_inc_ref(v_options_1482_);
lean_inc_ref(v_lctx_1481_);
v___x_1483_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1483_, 0, v_env_1477_);
lean_ctor_set(v___x_1483_, 1, v_mctx_1480_);
lean_ctor_set(v___x_1483_, 2, v_lctx_1481_);
lean_ctor_set(v___x_1483_, 3, v_options_1482_);
v___x_1484_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v_msgData_1468_);
v_tag_1485_ = 0;
struct lean_results_1 _res = {v___x_1484_, v_tag_1485_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0___boxed(lean_object* v_msgData_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_){
_start:
{
lean_object* v_res_1492_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msgData_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec(v___y_1490_);
lean_dec_ref(v___y_1489_);
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
return v_res_1492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(lean_object* v_msg_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v_ref_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; lean_object* v___x_1502_; uint8_t v_tag_1503_; 
v_ref_1499_ = lean_ctor_get(v___y_1496_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0_spec__0(v_msg_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
lean_inc(v_ref_1499_);
v___x_1502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1502_, 0, v_ref_1499_);
lean_ctor_set(v___x_1502_, 1, v___y_1500_);
v_tag_1503_ = 1;
struct lean_results_1 _res = {v___x_1502_, v_tag_1503_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg___boxed(lean_object* v_msg_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
v_res_1510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1510_, 0, _res.v0);
}
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
return v_res_1510_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1(void){
_start:
{
lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1512_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__0));
v___x_1513_ = l_Lean_stringToMessageData(v___x_1512_);
return v___x_1513_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3(void){
_start:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1515_ = ((lean_object*)(l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__2));
v___x_1516_ = l_Lean_stringToMessageData(v___x_1515_);
return v___x_1516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_BackwardRule_apply_x27(lean_object* v_mvarId_1517_, lean_object* v_rule_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_){
_start:
{
lean_object* v___y_1526_; uint8_t v___y_1527_; 
lean_inc_ref(v_rule_1518_);
lean_inc(v_mvarId_1517_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply(v_mvarId_1517_, v_rule_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_);
v___y_1526_ = _res.v0;
v___y_1527_ = _res.v1;
}
if (v___y_1527_ == 0)
{
if (lean_obj_tag(v___y_1526_) == 1)
{
lean_object* v_mvarIds_1528_; uint8_t v_tag_1529_; 
lean_dec_ref(v_rule_1518_);
lean_dec(v_mvarId_1517_);
v_mvarIds_1528_ = lean_ctor_get(v___y_1526_, 0);
lean_inc(v_mvarIds_1528_);
lean_dec_ref_known(v___y_1526_, 1);
v_tag_1529_ = 0;
struct lean_results_1 _res = {v_mvarIds_1528_, v_tag_1529_};
return _res;
}
else
{
lean_object* v_expr_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_dec(v___y_1526_);
v_expr_1530_ = lean_ctor_get(v_rule_1518_, 0);
lean_inc_ref(v_expr_1530_);
lean_dec_ref(v_rule_1518_);
v___x_1531_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__1);
v___x_1532_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1532_, 0, v_mvarId_1517_);
v___x_1533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1531_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = lean_obj_once(&l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3, &l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3_once, _init_l_Lean_Meta_Sym_BackwardRule_apply_x27___closed__3);
v___x_1535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = l_Lean_indentExpr(v_expr_1530_);
v___x_1537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1535_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
return l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v___x_1537_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_);
}
}
else
{
uint8_t v_tag_1540_; 
lean_dec_ref(v_rule_1518_);
lean_dec(v_mvarId_1517_);
v_tag_1540_ = 1;
struct lean_results_1 _res = {v___y_1526_, v_tag_1540_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_BackwardRule_apply_x27___boxed(lean_object* v_mvarId_1541_, lean_object* v_rule_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v_res_1550_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_BackwardRule_apply_x27(v_mvarId_1541_, v_rule_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_);
v_res_1550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1550_, 0, _res.v0);
}
lean_dec(v_a_1548_);
lean_dec_ref(v_a_1547_);
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec_ref(v_a_1543_);
return v_res_1550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(lean_object* v_00_u03b1_1551_, lean_object* v_msg_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___redArg(v_msg_1552_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0___boxed(lean_object* v_00_u03b1_1562_, lean_object* v_msg_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v_res_1571_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_BackwardRule_apply_x27_spec__0(v_00_u03b1_1562_, v_msg_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_);
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec_ref(v___y_1564_);
return v_res_1571_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Pattern(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_FindMVar(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Apply(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_FindMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Apply(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Pattern(uint8_t builtin);
lean_object* initialize_Lean_Util_FindMVar(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Apply(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Pattern(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_FindMVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Apply(builtin);
}
#ifdef __cplusplus
}
#endif
